import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H3_R1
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
private def s32524 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3178833) (lf 90117) (lf 90117)) (node (lf 106113677910173) (lf 864785690750451752) (lf 106113677910173) (lf 106113677910173)) (node (lf 106115691421873) (lf 125358956118106) (lf 106115691421873) (lf 106115691421873)) (node (lf 108203214755541699262988326) (lf 7674737328758622568468) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 109960827576454) (lf 837755296490422283) (lf 109960827576454) (lf 109960827576454)) (node (lf 10920940892388331913224) (lf 837764093791649836) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 44535120453641) (lf 7010456377123196321800) (lf 44535120453641) (lf 44535120453641)) (node (lf 1704112) (lf 828752501724708890) (lf 1704112) (lf 1704112))) (node (node (lf 10805715081) (lf 864793392365174842) (lf 10805715081) (lf 10805715081)) (node (lf 35737416605713) (lf 1144014369366573110) (lf 35737416605713) (lf 35737416605713)) (node (lf 14027448519) (lf 7969885227341442498568) (lf 14027448519) (lf 14027448519)) (node (lf 140204310257855) (lf 101166076461092) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 120409073901723) (lf 1117019160754192486) (lf 120409073901723) (lf 120409073901723)) (node (lf 34638576050203) (lf 119859653066816) (lf 34638576050203) (lf 34638576050203)) (node (lf 122610245066907) (lf 765688909446594572) (lf 122610245066907) (lf 122610245066907)) (node (lf 3457321) (lf 891817186803892286) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1597573) (lf 3293535) (lf 1597573) (lf 1597573)) (node (lf 12013838499) (lf 1144014369366392872) (lf 12013838499) (lf 12013838499)) (node (lf 5033730115) (lf 738667312957390860) (lf 5033730115) (lf 5033730115)) (node (lf 57731273498665) (lf 6125057705276382412822) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 80999653353768227677749252) (lf 102258474024971) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 26941055131685) (lf 9150485875051465343020) (lf 26941055131685) (lf 26941055131685)) (node (lf 99135754527527676485877768) (lf 6125057697579801018376) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1728691) (lf 8191093047033168429088) (lf 1728691) (lf 1728691))) (node (node (lf 14161207443) (lf 1026926277485690944) (lf 14161207443) (lf 14161207443)) (node (lf 3959873587) (lf 9372062982216054931510) (lf 3959873587) (lf 3959873587)) (node (lf 1728595) (lf 5903624713299868942348) (lf 1728595) (lf 1728595)) (node (lf 3547567) (lf 855785095410728998) (lf 3547567) (lf 3547567))) (node (node (lf 10478164980977407000588) (lf 774704903586414620) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 855786745484361882) (lf 981894675970048072) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 52232909938767) (lf 6124994653782087483412) (lf 52232909938767) (lf 52232909938767)) (node (lf 3309873) (lf 8781587036667273412678) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1409392645) (lf 3285391) (lf 1409392645) (lf 1409392645)) (node (lf 125905692565637) (lf 1035937872303685672) (lf 125905692565637) (lf 125905692565637)) (node (lf 11953940559313576148996) (lf 7674476113383164837896) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15973564586) (lf 6494019608349008805910) (lf 15973564586) (lf 15973564586))) (node (node (lf 647215) (lf 139647305891880) (lf 647215) (lf 647215)) (node (lf 97318390243469) (lf 126455380754476) (lf 97318390243469) (lf 97318390243469)) (node (lf 972891882211819656) (lf 7305658325498614562824) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 17114783975) (lf 8191246169420499304480) (lf 17114783975) (lf 17114783975))) (node (node (lf 86871553228934) (lf 136348770959436) (lf 86871553228934) (lf 86871553228934)) (node (lf 11437512780695877238806) (lf 12482871354) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 118761350267028) (lf 6272568601973985820684) (lf 118761350267028) (lf 118761350267028)) (node (lf 3260687) (lf 7969930279830390702118) (lf 3260687) (lf 3260687))) (node (node (lf 6936696433977169445004) (lf 864776895462899740) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 69823216672815) (lf 9150620998433449492552) (lf 69823216672815) (lf 69823216672815)) (node (lf 6913040483) (lf 828750302298767380) (lf 6913040483) (lf 6913040483)) (lf 3522875))) (node (node (node (lf 319495) (lf 3375485) (lf 319495) (lf 319495)) (node (lf 819750800901554310) (lf 1117012562409111592) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 98531217821735768159698950) (lf 5903633718300100444168) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 17114718439) (lf 8191246163922941165590) (lf 17114718439) (lf 17114718439))) (node (node (lf 7600842271574581133446) (lf 837769590141796363) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 7449468967) (lf 864791189114060854) (lf 7449468967) (lf 7449468967)) (node (lf 44535388872717) (lf 855785093397463048) (lf 44535388872717) (lf 44535388872717)) (node (lf 1007707) (lf 747687705076613156) (lf 1007707) (lf 1007707))) (node (node (lf 1261056276323008520) (lf 15301927012) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 135802505322647) (lf 139650460008506) (lf 135802505322647) (lf 135802505322647)) (node (lf 8120901719) (lf 7969714092754625363980) (lf 8120901719) (lf 8120901719)) (node (lf 3326235) (lf 999903583229689918) (lf 3326235) (lf 3326235))) (node (node (lf 6375858207) (lf 10469687324) (lf 6375858207) (lf 6375858207)) (node (lf 140200551866543) (lf 1117018059967332428) (lf 140200551866543) (lf 140200551866543)) (node (lf 13134568226422340206628) (lf 7674593213570546450452) (lf 13134568226422340206628) (lf 13134568226422340206628)) (lf 3162439)))) (node (node (node (node (lf 548871) (lf 3342673) (lf 548871) (lf 548871)) (node (lf 105563922088092) (lf 1026915279751708712) (lf 105563922088092) (lf 105563922088092)) (node (lf 106115691323553) (lf 8486529214475047567450) (lf 106115691323553) (lf 106115691323553)) (node (lf 135805726941383) (lf 7674755343157132083220) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 221195) (lf 85771235721244) (lf 221195) (lf 221195)) (node (lf 90067113590792198824411146) (lf 9150422824656682041388) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 48933703852101) (lf 693629116385280008) (lf 48933703852101) (lf 48933703852101)) (node (lf 974899) (lf 7453250302382673575962) (lf 974899) (lf 974899))) (node (node (lf 14027071633) (lf 102260353220619) (lf 14027071633) (lf 14027071633)) (node (lf 11879702701) (lf 1116992771199778870) (lf 11879702701) (lf 11879702701)) (node (lf 14966972619) (lf 7674755336560062316552) (lf 14966972619) (lf 14966972619)) (node (lf 140204243140798) (lf 891802893152731172) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 8043618172539944263818) (lf 819740897712603164) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 11585104749883086422042) (lf 125357211287616) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 999920078253867162) (lf 101164465848332) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3244331) (lf 8191246189211708604484) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1597575) (lf 3391845) (lf 1597575) (lf 1597575)) (node (lf 15235080355) (lf 981886979388424232) (lf 15235080355) (lf 15235080355)) (node (lf 14161584323) (lf 101166210834470) (lf 14161584323) (lf 14161584323)) (node (lf 66527500738633) (lf 7010501420816051503126) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 95118293082253) (lf 109960223064104) (lf 95118293082253) (lf 95118293082253)) (node (lf 59926672416781) (lf 1144008871808434220) (lf 59926672416781) (lf 59926672416781)) (node (lf 110514274869385) (lf 7010501413119470108680) (lf 110514274869385) (lf 110514274869385)) (node (lf 8121147495) (lf 7674593220167616217120) (lf 8121147495) (lf 8121147495))) (node (node (lf 1220629) (lf 981894679258415176) (lf 1220629) (lf 1220629)) (node (lf 12550824099) (lf 105565599039546) (lf 12550824099) (lf 12550824099)) (node (lf 1728659) (lf 6493920523659648335884) (lf 1728659) (lf 1728659)) (node (lf 3227913) (lf 936849888703545382) (lf 3227913) (lf 3227913))) (node (node (lf 103914654638235) (lf 7379517370382741323804) (lf 103914654638235) (lf 103914654638235)) (node (lf 12953559213) (lf 1117002666804428872) (lf 12953559213) (lf 12953559213)) (node (lf 12913288357382577569822) (lf 7010438369321756573716) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3473717) (lf 8781650087062056714310) (lf 3473717) (lf 3473717)))) (node (node (node (lf 9463472261) (lf 3359091) (lf 9463472261) (lf 9463472261)) (node (lf 125355399856260) (lf 125351037075496) (lf 125355399856260) (lf 125355399856260)) (node (lf 15369543875) (lf 5903624711100845686792) (lf 15369543875) (lf 15369543875)) (node (lf 7315693613) (lf 936849887629803542) (lf 7315693613) (lf 7315693613))) (node (node (lf 1302673) (lf 900814488306286603) (lf 1302673) (lf 1302673)) (node (lf 846773498580123788) (lf 9150611975841031946284) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 50032947060803) (lf 8191102041038283653128) (lf 50032947060803) (lf 50032947060803)) (node (lf 2039929) (lf 936836690403262496) (lf 2039929) (lf 2039929))) (node (node (lf 2214780949) (lf 704523) (lf 2214780949) (lf 2214780949)) (node (lf 101717107957911) (lf 981886979388653626) (lf 101717107957911) (lf 101717107957911)) (node (lf 52232775720983) (lf 7674521151578461880332) (lf 52232775720983) (lf 52232775720983)) (node (lf 3211543) (lf 8781650069469870669862) (lf 3211543) (lf 3211543))) (node (node (lf 8117414155484147122316) (lf 900805692481929244) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 106115691405495) (lf 125351037157452) (lf 106115691405495) (lf 106115691405495)) (node (lf 15369789603) (lf 720657311219318804) (lf 15369789603) (lf 15369789603)) (lf 3277119))) (node (node (node (lf 1368199) (lf 3473789) (lf 1368199) (lf 1368199)) (node (lf 8486322024707295297670) (lf 16643981352) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 927851487757353094) (lf 6493929528659879837704) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 17114718383) (lf 8191291199919214952470) (lf 17114718383) (lf 17114718383))) (node (node (lf 3288473613) (lf 100064886882358) (lf 3288473613) (lf 3288473613)) (node (lf 12819243183) (lf 8412580088802280210486) (lf 12819243183) (lf 12819243183)) (node (lf 1695823) (lf 972878683709308936) (lf 1695823) (lf 1695823)) (node (lf 893021) (lf 765702103586127908) (lf 893021) (lf 893021))) (node (node (lf 50031738707987) (lf 15435874315) (lf 50031738707987) (lf 50031738707987)) (node (lf 9076653869361651925142) (lf 900825483691229248) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1794139) (lf 7969732107153134878732) (lf 1794139) (lf 1794139)) (node (lf 3490077) (lf 107764488405060) (lf 3490077) (lf 3490077))) (node (node (lf 14966595743) (lf 1144000075715493916) (lf 14966595743) (lf 14966595743)) (node (lf 7084410014100092207262) (lf 1035947767908483158) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 125909316706469) (lf 6494019607249497178132) (lf 125909316706469) (lf 125909316706469)) (lf 3293511)))) (node (node (node (node (lf 286739) (lf 3359067) (lf 286739) (lf 286739)) (node (lf 1335331) (lf 837769590141796392) (lf 1335331) (lf 1335331)) (node (lf 106115288670369) (lf 136354743648356) (lf 106115288670369) (lf 106115288670369)) (node (lf 1108016365720846534) (lf 8191048005539336503318) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 1269899) (lf 10470121500) (lf 1269899) (lf 1269899)) (node (lf 11745468587) (lf 105564659515436) (lf 11745468587) (lf 11745468587)) (node (lf 48933166948361) (lf 828750301493461000) (lf 48933166948361) (lf 48933166948361)) (node (lf 811059) (lf 7674728324857902694426) (lf 811059) (lf 811059))) (node (node (lf 1543675923) (lf 1026922976333217803) (lf 1543675923) (lf 1543675923)) (node (lf 11879686289) (lf 125356540198966) (lf 11879686289) (lf 11879686289)) (node (lf 16040845519) (lf 8191291192222633558024) (lf 16040845519) (lf 16040845519)) (node (lf 3195139) (lf 999889284209819684) (lf 3195139) (lf 3195139))) (node (node (lf 18143888236565) (lf 85767007567900) (lf 18143888236565) (lf 18143888236565)) (node (lf 105015911276715) (lf 8486529200181396406336) (lf 105015911276715) (lf 105015911276715)) (node (lf 1810525) (lf 891789699013197836) (lf 1810525) (lf 1810525)) (node (lf 3391789) (lf 7969930296323065118788) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1335443) (lf 3539301) (lf 1335443) (lf 1335443)) (node (lf 2751766563) (lf 1116994970222805032) (lf 2751766563) (lf 2751766563)) (node (lf 15235342531) (lf 5903588682303826657288) (lf 15235342531) (lf 15235342531)) (node (lf 13282196222757368004680) (lf 738672809240461334) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 774698310208405636) (lf 327691) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11068532857727317475340) (lf 1116987273641639980) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 119311039013061) (lf 7969732104954111623176) (lf 119311039013061) (lf 119311039013061)) (node (lf 8523800663) (lf 936849888300892192) (lf 8523800663) (lf 8523800663))) (node (node (lf 85771907383428) (lf 1144024265575612488) (lf 85771907383428) (lf 85771907383428)) (node (lf 20669939732) (lf 900822185827434554) (lf 20669939732) (lf 20669939732)) (node (lf 14564352197) (lf 7305577262904345001996) (lf 14564352197) (lf 14564352197)) (node (lf 3195149) (lf 1071957877524906022) (lf 3195149) (lf 3195149))) (node (node (lf 103914386186381) (lf 7379535384781250838556) (lf 103914386186381) (lf 103914386186381)) (node (lf 1564735) (lf 8486484168583169130568) (lf 1564735) (lf 1564735)) (node (lf 140202699612319) (lf 6051225691885624573972) (lf 140202699612319) (lf 140202699612319)) (node (lf 3408183) (lf 999913473465630800) (lf 3408183) (lf 3408183)))) (node (node (node (lf 10000375941) (lf 3408249) (lf 10000375941) (lf 10000375941)) (node (lf 30239321546787) (lf 704552) (lf 30239321546787) (lf 30239321546787)) (node (lf 15369543813) (lf 828743704423596040) (lf 15369543813) (lf 15369543813)) (node (lf 1648378493358686254) (lf 8191210135125922136086) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 1433739) (lf 981879282806915083) (lf 1433739) (lf 1433739)) (node (lf 3288719403) (lf 7084387493895012302902) (lf 3288719403) (lf 3288719403)) (node (lf 12175256455500754599946) (lf 7010528434717234380808) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 206716307046488) (lf 1071944679627227168) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 5972959255) (lf 136348770959446) (lf 5972959255) (lf 5972959255)) (node (lf 101717107859607) (lf 119859250413626) (lf 101717107859607) (lf 101717107859607)) (node (lf 52232641372183) (lf 828747003226963980) (lf 52232641372183) (lf 52232641372183)) (node (lf 3326231) (lf 936849889374634032) (lf 3326231) (lf 3326231))) (node (node (lf 2214846487) (lf 8486403079600620503068) (lf 2214846487) (lf 2214846487)) (node (lf 106115691372719) (lf 1026940568519524428) (lf 106115691372719) (lf 106115691372719)) (node (lf 1859779) (lf 828752501322055700) (lf 1859779) (lf 1859779)) (lf 3375425))) (node (node (node (lf 2751602697) (lf 3383707) (lf 2751602697) (lf 2751602697)) (node (lf 26940786663433) (lf 1144039658134208552) (lf 26940786663433) (lf 26940786663433)) (node (lf 1035941177349128326) (lf 7453160220494521352200) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 17114718383) (lf 8781623039076013375510) (lf 17114718383) (lf 17114718383))) (node (node (lf 5435957257) (lf 981884783653765174) (lf 5435957257) (lf 5435957257)) (node (lf 16040452267) (lf 8486403093894271664182) (lf 16040452267) (lf 16040452267)) (node (lf 7449747535) (lf 855758702970912776) (lf 7449747535) (lf 7449747535)) (node (lf 2089087) (lf 7453277329477995986980) (lf 2089087) (lf 2089087))) (node (node (lf 85232590957989897410068490) (lf 16643981323) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 136902151184567) (lf 9371846814931498893376) (lf 136902151184567) (lf 136902151184567)) (node (lf 104576584825608357357961242) (lf 828753600296828940) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3162407) (lf 108864000032838) (lf 3162407) (lf 3162407))) (node (node (lf 12819095703) (lf 125354795368476) (lf 12819095703) (lf 12819095703)) (node (lf 9371810785588483047582) (lf 16643981398) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 15369535652) (lf 882806691967041556) (lf 15369535652) (lf 15369535652)) (lf 3162443)))) (node (node (node (node (lf 1106053) (lf 3539291) (lf 1106053) (lf 1106053)) (node (lf 3422871587) (lf 981884780365135912) (lf 3422871587) (lf 3422871587)) (node (lf 869299194036617376) (lf 139654620758136) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1108016365720617126) (lf 7674566193072293806102) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 24740957921293) (lf 94560953106443) (lf 24740957921293) (lf 24740957921293)) (node (lf 12550791339) (lf 8043681230626878980140) (lf 12550791339) (lf 12550791339)) (node (lf 57729796874249) (lf 7674566185375712411656) (lf 57729796874249) (lf 57729796874249)) (node (lf 2023635) (lf 6493992592248802672672) (lf 2023635) (lf 2023635))) (node (node (lf 10403094675) (lf 1144016568389681163) (lf 10403094675) (lf 10403094675)) (node (lf 450611) (lf 8486529194683838267446) (lf 450611) (lf 450611)) (node (lf 1513254010252492816) (lf 999873891047030792) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 3350935) (lf 7305703377987562766374) (lf 3350935) (lf 3350935))) (node (node (lf 18143888187405) (lf 1144000075715117084) (lf 18143888187405) (lf 18143888187405)) (node (lf 855787295844221098) (lf 13422395464) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1810651) (lf 1071933684510949388) (lf 1810651) (lf 1810651)) (node (lf 3178801) (lf 999906876395864132) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1089541) (lf 3342697) (lf 1089541) (lf 1089541)) (node (lf 6778363941) (lf 1116998268757737512) (lf 6778363941) (lf 6778363941)) (node (lf 1613893) (lf 6493884492663606050824) (lf 1613893) (lf 1613893)) (node (lf 16040681643) (lf 7674593214670058078230) (lf 16040681643) (lf 16040681643))) (node (node (lf 647185) (lf 126452897726504) (lf 647185) (lf 647185)) (node (lf 97318390292621) (lf 8486484153190006341676) (lf 97318390292621) (lf 97318390292621)) (node (lf 972891882211819716) (lf 6494001586253917896712) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 7986667575) (lf 7305793446681575456800) (lf 7986667575) (lf 7986667575))) (node (node (lf 5838725143) (lf 1105996) (lf 5838725143) (lf 5838725143)) (node (lf 34638307581975) (lf 9150485882748046737466) (lf 34638307581975) (lf 34638307581975)) (node (lf 14564237461) (lf 8191020978444014092300) (lf 14564237461) (lf 14564237461)) (node (lf 3326221) (lf 7969876236634862157862) (lf 3326221) (lf 3326221))) (node (node (lf 121506840682645) (lf 102265050841116) (lf 121506840682645) (lf 121506840682645)) (node (lf 69823350956079) (lf 136352864600136) (lf 69823350956079) (lf 69823350956079)) (node (lf 1144036915530023070) (lf 7969687075554907602964) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3391803))) (node (node (node (lf 13221666949) (lf 3506553) (lf 13221666949) (lf 13221666949)) (node (lf 88859811120682653817520134) (lf 139646433148968) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 98530627489893313900199942) (lf 7969660047360073564168) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1958119) (lf 7969876227838769135638) (lf 1958119) (lf 1958119))) (node (node (lf 1695879) (lf 1026915282369413164) (lf 1695879) (lf 1695879)) (node (lf 3154468903) (lf 102266795671606) (lf 3154468903) (lf 3154468903)) (node (lf 44535388921925) (lf 7305703361494888349704) (lf 44535388921925) (lf 44535388921925)) (node (lf 136905708208312) (lf 7305658340891777351716) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 5972860937) (lf 1026940568519524363) (lf 5972860937) (lf 5972860937)) (node (lf 105015642841239) (lf 9371927876426256826426) (lf 105015642841239) (lf 105015642841239)) (node (lf 103367511432038389123694614) (lf 693631315408535564) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3195163) (lf 891817192172601406) (lf 3195163) (lf 3195163))) (node (node (lf 4228112411) (lf 10469605404) (lf 4228112411) (lf 4228112411)) (node (lf 140200686117023) (lf 15435874380) (lf 140200686117023) (lf 140200686117023)) (node (lf 55531981545509) (lf 738671709728833556) (lf 55531981545509) (lf 55531981545509)) (lf 3547567))) (node (node (node (lf 79174032212100) (lf 136348770959367) (lf 79174032212100) (lf 79174032212100)) (node (lf 57727649128485) (lf 819749695282135084) (lf 57727649128485) (lf 57727649128485)) (node (lf 57729259987013) (lf 675614717875765256) (lf 57729259987013) (lf 57729259987013)) (node (lf 1949904) (lf 7010483408616565243930) (lf 1949904) (lf 1949904))) (node (node (lf 9731940489) (lf 1026920777309929483) (lf 9731940489) (lf 9731940489)) (node (lf 8781505959783715651750) (lf 12214435894) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6375989319) (lf 7969876220142187741192) (lf 6375989319) (lf 6375989319)) (node (lf 14093884496544902398014) (lf 882806693040783396) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 102814874558611) (lf 1035953267949748324) (lf 102814874558611) (lf 102814874558611)) (node (lf 16644513974) (lf 12885606464) (lf 16644513974) (lf 16644513974)) (node (lf 122610379350171) (lf 8781397853597086302220) (lf 122610379350171) (lf 122610379350171)) (node (lf 3309863) (lf 114361558171728) (lf 3309863) (lf 3309863))) (node (node (lf 35736342749213) (lf 9371972895929856196636) (lf 35736342749213) (lf 35736342749213)) (node (lf 175926223028272) (lf 1144039658134208598) (lf 175926223028272) (lf 175926223028272)) (node (lf 57731273252903) (lf 101165002719252) (lf 57731273252903) (lf 57731273252903)) (lf 3293515))))) (node (node (node (node (node (lf 155653) (lf 3211601) (lf 155653) (lf 155653)) (node (lf 106113677893777) (lf 900814488306286632) (lf 106113677893777) (lf 106113677893777)) (node (lf 106115691421857) (lf 126458467762266) (lf 106115691421857) (lf 106115691421857)) (node (lf 131407143526599) (lf 7969885233938512265236) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 109960827576452) (lf 837755301926486044) (lf 109960827576452) (lf 109960827576452)) (node (lf 1400875) (lf 8043618180232095678508) (lf 1400875) (lf 1400875)) (node (lf 57730333745223) (lf 7231817306008113594376) (lf 57730333745223) (lf 57730333745223)) (node (lf 1007735) (lf 6272640667264605274138) (lf 1007735) (lf 1007735))) (node (node (lf 11879456905) (lf 900822184887795723) (lf 11879456905) (lf 11879456905)) (node (lf 91880723694654925561987088) (lf 12214517814) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14966989007) (lf 8191246156226359771144) (lf 14966989007) (lf 14966989007)) (node (lf 140203773386943) (lf 1071957877390688292) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 120409073868947) (lf 1144040758518464614) (lf 120409073868947) (lf 120409073868947)) (node (lf 11585104751532957909034) (lf 8412697187890150195264) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 122610245001371) (lf 7305703363693911605260) (lf 122610245001371) (lf 122610245001371)) (node (lf 3522857) (lf 999903577860980798) (lf 3522857) (lf 3522857)))) (node (node (node (lf 1138823) (lf 3318163) (lf 1138823) (lf 1138823)) (node (lf 15235063971) (lf 864793387331960872) (lf 15235063971) (lf 15235063971)) (node (lf 5033746499) (lf 972859991139221526) (lf 5033746499) (lf 5033746499)) (node (lf 66527500755017) (lf 6272631657866327261206) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 81000833945388945089052676) (lf 102263909990440) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 26941055131661) (lf 981879282807177260) (lf 26941055131661) (lf 26941055131661)) (node (lf 99135754527527676485861384) (lf 6272631650169745866760) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 135255098540210) (lf 738678306798600224) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 12013756563) (lf 1035933476740448320) (lf 12013756563) (lf 12013756563)) (node (lf 12550856883) (lf 7379562422871689527354) (lf 12550856883) (lf 12550856883)) (node (lf 6107619411) (lf 6051198665889813790732) (lf 6107619411) (lf 6107619411)) (node (lf 3383707) (lf 882806693175001126) (lf 3383707) (lf 3383707))) (node (node (lf 10478164982626875768844) (lf 94568469331996) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 12953559227) (lf 13422477384) (lf 12953559227) (lf 12953559227)) (node (lf 69825364451415) (lf 6272568606372032331796) (lf 69825364451415) (lf 69825364451415)) (node (lf 3375413) (lf 8191327255104513048646) (lf 3375413) (lf 3375413)))) (node (node (node (lf 2483134469) (lf 3309935) (lf 2483134469) (lf 2483134469)) (node (lf 94569074278532) (lf 1144024264971190312) (lf 94569074278532) (lf 94569074278532)) (node (lf 11953940561512800755716) (lf 8190984947447971807240) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 15168258218) (lf 8191120063133374562326) (lf 15168258218) (lf 15168258218))) (node (node (lf 81605370723245044590002182) (lf 819749693805658123) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 103915728511117) (lf 136350985551916) (lf 103915728511117) (lf 103915728511117)) (node (lf 972891882211803272) (lf 7453232278088559411208) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 17114783927) (lf 891800694129475616) (lf 17114783927) (lf 17114783927))) (node (node (lf 100065692762246) (lf 119855827861590) (lf 100065692762246) (lf 100065692762246)) (node (lf 11437512784544503480342) (lf 1026922976333365306) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 120960373522580) (lf 6493929530858903093260) (lf 120960373522580) (lf 120960373522580)) (node (lf 3293455) (lf 936839988938145830) (lf 3293455) (lf 3293455))) (node (node (lf 8117288054694580748428) (lf 105563585773596) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 96111964126363120197550110) (lf 9371981927318366765128) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15504023779) (lf 7010483405318030360596) (lf 15504023779) (lf 15504023779)) (lf 3162431))) (node (node (node (lf 581639) (lf 3391869) (lf 581639) (lf 581639)) (node (lf 1035923583015338118) (lf 1144034160575987752) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 127007083520195) (lf 6051207670890045292552) (lf 127007083520195) (lf 127007083520195)) (node (lf 16040911055) (lf 891795196571336726) (lf 16040911055) (lf 16040911055))) (node (node (lf 1187857) (lf 837769595577647158) (lf 1187857) (lf 1187857)) (node (lf 7449600047) (lf 864791189785149494) (lf 7449600047) (lf 7449600047)) (node (lf 51132727140365) (lf 882806691161735176) (lf 51132727140365) (lf 51132727140365)) (node (lf 1007675) (lf 6494019616045590200356) (lf 1007675) (lf 1007675))) (node (node (lf 1269787) (lf 15301640203) (lf 1269787) (lf 1269787)) (node (lf 135801968320663) (lf 8486529196882861523002) (lf 135801968320663) (lf 135801968320663)) (node (lf 8120901705) (lf 6493992581253686394892) (lf 8120901705) (lf 8120901705)) (node (lf 3375389) (lf 104465953521726) (lf 3375389) (lf 3375389))) (node (node (lf 10805829787) (lf 1026906483659030556) (lf 10805829787) (lf 10805829787)) (node (lf 140200551866527) (lf 1144039658134208588) (lf 140200551866527) (lf 140200551866527)) (node (lf 13134550210374361710628) (lf 7969741118750436147220) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3211591)))) (node (node (node (node (lf 155659) (lf 3359063) (lf 155659) (lf 155659)) (node (lf 864779649745649808) (lf 1035922479140667432) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 106115557171377) (lf 9150612001129799385178) (lf 106115557171377) (lf 106115557171377)) (node (lf 135805726941351) (lf 936830093333495828) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 352267) (lf 85771235803164) (lf 352267) (lf 352267)) (node (lf 10994466657705893576714) (lf 9371783753541599313964) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 57729796874309) (lf 6051252706886319079432) (lf 57729796874309) (lf 57729796874309)) (node (lf 1007715) (lf 8781415875692177211418) (lf 1007715) (lf 1007715))) (node (node (lf 14027202705) (lf 102263910219834) (lf 14027202705) (lf 14027202705)) (node (lf 12953460911) (lf 119858981978166) (lf 12953460911) (lf 12953460911)) (node (lf 16040714443) (lf 8191264170624869285896) (lf 16040714443) (lf 16040714443)) (node (lf 140203706269886) (lf 936838889426518052) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 8043618171440365453450) (lf 837755296490520604) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 105016045559979) (lf 126456722931776) (lf 105016045559979) (lf 105016045559979)) (node (lf 999920078253801626) (lf 7453376395475658784780) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3260715) (lf 891820485338775620) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1204363) (lf 3424613) (lf 1204363) (lf 1204363)) (node (lf 12013887651) (lf 12482723880) (lf 12013887651) (lf 12013887651)) (node (lf 15235326147) (lf 5460866824533992112136) (lf 15235326147) (lf 15235326147)) (node (lf 66527500738601) (lf 7231862349700968775702) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 95118293049477) (lf 9060401192) (lf 95118293049477) (lf 95118293049477)) (node (lf 59926403915789) (lf 11543429164) (lf 59926403915789) (lf 59926403915789)) (node (lf 119311039013063) (lf 7231862342004387381256) (lf 119311039013063) (lf 119311039013063)) (node (lf 8121147479) (lf 7969741125347505913888) (lf 8121147479) (lf 8121147479))) (node (node (lf 237589) (lf 13422878792) (lf 237589) (lf 237589)) (node (lf 12550824083) (lf 8412580091001303466042) (lf 12550824083) (lf 12550824083)) (node (lf 14698569923) (lf 828743704692031500) (lf 14698569923) (lf 14698569923)) (node (lf 3293449) (lf 972878685722574886) (lf 3293449) (lf 3293449))) (node (node (lf 121506840682651) (lf 819740899860201500) (lf 121506840682651) (lf 121506840682651)) (node (lf 12953559197) (lf 1144024264971305032) (lf 12953559197) (lf 12953559197)) (node (lf 12913288357382309134366) (lf 7674521155976508391444) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3506485) (lf 1071965570348154950) (lf 3506485) (lf 3506485)))) (node (node (node (lf 10000343173) (lf 3391859) (lf 10000343173) (lf 10000343173)) (node (lf 1026915284114751620) (lf 126450682921000) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15369576645) (lf 6051198663690790535176) (lf 15369576645) (lf 15369576645)) (node (lf 7315497005) (lf 972878684648833046) (lf 7315497005) (lf 7315497005))) (node (node (lf 1433745) (lf 94563100622859) (lf 1433745) (lf 1433745)) (node (lf 846771849111306380) (lf 9371972904725949218860) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 99739700883462732043010058) (lf 747672311913824264) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1693419988264484952) (lf 8191327234213792120864) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 1543675913) (lf 1138774) (lf 1543675913) (lf 1543675913)) (node (lf 105015777091751) (lf 12482953274) (lf 105015777091751) (lf 105015777091751)) (node (lf 48934106488855) (lf 7969669056758351577100) (lf 48934106488855) (lf 48934106488855)) (node (lf 3227927) (lf 7305703380186586021930) (lf 3227927) (lf 3227927))) (node (node (lf 8117414157133615890572) (lf 900805693153017884) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 106115691405487) (lf 126450683002956) (lf 106115691405487) (lf 106115691405487)) (node (lf 1892579) (lf 6125057704176870785044) (lf 1892579) (lf 1892579)) (lf 3309887))) (node (node (node (lf 1630343) (lf 3506557) (lf 1630343) (lf 1630343)) (node (lf 26940786663461) (lf 17046683688) (lf 26940786663461) (lf 26940786663461)) (node (lf 8486430125394151096454) (lf 828744803935240200) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 17114718439) (lf 936831192845123606) (lf 17114718439) (lf 17114718439))) (node (node (lf 5435957261) (lf 100064618528822) (lf 5435957261) (lf 5435957261)) (node (lf 16040468655) (lf 9150449851752004452406) (lf 16040468655) (lf 16040468655)) (node (lf 5436465227) (lf 101164197412872) (lf 5436465227) (lf 5436465227)) (node (lf 208915397443676) (lf 828759099465662500) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 85231410240267290920763402) (lf 15436177510) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 9076626847213796245654) (lf 900825484362317888) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 52233044189211) (lf 8191093036038052151308) (lf 52233044189211) (lf 52233044189211)) (node (lf 3522845) (lf 936857586492899398) (lf 3522845) (lf 3522845))) (node (node (lf 10671579287) (lf 119857237147676) (lf 10671579287) (lf 10671579287)) (node (lf 9371810785588751548590) (lf 1144034160575987798) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 15369781444) (lf 7969786154746709934100) (lf 15369781444) (lf 15369781444)) (lf 3342663)))) (node (node (node (node (lf 548883) (lf 3391835) (lf 548883) (lf 548883)) (node (lf 2617548835) (lf 864791188308672552) (lf 2617548835) (lf 2617548835)) (node (lf 869299194305118384) (lf 139653278580836) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1108016365720846502) (lf 6051252714582900473878) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1400971) (lf 1026906483658555399) (lf 1400971) (lf 1400971)) (node (lf 102815948431523) (lf 9150449846254446313516) (lf 102815948431523) (lf 102815948431523)) (node (lf 57729259970569) (lf 7010483398720960593928) (lf 57729259970569) (lf 57729259970569)) (node (lf 679987) (lf 882790196339834906) (lf 679987) (lf 679987))) (node (node (lf 1812127763) (lf 1026922978950807610) (lf 1812127763) (lf 1812127763)) (node (lf 12953460881) (lf 126456051843126) (lf 12953460881) (lf 12953460881)) (node (lf 1712209) (lf 936823496263729160) (lf 1712209) (lf 1712209)) (node (lf 3252619) (lf 8781650068370359042084) (lf 3252619) (lf 3252619))) (node (node (lf 18143888236557) (lf 85767678656540) (lf 18143888236557) (lf 18143888236557)) (node (lf 105015911276699) (lf 9371972915721065496640) (lf 105015911276699) (lf 105015911276699)) (node (lf 6241869901) (lf 8781541968785162420236) (lf 6241869901) (lf 6241869901)) (node (lf 3440941) (lf 8191291225207982391364) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1597587) (lf 3408231) (lf 1597587) (lf 1597587)) (node (lf 3020234789) (lf 1144016568389681192) (lf 3020234789) (lf 3020234789)) (node (lf 14161633475) (lf 6051162634893771505672) (lf 14161633475) (lf 14161633475)) (node (lf 13282128667113555558440) (lf 6494001593950499291158) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 774704907479523466) (lf 1138728) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 11068532859376786243596) (lf 1144008871808516140) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 114912455598217) (lf 8191093033839028895752) (lf 114912455598217) (lf 114912455598217)) (node (lf 8523800631) (lf 972878685319921696) (lf 8523800631) (lf 8523800631))) (node (node (lf 1237015) (lf 1144024264971190283) (lf 1237015) (lf 1237015)) (node (lf 169328146415636) (lf 8043681238323460374586) (lf 169328146415636) (lf 169328146415636)) (node (lf 14564352149) (lf 7453151215494289850380) (lf 14564352149) (lf 14564352149)) (node (lf 3244301) (lf 7305766428382346068006) (lf 3244301) (lf 3244301))) (node (node (lf 121506572230797) (lf 837755297698627612) (lf 121506572230797) (lf 121506572230797)) (node (lf 35738356244535) (lf 9150566955237920948296) (lf 35738356244535) (lf 35738356244535)) (node (lf 139652943790286) (lf 6125012668180596998164) (lf 139652943790286) (lf 139652943790286)) (node (lf 3424567) (lf 999917871512141912) (lf 3424567) (lf 3424567)))) (node (node (node (lf 11074117765) (lf 3424633) (lf 11074117765) (lf 11074117765)) (node (lf 56628540153895) (lf 125351037157416) (lf 56628540153895) (lf 56628540153895)) (node (lf 1026930679425286276) (lf 7010429355525432049672) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1648386740299874350) (lf 855766399552307222) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 1695883) (lf 11543085067) (lf 1695883) (lf 1695883)) (node (lf 3288719399) (lf 7379535399074901999670) (lf 3288719399) (lf 3288719399)) (node (lf 14698537163) (lf 8191120055436793167880) (lf 14698537163) (lf 14698537163)) (node (lf 136905775325369) (lf 6494001601647080685604) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 5972877321) (lf 139646433148939) (lf 5972877321) (lf 5972877321)) (node (lf 135802102669479) (lf 8412697184591615311930) (lf 135802102669479) (lf 135802102669479)) (node (lf 65426780905495) (lf 7010456379322219577356) (lf 65426780905495) (lf 65426780905495)) (node (lf 3408153) (lf 101166881767472) (lf 3408153) (lf 3408153))) (node (node (lf 4228128799) (lf 9150485866255372320796) (lf 4228128799) (lf 4228128799)) (node (lf 106115691372703) (lf 1117012562409111628) (lf 106115691372703) (lf 106115691372703)) (node (lf 1859747) (lf 7010501419716539875348) (lf 1859747) (lf 1859747)) (lf 3408193))) (node (node (node (lf 4899086345) (lf 3408255) (lf 4899086345) (lf 4899086345)) (node (lf 57727649128487) (lf 1144040757645852712) (lf 57727649128487) (lf 57727649128487)) (node (lf 1646665) (lf 7674521149379438624776) (lf 1646665) (lf 1646665)) (node (lf 140203773452495) (lf 999881587628425238) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 3288604689) (lf 12214919222) (lf 3288604689) (lf 3288604689)) (node (lf 12819226791) (lf 9150485880549023481910) (lf 12819226791) (lf 12819226791)) (node (lf 5302214727) (lf 7305793433487435923464) (lf 5302214727) (lf 5302214727)) (node (lf 69826438225983) (lf 7969786163542802956324) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 87421711769747) (lf 16644137080) (lf 87421711769747) (lf 87421711769747)) (node (lf 12886417590) (lf 981890277923455040) (lf 12886417590) (lf 12886417590)) (node (lf 104576584816600607743361050) (lf 7305658327697637818380) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3211559) (lf 1071965575314260038) (lf 3211559) (lf 3211559))) (node (node (lf 14966579351) (lf 126454307012636) (lf 14966579351) (lf 14966579351)) (node (lf 9371806279240076607646) (lf 17046683734) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 1892455) (lf 891813891221798932) (lf 1892455) (lf 1892455)) (lf 3195211)))) (node (node (node (node (lf 1138821) (lf 3211615) (lf 1138821) (lf 1138821)) (node (lf 6644097059) (lf 12214255656) (lf 6644097059) (lf 6644097059)) (node (lf 869298094524989600) (lf 9371981942711529554020) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 9076870067985174806694) (lf 7969714098252183502870) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 42334217707533) (lf 94567328481320) (lf 42334217707533) (lf 42334217707533)) (node (lf 12550758563) (lf 109962706092076) (lf 12550758563) (lf 12550758563)) (node (lf 57730333745161) (lf 7969714090555602108424) (lf 57730333745161) (lf 57730333745161)) (node (lf 2023603) (lf 7010501426313609642016) (lf 2023603) (lf 2023603))) (node (node (lf 14161191059) (lf 1144016569262653498) (lf 14161191059) (lf 14161191059)) (node (lf 483379) (lf 9371972910223507357750) (lf 483379) (lf 483379)) (node (lf 14027448521) (lf 1071931485487693832) (lf 14027448521) (lf 14027448521)) (node (lf 3416479) (lf 7674638259462424887334) (lf 3416479) (lf 3416479))) (node (node (lf 51129505521677) (lf 6862963500321660567580) (lf 51129505521677) (lf 51129505521677)) (node (lf 855787295844221082) (lf 1026930672914759752) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 14832853149) (lf 5682272796012252938260) (lf 14832853149) (lf 14832853149)) (node (lf 3211569) (lf 7969930297422576746566) (lf 3211569) (lf 3211569)))) (node (node (node (lf 872488965) (lf 3162479) (lf 872488965) (lf 872488965)) (node (lf 6778298373) (lf 1144019866924613672) (lf 6778298373) (lf 6778298373)) (node (lf 55530505183301) (lf 7010393326728413020168) (lf 55530505183301) (lf 55530505183301)) (node (lf 15235375275) (lf 7969741119849947774998) (lf 15235375275) (lf 15235375275))) (node (node (lf 385035) (lf 126453166161960) (lf 385035) (lf 385035)) (node (lf 103915460059301) (lf 9150566939844758159404) (lf 103915460059301) (lf 103915460059301)) (node (lf 7969930299079227113608) (lf 828753600028393480) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 17114800375) (lf 7674728328156437577760) (lf 17114800375) (lf 17114800375))) (node (node (lf 5838921751) (lf 622603) (lf 5838921751) (lf 5838921751)) (node (lf 11437260579116744491030) (lf 9371846811632964010042) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 14832672917) (lf 666609717644263436) (lf 14832672917) (lf 14832672917)) (node (lf 3162383) (lf 7969885243834116915238) (lf 3162383) (lf 3162383))) (node (node (lf 103914654638221) (lf 8412553052910864777244) (lf 103914654638221) (lf 103914654638221)) (node (lf 69823350956063) (lf 139651399532616) (lf 69823350956063) (lf 69823350956063)) (node (lf 139652943691934) (lf 6051252713483388846100) (lf 139652943691934) (lf 139652943691934)) (lf 3440955))) (node (node (node (lf 13221798021) (lf 3539321) (lf 13221798021) (lf 13221798021)) (node (lf 88859811120685952419553286) (lf 14630469672) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 98531217785703672605851654) (lf 8191020976244990836744) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2089199) (lf 882787997316579350) (lf 2089199) (lf 2089199))) (node (node (lf 1433759) (lf 1035922481624170540) (lf 1433759) (lf 1433759)) (node (lf 4228243499) (lf 8412553067204515938358) (lf 4228243499) (lf 4228243499)) (node (lf 44535388921869) (lf 7674638242969750470664) (lf 44535388921869) (lf 44535388921869)) (node (lf 136905708208312) (lf 7674593222366639472676) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 5972959241) (lf 1117012563684425818) (lf 5972959241) (lf 5972959241)) (node (lf 100617327796375) (lf 125356808634426) (lf 100617327796375) (lf 100617327796375)) (node (lf 1777753) (lf 6125039685380314759180) (lf 1777753) (lf 1777753)) (node (lf 3244315) (lf 909831590682116158) (lf 3244315) (lf 3244315))) (node (node (lf 6375596059) (lf 1026906483658948636) (lf 6375596059) (lf 6375596059)) (node (lf 105015911309487) (lf 16643981388) (lf 105015911309487) (lf 105015911309487)) (node (lf 59930430971941) (lf 6494001592850987663380) (lf 59930430971941) (lf 59930430971941)) (lf 3195205))) (node (node (node (lf 900799099506311300) (lf 85771235426332) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 57727112224777) (lf 100067101294636) (lf 57727112224777) (lf 57727112224777)) (node (lf 40136939708425) (lf 5903651732698609958920) (lf 40136939708425) (lf 40136939708425)) (node (lf 1949872) (lf 7969714100451206758426) (lf 1949872) (lf 1949872))) (node (node (lf 10805715085) (lf 1035927979182309430) (lf 10805715085) (lf 10805715085)) (node (lf 1450033) (lf 1026920777310109750) (lf 1450033) (lf 1450033)) (node (lf 7449731143) (lf 8191237149027105013768) (lf 7449731143) (lf 7449731143)) (node (lf 14093884496544365527102) (lf 891813892295540772) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 120407060603027) (lf 1117018061242564708) (lf 120407060603027) (lf 120407060603027)) (node (lf 136352328261814) (lf 1026926274868330560) (lf 136352328261814) (lf 136352328261814)) (node (lf 121510733439179) (lf 828755799320117260) (lf 121510733439179) (lf 121510733439179)) (node (lf 3326247) (lf 999917876880851032) (lf 3326247) (lf 3326247))) (node (node (lf 4362346525) (lf 9372062967922403770396) (lf 4362346525) (lf 4362346525)) (node (lf 175926223028256) (lf 1117019159478976598) (lf 175926223028256) (lf 175926223028256)) (node (lf 61029808136231) (lf 855765300040679444) (lf 61029808136231) (lf 61029808136231)) (lf 3342667))))) (node (node (node (node (node (lf 286725) (lf 3244369) (lf 286725) (lf 286725)) (node (lf 864779649745649808) (lf 94563100622888) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 106115691389105) (lf 136354072559706) (lf 106115691389105) (lf 106115691389105)) (node (lf 131407143526567) (lf 8191246162823429537812) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1138699) (lf 864776899690758172) (lf 1138699) (lf 1138699)) (node (lf 32438747504683) (lf 102266124582956) (lf 32438747504683) (lf 32438747504683)) (node (lf 48933166964745) (lf 7674539163777948139528) (lf 48933166964745) (lf 48933166964745)) (node (lf 974947) (lf 828753601236353050) (lf 974947) (lf 974947))) (node (node (lf 14026940553) (lf 102259682131979) (lf 14026940553) (lf 14026940553)) (node (lf 11215841098488869093392) (lf 1026920777310191670) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 16040730831) (lf 891787499989942280) (lf 16040730831) (lf 16040730831)) (node (lf 140204243271902) (lf 8191210142822503530532) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 6862900449933387776138) (lf 1144050654123114616) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 11585104751532957909018) (lf 8486484164185122619456) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 120410684874907) (lf 792710507210866700) (lf 120410684874907) (lf 120410684874907)) (node (lf 3162411) (lf 7674737355146901635140) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1204359) (lf 3342687) (lf 1204359) (lf 1204359)) (node (lf 11476983971) (lf 900822184887795752) (lf 11476983971) (lf 11476983971)) (node (lf 13356277955) (lf 101165808181280) (lf 13356277955) (lf 13356277955)) (node (lf 66527500754985) (lf 6493992586751244533782) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 81000834017446539126980612) (lf 105557411561483) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 24741897609229) (lf 11543347244) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912455614661) (lf 6493992579054663139336) (lf 114912455614661) (lf 114912455614661)) (node (lf 2023543) (lf 6494001599448057430048) (lf 2023543) (lf 2023543))) (node (node (lf 14161240211) (lf 1116998270033264704) (lf 14161240211) (lf 14161240211)) (node (lf 12282388643) (lf 864793388137316410) (lf 12282388643) (lf 12282388643)) (node (lf 1794259) (lf 6124985642184786214924) (lf 1794259) (lf 1794259)) (node (lf 3178761) (lf 891813892429758502) (lf 3178761) (lf 3178761))) (node (node (lf 88521223397525) (lf 8412490002516081475612) (lf 88521223397525) (lf 88521223397525)) (node (lf 12685107373) (lf 1026930672914841672) (lf 12685107373) (lf 12685107373)) (node (lf 69825364418639) (lf 6493929535256949604372) (lf 69825364418639) (lf 69825364418639)) (node (lf 3391797) (lf 972886378143219782) (lf 3391797) (lf 3391797)))) (node (node (node (lf 4630618117) (lf 3342703) (lf 4630618117) (lf 4630618117)) (node (lf 125355869642914) (lf 119852807847976) (lf 125355869642914) (lf 125355869642914)) (node (lf 13490495683) (lf 5534689829625983565832) (lf 13490495683) (lf 13490495683)) (node (lf 130857051963562) (lf 7969786155846221561878) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 1187979) (lf 837764092583575563) (lf 1187979) (lf 1187979)) (node (lf 846773498580123812) (lf 139649520484396) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 1663051) (lf 7674593206973476683784) (lf 1663051) (lf 1663051)) (node (lf 16577781943) (lf 909815092638990368) (lf 16577781943) (lf 16577781943))) (node (node (lf 100066162565254) (lf 119856096297046) (lf 100066162565254) (lf 100066162565254)) (node (lf 105015777091763) (lf 1116994970222952506) (lf 105015777091763) (lf 105015777091763)) (node (lf 120960776175764) (lf 7231799293808627335180) (lf 120960776175764) (lf 120960776175764)) (node (lf 3326223) (lf 8191327237512327004198) (lf 3326223) (lf 3326223))) (node (node (lf 8117414157133615939732) (lf 8412580074508629049372) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 96114251527134608588390430) (lf 9372062992111659581512) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1876195) (lf 7674566191972782178324) (lf 1876195) (lf 1876195)) (lf 3211583))) (node (node (node (lf 1122439) (lf 3416479) (lf 1122439) (lf 1122439)) (node (lf 1035927981061849222) (lf 15301640232) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 127007486189767) (lf 6124994647185017716744) (lf 127007486189767) (lf 127007486189767)) (node (lf 16040911023) (lf 7674755344256643710998) (lf 16040911023) (lf 16040911023))) (node (node (lf 1140957193) (lf 900819990092513334) (lf 1140957193) (lf 1140957193)) (node (lf 11879702699) (lf 8043645207327418089526) (lf 11879702699) (lf 11879702699)) (node (lf 100344827939109294114947140) (lf 891813890416492552) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1007725) (lf 828755800930730020) (lf 1007725) (lf 1007725))) (node (node (lf 50031738724379) (lf 15301959780) (lf 50031738724379) (lf 50031738724379)) (node (lf 7010591510958326464662) (lf 9371972912422530613306) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16711885001) (lf 828752500785184780) (lf 16711885001) (lf 16711885001)) (node (lf 3391773) (lf 891820490707484740) (lf 3391773) (lf 3391773))) (node (node (lf 10805829783) (lf 1035913683047989276) (lf 10805829783) (lf 10805829783)) (node (lf 140200551833775) (lf 1144050653250650188) (lf 140200551833775) (lf 140200551833775)) (node (lf 13134568224772871192612) (lf 8191102047635353419796) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3227975)))) (node (node (node (node (lf 286731) (lf 3408215) (lf 286731) (lf 286731)) (node (lf 105563922088080) (lf 1116987273641295912) (lf 105563922088080) (lf 105563922088080)) (node (lf 106115557171361) (lf 9372063002007264231514) (lf 106115557171361) (lf 106115557171361)) (node (lf 131407143297191) (lf 972858890352525332) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 614411) (lf 981870490002604060) (lf 614411) (lf 614411)) (node (lf 10994520702000933650442) (lf 864785691555921964) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 44535120437257) (lf 6125039683181291503624) (lf 44535120437257) (lf 44535120437257)) (node (lf 1007699) (lf 999900282681540634) (lf 1007699) (lf 1007699))) (node (node (lf 7674638256168252833928) (lf 981886979388424203) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 106114751766673) (lf 8412697182392592056374) (lf 106114751766673) (lf 106114751766673)) (node (lf 14966972615) (lf 909801898499457032) (lf 14966972615) (lf 14966972615)) (node (lf 1148553160883421374) (lf 8191327236412815376420) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 8043618172539877081226) (lf 864776894657396764) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 103916399648923) (lf 136352327729216) (lf 103916399648923) (lf 103916399648923)) (node (lf 990912328639266970) (lf 7969885229540465754124) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3309867) (lf 7674755369545411149892) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1335435) (lf 3457381) (lf 1335435) (lf 1335435)) (node (lf 15235113123) (lf 1026922976333217832) (lf 15235113123) (lf 15235113123)) (node (lf 13624729795) (lf 5534653800828964536328) (lf 13624729795) (lf 13624729795)) (node (lf 57731139051561) (lf 7969732112650693017622) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 6346382602072256233604) (lf 327687) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11068262641749675245580) (lf 1026915279752052780) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 114912455614601) (lf 7305649318299359805448) (lf 114912455614601) (lf 114912455614601)) (node (lf 8121147447) (lf 8191102054232423186464) (lf 8121147447) (lf 8121147447))) (node (node (lf 10537312403) (lf 1026930675263766600) (lf 10537312403) (lf 10537312403)) (node (lf 837769598262853778) (lf 9150449853951027707962) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 14698569875) (lf 7010429357724455305228) (lf 14698569875) (lf 14698569875)) (node (lf 3326217) (lf 999900283486847014) (lf 3326217) (lf 3326217))) (node (node (lf 86322065875085) (lf 100066027552796) (lf 86322065875085) (lf 86322065875085)) (node (lf 12684992669) (lf 119860189937736) (lf 12684992669) (lf 12684992669)) (node (lf 105785658223678075989245982) (lf 7969669061156398088212) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3522869) (lf 936859780147445834) (lf 3522869) (lf 3522869)))) (node (node (node (lf 11074084997) (lf 3252619) (lf 11074084997) (lf 11074084997)) (node (lf 125355869642884) (lf 136347495530536) (lf 125355869642884) (lf 125355869642884)) (node (lf 13490495621) (lf 6124985639985762959368) (lf 13490495621) (lf 13490495621)) (node (lf 1957999) (lf 999900282413105174) (lf 1957999) (lf 1957999))) (node (node (lf 1695889) (lf 94563771711499) (lf 1695889) (lf 1695889)) (node (lf 846773498580074636) (lf 9371981911925203976236) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 12175202411205714526218) (lf 8781397851398063046664) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 206716307161192) (lf 972865487422292000) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 5972877333) (lf 126452897726550) (lf 5972877333) (lf 5972877333)) (node (lf 105015777091735) (lf 1035930175722405946) (lf 105015777091735) (lf 105015777091735)) (node (lf 52232641470535) (lf 6125012663782550487052) (lf 52232641470535) (lf 52232641470535)) (node (lf 3277079) (lf 792726999885283370) (lf 3277079) (lf 3277079))) (node (node (lf 1302559) (lf 109961632350236) (lf 1302559) (lf 1302559)) (node (lf 106115691405471) (lf 136347495612492) (lf 106115691405471) (lf 106115691405471)) (node (lf 15504007363) (lf 6272631656766815633428) (lf 15504007363) (lf 15504007363)) (lf 3326271))) (node (node (node (lf 1122313) (lf 3539325) (lf 1122313) (lf 1122313)) (node (lf 22542605918217) (lf 1035953265466703912) (lf 22542605918217) (lf 22542605918217)) (node (lf 1035937878814244998) (lf 7010438362724686807048) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16040911055) (lf 8191327228716233981974) (lf 16040911055) (lf 16040911055))) (node (node (lf 2214731785) (lf 100061329932299) (lf 2214731785) (lf 2214731785)) (node (lf 11745452199) (lf 109963377180726) (lf 11745452199) (lf 11745452199)) (node (lf 5436465223) (lf 7453340364479616499720) (lf 5436465223) (lf 5436465223)) (node (lf 1810621) (lf 7010555471708161441828) (lf 1810621) (lf 1810621))) (node (node (lf 85232590831888008332066826) (lf 16643981319) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 9076653869361651826838) (lf 109964048269376) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 52232909840411) (lf 738667311682322444) (lf 52232909840411) (lf 52232909840411)) (node (lf 3277089) (lf 972886383511928902) (lf 3277089) (lf 3277089))) (node (node (lf 12819095707) (lf 8412697168098940895260) (lf 12819095707) (lf 12819095707)) (node (lf 9371810785588751548574) (lf 15301640278) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 15369781412) (lf 792714905257377812) (lf 15369781412) (lf 15369781412)) (lf 3457353)))) (node (node (node (node (lf 548899) (lf 3440987) (lf 548899) (lf 548899)) (node (lf 2885984291) (lf 900819985864507432) (lf 2885984291) (lf 2885984291)) (node (lf 869299194305118368) (lf 136354877866086) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1071983720075411622) (lf 6125039690877872898070) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1663115) (lf 1026906486276390940) (lf 1663115) (lf 1663115)) (node (lf 11611234467) (lf 900814488574951468) (lf 11611234467) (lf 11611234467)) (node (lf 57730333810761) (lf 7231844327605877866504) (lf 57730333810761) (lf 57730333810761)) (node (lf 13651140118577370775602) (lf 936833391868379162) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 3422773267) (lf 1035930178205564986) (lf 3422773267) (lf 3422773267)) (node (lf 864788446912544912) (lf 136351656640566) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 12396576851988690042896) (lf 8191327221019652587528) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 3293443) (lf 828755801064947750) (lf 3293443) (lf 3293443))) (node (node (lf 15944730714125) (lf 10469310492) (lf 15944730714125) (lf 15944730714125)) (node (lf 105015911211163) (lf 9372062987713613070400) (lf 105015911211163) (lf 105015911211163)) (node (lf 6241869853) (lf 909804097522712588) (lf 6241869853) (lf 6241869853)) (node (lf 3457325) (lf 936856481612562500) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1597603) (lf 3457383) (lf 1597603) (lf 1597603)) (node (lf 55528357437477) (lf 981890277923356712) (lf 55528357437477) (lf 55528357437477)) (node (lf 15235375299) (lf 6124949611188743929864) (lf 15235375299) (lf 15235375299)) (node (lf 16040878283) (lf 828753600967917590) (lf 16040878283) (lf 16040878283))) (node (node (lf 774704907278172292) (lf 125351036780555) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 97318390292645) (lf 119858310889516) (lf 97318390292645) (lf 97318390292645)) (node (lf 119310502109321) (lf 738665112659066888) (lf 119310502109321) (lf 119310502109321)) (node (lf 7986798679) (lf 101165808025632) (lf 7986798679) (lf 7986798679))) (node (node (lf 3691175955) (lf 119852807847947) (lf 3691175955) (lf 3691175955)) (node (lf 20669825044) (lf 109963645616186) (lf 20669825044) (lf 20669825044)) (node (lf 14832836805) (lf 7674512144379207122956) (lf 14832836805) (lf 14832836805)) (node (lf 3260685) (lf 8191210143922015158310) (lf 3260685) (lf 3260685))) (node (node (lf 88521223348365) (lf 837755298369716252) (lf 88521223348365) (lf 88521223348365)) (node (lf 69823350956091) (lf 125357748158536) (lf 69823350956091) (lf 69823350956091)) (node (lf 122610177917086) (lf 828747003763834900) (lf 122610177917086) (lf 122610177917086)) (node (lf 3522871) (lf 1071978764487688286) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13221601413) (lf 3449251) (lf 13221601413) (lf 13221601413)) (node (lf 88858040197222780681601030) (lf 126450683002920) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1630279) (lf 7305577260705321746440) (lf 1630279) (lf 1630279)) (node (lf 13503584176538181550126) (lf 7453367393773962166294) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1302663) (lf 11543863340) (lf 1302663) (lf 1302663)) (node (lf 4228259887) (lf 837769591349788726) (lf 4228259887) (lf 4228259887)) (node (lf 14698504387) (lf 828759097586614280) (lf 14698504387) (lf 14698504387)) (node (lf 16712122584) (lf 828753601907441700) (lf 16712122584) (lf 16712122584))) (node (node (lf 2214764553) (lf 14630469643) (lf 2214764553) (lf 2214764553)) (node (lf 135802102669463) (lf 8486484160886587736122) (lf 135802102669463) (lf 135802102669463)) (node (lf 103367511432038939215151174) (lf 7453178237092054122508) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3490073) (lf 891809490222497840) (lf 3490073) (lf 3490073))) (node (node (lf 6375612447) (lf 9371846795140289593372) (lf 6375612447) (lf 6375612447)) (node (lf 140200686117047) (lf 1144034160575987788) (lf 140200686117047) (lf 140200686117047)) (node (lf 1876069) (lf 7969732111551181389844) (lf 1876069) (lf 1876069)) (lf 3440961))) (node (node (node (lf 4899282953) (lf 3441023) (lf 4899282953) (lf 4899282953)) (node (lf 57727112241161) (lf 1144050653250650152) (lf 57727112241161) (lf 57727112241161)) (node (lf 44535120453701) (lf 7969669054559328321544) (lf 44535120453701) (lf 44535120453701)) (node (lf 140203773452463) (lf 6125039693076896153626) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 5436088337) (lf 12214255627) (lf 5436088337) (lf 5436088337)) (node (lf 16040452263) (lf 9371846809433940754486) (lf 16040452263) (lf 16040452263)) (node (lf 6375989323) (lf 7453367386077380771848) (lf 6375989323) (lf 6375989323)) (node (lf 14093884496544902529118) (lf 792723701350400036) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 102815008792731) (lf 17046683659) (lf 102815008792731) (lf 102815008792731)) (node (lf 136352328261814) (lf 12885524544) (lf 136352328261814) (lf 136352328261814)) (node (lf 104576584825607806998102042) (lf 7453232280287582666764) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3227943) (lf 972891881070067792) (lf 3227943) (lf 3227943))) (node (node (lf 14966841503) (lf 136349911810076) (lf 14966841503) (lf 14966841503)) (node (lf 1581121) (lf 1035953265466703958) (lf 1581121) (lf 1581121)) (node (lf 61029942616135) (lf 936849887495585812) (lf 61029942616135) (lf 61029942616135)) (lf 3244363)))) (node (node (node (node (lf 1204357) (lf 3244383) (lf 1204357) (lf 1204357)) (node (lf 11208532131) (lf 1026920777309929512) (lf 11208532131) (lf 11208532131)) (node (lf 1597507) (lf 74775045931016) (lf 1597507) (lf 1597507)) (node (lf 66527500755045) (lf 8191075027137100775446) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 42334217674757) (lf 100064618266664) (lf 42334217674757) (lf 42334217674757)) (node (lf 6862972516324592599178) (lf 8412616112101741101100) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 99135754527527676485877828) (lf 8191075019440519381000) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1859795) (lf 7231862355198526914592) (lf 1859795) (lf 1859795))) (node (node (lf 10403111059) (lf 981890281211904064) (lf 10403111059) (lf 10403111059)) (node (lf 417827) (lf 9150620988537844842550) (lf 417827) (lf 417827)) (node (lf 14027399313) (lf 5534689831825006821388) (lf 14027399313) (lf 14027399313)) (node (lf 3449251) (lf 7969786164642314584102) (lf 3449251) (lf 3449251))) (node (node (lf 10478164982626875818004) (lf 7379472334386467536924) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 855787295844155546) (lf 1035937872303718472) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1810589) (lf 5903633724897170210836) (lf 1810589) (lf 1810589)) (node (lf 3244337) (lf 8191291226307494019142) (lf 3244337) (lf 3244337)))) (node (node (node (lf 2483101701) (lf 3244399) (lf 2483101701) (lf 2483101701)) (node (lf 88255274378863047984037892) (lf 13422362664) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 11953832472922519257092) (lf 7231754255613330292744) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 15973761226) (lf 8191102048734865047574) (lf 15973761226) (lf 15973761226))) (node (node (lf 647179) (lf 136348770959400) (lf 647179) (lf 647179)) (node (lf 95119232770189) (lf 9371927868729675431980) (lf 95119232770189) (lf 95119232770189)) (node (lf 936859236700815496) (lf 7010510420318724866056) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16712130791) (lf 882793494874718240) (lf 16712130791) (lf 16712130791))) (node (node (lf 84023517546408279781031942) (lf 125351037075467) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11437512784544503578662) (lf 102260353368122) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 120960776290500) (lf 8781316788803793485836) (lf 120960776290500) (lf 120960776290500)) (node (lf 3211535) (lf 8191246172719034187814) (lf 3211535) (lf 3211535))) (node (node (lf 121506840682637) (lf 9150422815860589019164) (lf 121506840682637) (lf 121506840682637)) (node (lf 69823216705591) (lf 9150611991234194735176) (lf 69823216705591) (lf 69823216705591)) (node (lf 1144036915530023070) (lf 6125039689778361270292) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3473723))) (node (node (node (lf 73735) (lf 3187075) (lf 73735) (lf 73735)) (node (lf 88859811120685952352403462) (lf 1026940568519524392) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 98531217821732469624815622) (lf 666607518621007880) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1958095) (lf 7674737329858134196246) (lf 1958095) (lf 1958095))) (node (node (lf 1695903) (lf 1116987274916986924) (lf 1695903) (lf 1695903)) (node (lf 7449468971) (lf 9150422830154240180278) (lf 7449468971) (lf 7449468971)) (node (lf 42336231399437) (lf 7969786148149640167432) (lf 42336231399437) (lf 42336231399437)) (node (lf 16711876792) (lf 7969741127546529169444) (lf 16711876792) (lf 16711876792))) (node (node (lf 1261056276323024916) (lf 1144034161448697946) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 105015642742935) (lf 126456320278586) (lf 105015642742935) (lf 105015642742935)) (node (lf 66526426882121) (lf 828750301761896460) (lf 66526426882121) (lf 66526426882121)) (node (lf 3277083) (lf 936853188446388286) (lf 3277083) (lf 3277083))) (node (node (lf 4228112407) (lf 1116978477548535836) (lf 4228112407) (lf 4228112407)) (node (lf 105015911309471) (lf 17046683724) (lf 105015911309471) (lf 105015911309471)) (node (lf 57731139018789) (lf 828753600833699860) (lf 57731139018789) (lf 57731139018789)) (lf 3227973))) (node (node (node (lf 900799099506311300) (lf 774704900767711243) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 57727649128457) (lf 8412535047308448284716) (lf 57727649128457) (lf 57727649128457)) (node (lf 48933703852103) (lf 6051225685288554807304) (lf 48933703852103) (lf 48933703852103)) (node (lf 15973613744) (lf 720660609754202138) (lf 15973613744) (lf 15973613744))) (node (node (lf 11879456909) (lf 1116992772475125814) (lf 11879456909) (lf 11879456909)) (node (lf 26941189365801) (lf 1035927976699068470) (lf 26941189365801) (lf 26941189365801)) (node (lf 7449862223) (lf 882780300735184904) (lf 7449862223) (lf 7449862223)) (node (lf 140204310388959) (lf 909828290805055524) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 120409073885339) (lf 1144039658134208523) (lf 120409073885339) (lf 120409073885339)) (node (lf 16644571321) (lf 1035933474257289280) (lf 16644571321) (lf 16644571321)) (node (lf 121510733373595) (lf 7305676342096147333132) (lf 121510733373595) (lf 121510733373595)) (node (lf 3375401) (lf 118759604682840) (lf 3375401) (lf 3375401))) (node (node (lf 35736342732817) (lf 819749693805658152) (lf 35736342732817) (lf 35736342732817)) (node (lf 175926222913568) (lf 1144040757645852758) (lf 175926222913568) (lf 175926222913568)) (node (lf 108203214782563847118798918) (lf 7453367392674450538516) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3457357))))) (node (node (node (node (node (lf 548869) (lf 3293521) (lf 548869) (lf 548869)) (node (lf 88521290514576) (lf 11543085096) (lf 88521290514576) (lf 88521290514576)) (node (lf 106115691389089) (lf 139652607492186) (lf 106115691389089) (lf 106115691389089)) (node (lf 127008828350631) (lf 891794097059708948) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 106507) (lf 900805696709787676) (lf 106507) (lf 106507)) (node (lf 32438613270563) (lf 8412553061706957799468) (lf 32438613270563) (lf 32438613270563)) (node (lf 57729259986953) (lf 8191047997842755108872) (lf 57729259986953) (lf 57729259986953)) (node (lf 974931) (lf 7305676349792728727578) (lf 974931) (lf 974931))) (node (node (lf 11879587985) (lf 102263910137914) (lf 11879587985) (lf 11879587985)) (node (lf 11215908654132681310224) (lf 1035927976699150390) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 13893198023) (lf 8781541966586139164680) (lf 13893198023) (lf 13893198023)) (node (lf 140204243271870) (lf 8191246171619522560036) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 8043492070650799079562) (lf 774704900767809564) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 11585104751532957843482) (lf 9371927879724791709760) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 999920078253867210) (lf 936849886958714892) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3195179) (lf 7969885260326791331908) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1335431) (lf 3514795) (lf 1335431) (lf 1335431)) (node (lf 12013854883) (lf 102259682132008) (lf 12013854883) (lf 12013854883)) (node (lf 13624713411) (lf 972865488697360416) (lf 13624713411) (lf 13624713411)) (node (lf 57731273269289) (lf 828752501456273430) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 95117487743109) (lf 105562444922920) (lf 95117487743109) (lf 95117487743109)) (node (lf 26941055082509) (lf 1116987273641558060) (lf 26941055082509) (lf 26941055082509)) (node (lf 119310502125765) (lf 828752500516749320) (lf 119310502125765) (lf 119310502125765)) (node (lf 8523817079) (lf 828753601639006240) (lf 8523817079) (lf 8523817079))) (node (node (lf 7748434236364146507923) (lf 109960223178824) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12282388627) (lf 8043645209526441345082) (lf 12282388627) (lf 12282388627)) (node (lf 1728707) (lf 6272559594774731063308) (lf 1728707) (lf 1728707)) (node (lf 3211529) (lf 909828290939273254) (lf 3211529) (lf 3211529))) (node (node (lf 88521223397517) (lf 9150359765465805717532) (lf 88521223397517) (lf 88521223397517)) (node (lf 12685107357) (lf 1035937872303800392) (lf 12685107357) (lf 12685107357)) (node (lf 12913148743045081579550) (lf 828744804740546580) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3424565) (lf 999907975907491910) (lf 3424565) (lf 3424565)))) (node (node (node (lf 4630814725) (lf 3482023) (lf 4630814725) (lf 4630814725)) (node (lf 1026915284114751620) (lf 622632) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 125907571876035) (lf 5682263782215928414216) (lf 125907571876035) (lf 125907571876035)) (node (lf 7315693645) (lf 855785094336987158) (lf 7315693645) (lf 7315693645))) (node (node (lf 1187975) (lf 864785690750451723) (lf 1187975) (lf 1187975)) (node (lf 792728653582860428) (lf 8486529189186280128556) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 50033081294923) (lf 7969741112153366380552) (lf 50033081294923) (lf 50033081294923)) (node (lf 1144050661371723958) (lf 7969930276531855818784) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 819742003734659206) (lf 1106006) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 101717107957927) (lf 1144016568389828666) (lf 101717107957927) (lf 101717107957927)) (node (lf 52232775721031) (lf 7453160222693544607756) (lf 52232775721031) (lf 52232775721031)) (node (lf 3162391) (lf 999890383721447462) (lf 3162391) (lf 3162391))) (node (node (lf 8117414157133615939724) (lf 9150449837458353291292) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 96114251522628260181950494) (lf 704588) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 15369789635) (lf 7969714097152671875092) (lf 15369789635) (lf 15369789635)) (lf 3244351))) (node (node (node (lf 1237127) (lf 3441021) (lf 1237127) (lf 1237127)) (node (lf 1035927981531652230) (lf 15435874344) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 127007486173379) (lf 6272568599774962565128) (lf 127007486173379) (lf 127007486173379)) (node (lf 17114718415) (lf 7969930271034297679894) (lf 17114718415) (lf 17114718415))) (node (node (lf 2214731789) (lf 100060658843659) (lf 2214731789) (lf 2214731789)) (node (lf 11879702695) (lf 105565330604086) (lf 11879702695) (lf 11879702695)) (node (lf 100344827939107644646129676) (lf 936849886690279432) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1007709) (lf 7305676355290286866468) (lf 1007709) (lf 1007709))) (node (node (lf 50031738740763) (lf 15436144742) (lf 50031738740763) (lf 50031738740763)) (node (lf 9076653869361651925158) (lf 9372062984415078187066) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16644776136) (lf 7305649320498383061004) (lf 16644776136) (lf 16644776136)) (node (lf 3440925) (lf 936856486981271620) (lf 3440925) (lf 3440925))) (node (node (lf 12819112095) (lf 1116978477548617756) (lf 12819112095) (lf 12819112095)) (node (lf 140200551833759) (lf 14630469718) (lf 140200551833759) (lf 140200551833759)) (node (lf 13134568226422339960868) (lf 747678908983590932) (lf 13134568226422339960868) (lf 13134568226422339960868)) (lf 3260743)))) (node (node (node (node (lf 548875) (lf 3424599) (lf 548875) (lf 548875)) (node (lf 105563922071696) (lf 1144008871808172072) (lf 105563922071696) (lf 105563922071696)) (node (lf 106115557105825) (lf 126459138850916) (lf 106115557105825) (lf 106115557105825)) (node (lf 135805189808295) (lf 7010456384819777716246) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1155211) (lf 10469212171) (lf 1155211) (lf 1155211)) (node (lf 102816082665643) (lf 8043645201829859950636) (lf 102816082665643) (lf 102816082665643)) (node (lf 57730333745221) (lf 6493974564656153624584) (lf 57730333745221) (lf 57730333745221)) (node (lf 1007667) (lf 8191210137324945391642) (lf 1007667) (lf 1007667))) (node (node (lf 1204243) (lf 12483387450) (lf 1204243) (lf 1204243)) (node (lf 12953460909) (lf 9150566945342316298294) (lf 12953460909) (lf 12953460909)) (node (lf 16040714439) (lf 7969930263337716285448) (lf 16040714439) (lf 16040714439)) (node (lf 3187075) (lf 972867686445547556) (lf 3187075) (lf 3187075))) (node (node (lf 1286173) (lf 900805692213231644) (lf 1286173) (lf 1286173)) (node (lf 103916399583387) (lf 139650862661696) (lf 103916399583387) (lf 103916399583387)) (node (lf 999919527894007962) (lf 8191246158425383026700) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3326251) (lf 909834883848290372) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1597579) (lf 3506533) (lf 1597579) (lf 1597579)) (node (lf 1351717) (lf 1035930175722176552) (lf 1351717) (lf 1351717)) (node (lf 14161600707) (lf 5682227753418909384712) (lf 14161600707) (lf 14161600707)) (node (lf 66527500509225) (lf 8191093041535610290198) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 702640716170477700) (lf 1105960) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 11068532859376786292772) (lf 1035922479141011500) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 119310502125705) (lf 7674584199774221926408) (lf 119310502125705) (lf 119310502125705)) (node (lf 8523800679) (lf 747685506053357600) (lf 8523800679) (lf 8523800679))) (node (node (lf 10537312389) (lf 1035937874518523976) (lf 10537312389) (lf 10537312389)) (node (lf 20669939748) (lf 900822185156345914) (lf 20669939748) (lf 20669939748)) (node (lf 14832836819) (lf 7231790286609372577804) (lf 14832836819) (lf 14832836819)) (node (lf 3178765) (lf 101166210678822) (lf 3178765) (lf 3178765))) (node (node (lf 103914386186389) (lf 8412535038512355262492) (lf 103914386186389) (lf 103914386186389)) (node (lf 864795044787617948) (lf 8412697192288196706376) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 140202699612367) (lf 675621314945531924) (lf 140202699612367) (lf 140202699612367)) (node (lf 3359031) (lf 972891875701358672) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13221568645) (lf 3375481) (lf 13221568645) (lf 13221568645)) (node (lf 1368103) (lf 139646433067048) (lf 1368103) (lf 1368103)) (node (lf 125907571875973) (lf 6493920521460625080328) (lf 125907571875973) (lf 125907571875973)) (node (lf 1648386740300070958) (lf 101165136936982) (lf 1648386740300070958) (lf 1648386740300070958))) (node (node (lf 1302667) (lf 981879282806915079) (lf 1302667) (lf 1302667)) (node (lf 1433647) (lf 9372062976718496792620) (lf 1433647) (lf 1433647)) (node (lf 12175256455500821782538) (lf 6494019600652427411464) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 206716307161176) (lf 999887085186564128) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 2214780937) (lf 126453166162006) (lf 2214780937) (lf 2214780937)) (node (lf 135802505339063) (lf 1116994970223034426) (lf 135802505339063) (lf 135802505339063)) (node (lf 47834326425623) (lf 6272586616372495335436) (lf 47834326425623) (lf 47834326425623)) (node (lf 3293463) (lf 855785096081817648) (lf 3293463) (lf 3293463))) (node (node (lf 2214846491) (lf 8412616103305648078876) (lf 2214846491) (lf 2214846491)) (node (lf 140200686117051) (lf 14630469708) (lf 140200686117051) (lf 140200686117051)) (node (lf 15504007331) (lf 6493992585651732906004) (lf 15504007331) (lf 15504007331)) (lf 3350935))) (node (node (node (lf 4899020805) (lf 3359103) (lf 4899020805) (lf 4899020805)) (node (lf 57727112241189) (lf 1117018059967332392) (lf 57727112241189) (lf 57727112241189)) (node (lf 1035941177416278150) (lf 7305586267904576503816) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 17114718415) (lf 972859989864153110) (lf 17114718415) (lf 17114718415))) (node (node (lf 3288473609) (lf 981884780365135883) (lf 3288473609) (lf 3288473609)) (node (lf 12819226795) (lf 8412616117599299239990) (lf 12819226795) (lf 12819226795)) (node (lf 6376005711) (lf 8191210127429340741640) (lf 6376005711) (lf 6376005711)) (node (lf 1802428) (lf 7305703376888051138596) (lf 1802428) (lf 1802428))) (node (node (lf 85232590957989897477251082) (lf 16644104312) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 9076653868811560468630) (lf 9150485886046581620800) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 104576584825608357357961290) (lf 6272640659568023879692) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3227941) (lf 999907981276201030) (lf 3227941) (lf 3227941))) (node (node (lf 14966579355) (lf 9150566931048665137180) (lf 14966579355) (lf 14966579355)) (node (lf 9371810785588751483038) (lf 15435874390) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 125909249589412) (lf 855785094202769428) (lf 125909249589412) (lf 125909249589412)) (lf 3490121)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490139) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2886000675) (lf 100060658843688) (lf 2886000675) (lf 2886000675)) (node (lf 869299194305052832) (lf 139653412798566) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1108012517094375590) (lf 828750302432985110) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1155085) (lf 1144000076588236828) (lf 1155085) (lf 1155085)) (node (lf 12550774955) (lf 900814489246040108) (lf 12550774955) (lf 12550774955)) (node (lf 48933703852041) (lf 7305631303900850290696) (lf 48933703852041) (lf 48933703852041)) (node (lf 2023651) (lf 6125057710773940551712) (lf 2023651) (lf 2023651))) (node (node (lf 10134659219) (lf 1116994971498381370) (lf 10134659219) (lf 10134659219)) (node (lf 1466419) (lf 139650191573046) (lf 1466419) (lf 1466419)) (node (lf 12396576851988690042896) (lf 972852293282758664) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 3318163) (lf 828759099599880230) (lf 3318163) (lf 3318163))) (node (node (lf 51129237069837) (lf 1026906483658653724) (lf 51129237069837) (lf 51129237069837)) (node (lf 102816351084699) (lf 109956934762568) (lf 102816351084699) (lf 102816351084699)) (node (lf 6241755165) (lf 972854492306014220) (lf 6241755165) (lf 6241755165)) (node (lf 3522861) (lf 972885278631592004) (lf 3522861) (lf 3522861)))) (node (node (node (lf 7158066364012550996100) (lf 3309929) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 6778331173) (lf 12885426216) (lf 6778331173) (lf 6778331173)) (node (lf 8338874188302428700867) (lf 6272523563778688778248) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 16040878251) (lf 7305658333195195957270) (lf 16040878251) (lf 16040878251))) (node (node (lf 253969) (lf 125353654517800) (lf 253969) (lf 253969)) (node (lf 103915728511147) (lf 8412697176895033917484) (lf 103915728511147) (lf 103915728511147)) (node (lf 119311039013001) (lf 6272640657369000624136) (lf 119311039013001) (lf 119311039013001)) (node (lf 7986798647) (lf 855771897110446112) (lf 7986798647) (lf 7986798647))) (node (node (lf 3691241495) (lf 119856096297036) (lf 3691241495) (lf 3691241495)) (node (lf 1499191) (lf 8412616119798322495546) (lf 1499191) (lf 1499191)) (node (lf 14832836757) (lf 7969660049559096819724) (lf 14832836757) (lf 14832836757)) (node (lf 3293453) (lf 855775195645329446) (lf 3293453) (lf 3293453))) (node (node (lf 103914654638229) (lf 8043618171436002656284) (lf 103914654638229) (lf 103914654638229)) (node (lf 69823350956087) (lf 126457259802696) (lf 69823350956087) (lf 69823350956087)) (node (lf 139652943790238) (lf 7010456383720266088468) (lf 139652943790238) (lf 139652943790238)) (lf 3359035))) (node (node (node (lf 11074183301) (lf 3473785) (lf 11074183301) (lf 11074183301)) (node (lf 88859811084653856798556166) (lf 136347495612456) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 56630687899719) (lf 7674512142180183867400) (lf 56630687899719) (lf 56630687899719)) (node (lf 13503584176538181550126) (lf 7674728322658879438870) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1433735) (lf 1026915279751708683) (lf 1433735) (lf 1433735)) (node (lf 7449485359) (lf 8043618185729653817398) (lf 7449485359) (lf 7449485359)) (node (lf 981897982089117834) (lf 7010555456314998652936) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16712122552) (lf 7010510435711887654948) (lf 16712122552) (lf 16712122552))) (node (node (lf 5972959253) (lf 14630871130) (lf 5972959253) (lf 5972959253)) (node (lf 105015642841255) (lf 9150566947541339553850) (lf 105015642841255) (lf 105015642841255)) (node (lf 103367511432038939215151126) (lf 7969687071156861091852) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3162395) (lf 882809992917844030) (lf 3162395) (lf 3162395))) (node (node (lf 2080595991) (lf 85767678951452) (lf 2080595991) (lf 2080595991)) (node (lf 140200686117039) (lf 15301640268) (lf 140200686117039) (lf 140200686117039)) (node (lf 57731139264549) (lf 8191093040436098662420) (lf 57731139264549) (lf 57731139264549)) (lf 3522881))) (node (node (node (lf 79791760605864921497911300) (lf 3539327) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 26940786647049) (lf 7379517379178834346028) (lf 26940786647049) (lf 26940786647049)) (node (lf 48933166964805) (lf 8191029983444245594120) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040730801) (lf 828750302701420570) (lf 16040730801) (lf 16040730801))) (node (node (lf 5436219409) (lf 12214951990) (lf 5436219409) (lf 5436219409)) (node (lf 16040583343) (lf 100061330112566) (lf 16040583343) (lf 16040583343)) (node (lf 7449731147) (lf 7674728314962298044424) (lf 7449731147) (lf 7449731147)) (node (lf 14093884496544902529086) (lf 855785095276511268) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 120407194837147) (lf 17046790270) (lf 120407194837147) (lf 120407194837147)) (node (lf 136352328261814) (lf 1116998268757835840) (lf 136352328261814) (lf 136352328261814)) (node (lf 122610379350219) (lf 747674510937079820) (lf 122610379350219) (lf 122610379350219)) (node (lf 3260711) (lf 999913478834339920) (lf 3260711) (lf 3260711))) (node (node (lf 1318945) (lf 139648446742556) (lf 1318945) (lf 1318945)) (node (lf 35738356162593) (lf 1117018059967332438) (lf 35738356162593) (lf 35738356162593)) (node (lf 61029942616103) (lf 972878684514615316) (lf 61029942616103) (lf 61029942616103)) (lf 3260747)))) (node (node (node (node (lf 1335429) (lf 3277151) (lf 1335429) (lf 1335429)) (node (lf 11476967587) (lf 1035927976698888232) (lf 11476967587) (lf 11476967587)) (node (lf 4765294659) (lf 666609718919331852) (lf 4765294659) (lf 4765294659)) (node (lf 57731273498697) (lf 720658410730946582) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 42334217805837) (lf 100059182333963) (lf 42334217805837) (lf 42334217805837)) (node (lf 1417261) (lf 8486403088396713525292) (lf 1417261) (lf 1417261)) (node (lf 99135754527523827993837576) (lf 720650714149552136) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 1859763) (lf 7969732118148251156512) (lf 1859763) (lf 1859763))) (node (node (lf 12013723795) (lf 12885426187) (lf 12013723795) (lf 12013723795)) (node (lf 417811) (lf 9371981917422762115126) (lf 417811) (lf 417811)) (node (lf 114912791167120) (lf 5682263784414951669772) (lf 114912791167120) (lf 114912791167120)) (node (lf 3514795) (lf 792724800862027814) (lf 3514795) (lf 3514795))) (node (node (lf 10478164982626875817996) (lf 774704902915325980) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 846779546229620890) (lf 1144024264971223112) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1826911) (lf 6051207677487115059220) (lf 1826911) (lf 1826911)) (node (lf 3260721) (lf 936857581124190278) (lf 3260721) (lf 3260721)))) (node (node (node (lf 4630585349) (lf 3260783) (lf 4630585349) (lf 4630585349)) (node (lf 125905692565667) (lf 1026930672914726952) (lf 125905692565667) (lf 125905692565667)) (node (lf 97926681079912863791333380) (lf 7453115184498247565320) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15973761194) (lf 747680008495218710) (lf 15973761194) (lf 15973761194))) (node (node (lf 647199) (lf 139646432772107) (lf 647199) (lf 647199)) (node (lf 103915728511141) (lf 125355869110316) (lf 103915728511141) (lf 103915728511141)) (node (lf 972888033719779464) (lf 7231871349203642138632) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16712130743) (lf 7674737335355692335136) (lf 16712130743) (lf 16712130743))) (node (node (lf 819742003734659206) (lf 125353654517836) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 11437512784544503578646) (lf 981886979388571706) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 120960776290452) (lf 6051207673089068548108) (lf 120960776290452) (lf 120960776290452)) (node (lf 3244303) (lf 891803992664358950) (lf 3244303) (lf 3244303))) (node (node (lf 103914386137229) (lf 7379562406379015110684) (lf 103914386137229) (lf 103914386137229)) (node (lf 69823216705567) (lf 9371972920119112007752) (lf 69823216705567) (lf 69823216705567)) (node (lf 1859683) (lf 6493974571253223391252) (lf 1859683) (lf 1859683)) (lf 3506491))) (node (node (node (lf 188423) (lf 3219847) (lf 188423) (lf 188423)) (node (lf 127005875298467) (lf 1035947767908483112) (lf 127005875298467) (lf 127005875298467)) (node (lf 98531217821735768226848774) (lf 5682272789415183171592) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1958063) (lf 7969885235038023893014) (lf 1958063) (lf 1958063))) (node (node (lf 1695919) (lf 1144008871808172043) (lf 1695919) (lf 1695919)) (node (lf 4228243495) (lf 7379562420672666271798) (lf 4228243495) (lf 4228243495)) (node (lf 59928820162629) (lf 792708308187611144) (lf 59928820162629) (lf 59928820162629)) (node (lf 1040507) (lf 8191102056431446442020) (lf 1040507) (lf 1040507))) (node (node (lf 1261056275651919880) (lf 15301640199) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 135802505322663) (lf 136351925076026) (lf 135802505322663) (lf 135802505322663)) (node (lf 5973401673) (lf 7010483400919983849484) (lf 5973401673) (lf 5973401673)) (node (lf 3293467) (lf 972881985465417790) (lf 3293467) (lf 3293467))) (node (node (lf 6375596055) (lf 1144000075715411996) (lf 6375596055) (lf 6375596055)) (node (lf 140200551866551) (lf 1035953265466703948) (lf 140200551866551) (lf 140200551866551)) (node (lf 13134568226422340206660) (lf 7231871355800711905300) (lf 13134568226422340206660) (lf 13134568226422340206660)) (lf 3342661))) (node (node (node (lf 109960357789828) (lf 819740903416971292) (lf 109960357789828) (lf 109960357789828)) (node (lf 10920940888539839889416) (lf 7379535393577343860780) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 57729796874311) (lf 6125012661583527231496) (lf 57729796874311) (lf 57729796874311)) (node (lf 15973613744) (lf 6493992588950267789338) (lf 15973613744) (lf 15973613744))) (node (node (lf 14026940557) (lf 864793387331960843) (lf 14026940557) (lf 14026940557)) (node (lf 35737416605737) (lf 1116992771199696950) (lf 35737416605737) (lf 35737416605737)) (node (lf 14027448523) (lf 7674737322161552801800) (lf 14027448523) (lf 14027448523)) (node (lf 140204310388927) (lf 936849888569327652) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 120407194820755) (lf 1144039659006836836) (lf 120407194820755) (lf 120407194820755)) (node (lf 1531963) (lf 1144019866924793920) (lf 1531963) (lf 1531963)) (node (lf 122610245066955) (lf 7453250294686092181516) (lf 122610245066955) (lf 122610245066955)) (node (lf 3408169) (lf 122058139566174) (lf 3408169) (lf 3408169))) (node (node (lf 10625612834976808796176) (lf 837764092583575592) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 106115691421881) (lf 1144050653250650198) (lf 106115691421881) (lf 106115691421881)) (node (lf 108203214782563847118798886) (lf 7674728321559367811092) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3490125))))))
set_option maxRecDepth 524288 in
private def p32524 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x420a39fc0c30e7e1ca403b47458e8a030a897c6f3078d44b613e84870e270174389512b8e76030a5c3c6f307ee15b45c35129849a095a88bd1170185407680e8306909721944258694a24f0ed4508512580ae04c2891c30f082d44861c083c2a23f1ca43ce511d87ee0c1a88dc6f30ca94286850825aa2331bcc1e251178e821f2642087c8a127005c06190930e211e36411878ca22b045c889414380ce050a889c06703e60502887c067022e443a3eec84d0fb9444610f82c8a21f07940a047eb8f9e1faa886d0e32217417c86c47198e32030a884c21f04851cf639e80c2a12b0e04061909502d5441e208837c9fd7030c28c8feb0e7544161758678a20743bc1fe509f843a427a880c7290e650a261c08288a0ef01a483b50ff81160a2287ec2ff07f943ee1da83f8a1f3077c0ee9063070a43de43987b990ca1ee23c5c8410f1543d6032804b20dd43ce871831b20c1408e032804b204543c618782428e6f20243e7873888d301ac280842508d10b063c688230e6d02b604780fd058202b2877c8530fa91c564118714a1db0b9c13050eb8d9a43a6375885110ca218a3c0c8470f01439e06480d5215543960338117028541de1739076a1c71a9c36650e190e6204e4328812a1bf1ab4366833d04e60fe286ec74b0f11214e42a8852a1b71d0c06147d186360cc23dbc3f90fa21eda86cc31b065d435e0f683f28e371c6c37550d58c3a3f52869c321077a0e1283ec0fb20f921be438886f20c5434628280e0a19f0414340508780ce07c484350c38636430a866c28b0f0f030c84987868f0b21743c250cb842e17ec12e50c9909a1dd2863c1f1218b0d340a24729909a1ca20a2c0670289429602f80c3214a04f2861c32f208a0e12860c8710f6d42fe084820ca17b03741f950bb865e42b682f86cc8163023c0584731a15a1cc285cc787215b42b418250b790be1cc27ecd07f06091c8e34a86eb1fb2212237cc7230df142c63919062815b014c05650a390be1e1a850d0a30ee91dc603090b08e331cec42e872e8e2f1fac06187190e891c3e3b887790e1e1c5c39287e921411f9639f80c28e27030c39d873f0e1e1c4c39287e52143428403b50b5909a1f92859c77910461fa2858c21704ad42be211855108c142b642f879aa157012c03c50a9812a429e27f80e08e9721343a550a58e96428e426873e8f431c5c3d050a1800e116a83ec08f036a41f23a3c85d0e8d427e17980690696098284ec8410eb9426e11b8beca133023c057508ba1161dc284bc85d0ee11d6642f87588fc321743f050958eb2424e42f873ca12310241f7418981220622847c0c90629423607c80788e9b1d344208776a117217439250898e2e1de2843c34d027d09363bc80c30e2e1d0a122c245003e0932842c4b500fd0636048818ca107085c12a418d823a0632840c30320ff030c3cc885d0e7541f602880aca0f7032406583f2a0f301a41799077843a098203fc06500fd2ace3558ab2a0eb01ac212846ca0e7008401a82429fc7013c7f150718dee1c8e437872310c32184375506f820201e2836c09103193f3628685bc87db1a9c7e643eb87da036c1f5506b81ba0fba3dac6610e0d1c8639087b4a08b41143db5069844e08a435150678aca1b52832c1650339418e3539048a07b40f43db50618662417e42887a590ca1e9238ec8530e3a1f541fc505d85f60fe282dc70f1002145a82cc6bf06e21b5a82bc6b508ae155282ac0df0b75414e35f83710db1414680280368fa31c8c3e8504f843e014c123504d8d661be2825c3fb067e1f443d7c8710f5d412636f86f88f4f1e9c1fd871d0fa9411e437904590e21e8a821c331200f1bac80387a6a08304ec19f481184a60cf23b1c81110e21d8a3aac6bb0e0d1c7e38f8754a07f21c4408503d90e2213a81dc1070629202e438880aa0731d9c81bc8550f4d40d6189830b01c140ce09d8556a0630eac377502f85de0a72816c6b3076e0cf2815c221043e0e7a814c21f05760a72813c3cf073540960329023820601e27f4c42d1fd140868108d0f08fe3402810d0131a26120c67f501f826200c4124501d8ee221743cc501b874a0e7a80cc0c9019a16d23e1c85d0f85405e1d486eea02b033406e8206a027125423e8d04a02301ac234407b80ca040403d500f8fce4036420874ca017034c06c8036a0131bac415900790aa219a802c22104461a8a801c06b0a0e11a2800c6bb0b653ffe03586d50d7a11c27fec6790d020bac7fdc51101c13fe62818ff783d216d236dc6bd0db53fd608081e5040d3fce0808ff180ca01e2107c10100ca12d403d4209841e03241044fef80ca040c03e4fed8fc23fae42e88009fd3025428384d69fc302542138fe08b6f140403584a5084a11aa2d9c5b701ba16ca7f3c1e90a0616e27f2c0650a0212b42354fe380ca0414259807a9fc313fc26b4fdf8a0212b42344fbf8dd60fe443188650fa51c6e433871d0f4e218c38d88511f7d3f761d686ee9fb715bc37588111fb321c44304fd7844a0a727eac6cd0bc22144414c86510513f4e37085930c960abc7e8c6eb0f2a211c4344fcf8c1a3ee27e6c6cd0dee3f2e4278fc990e221ba7e3c6ab0ac21b3a7e2c125030d3f0e35686ce9f83149c29480369f7f1b3c7dec689065d3eee371832107660e0a7dcc22505da09a27dbcb030aba2bb224ec4570939) (ReplayFast.packedGroup 6 0x740a05117a22e0a328fdc2e9020e102418a51f9a11609528fbc4ef104d47d60188130a3e7102c37751f1866e05128f7c8090a3147b63378704a3d7421c8f4c01d1fe1479e2e285eaa3cb196c32051d387de0fc41d391d2a3470b6410b808b00c21f9486d90c90f1a468a8f1c2eb0629458e0339162a3c3036c10251df8b8217928eec0df0a3d476e0fa83e88eaf0e0416d87570f0a475c008828ca3b3014484c51d7870207640b551d587e2474e191839e879b0f3407051d185d207d48ab4ffb83ea3fea8e7c5cb0c85473620f8458a397197407051c984ae005422d51c78a1a11c28e2c2d30bee19427fdc2f71ff5470e286846ea383171432151bf83e244a28dec4250a1a40428ddc31b070546e627080a29b17362c2fc8d94a36f140480851b58fa60fe28d9c425202146c601a8452a35f209c3a287250fd601dc8d6c00708b146ae12b87730fb611028d4c5510279469e2128470a34b165c8a751a384aa0a3419b91a186fe0fa28cfc5f308e146760299098a3371ca403b51998a1e109423551978d2a1e8a8cac04d1fe1445e88b8788a32717e48c8c41f08b5463e2808470a31b101c1b9518b809242628c4c2f7230f143c07051858e0616ea8c1c70305ee0fc28c0d0090bc945fe07d80b0a2fb11cc28f517b83e205128b5c0ff2131456607f80b0a1730b4485c514f8dd61f5c1fd4429885610a4351514b83b6209a89cc1bb037a1bba89bc7af0f4544ce16882a12173085485c828aa25b012c7f850e7822e439c0a0512b8212147a894c11702814476388903721b1446e39880a0a22f43248a440af80a206d4057436da1461f121b2c3650d360db2859d0b308b543e627e911aa1a7018489450a180c2428237cc6df0df1432e046912ca18713cc8a7501d85a64072858c1d721f11c3e031870ea15f0b6c88b50ab80c245aa144c08b051141360789138a03f13bc28c501385aa4472438c08d229521b616f913690d7018c865486989ea42ba432c6df21610fb636f83ec90c7015c80f485f80d6456242ec0872265215637190c2909b1b8c869484780ae090a422c6df2099210e24b901280ef017403b45758dc215d22b7c6e10add05ae044816a84ab018412a40a5810e0292145c08b051505b6044816c82e302240b8445d80c6117222dc06308b5028604380a0899b0234266445980c61162230c06308c1117e031845e82df02240b7425980c2096212ec06104b9095e030825684b7018412d413d80be04f2265c08d0995133e04684ce8147021c051428d81160a32268c08d09a11bd636f86f487071b8c1c145738dc215ca2b8c6e10ae10e263718388870f1b8c1c343858dc60e1237bc6df0ded1bee36f86fa9083019c855480f90aa203a3d9c8550f6520ae42a882a90772194431479190ca1e423b2c8650ec91dbe426876e904f217489547f190ba20ea3ecc85d0fe11f5e3ec87d68f831f643e047ad8fb21eb23cbc7d90f2d1e0e3ec87828ed71f643b54817904e205a3ffc8270ffd1fbe41387ee8ed3209c3b44835908e20d23fec8470ff91fb642387ec905b211c416469590e21a523e7c7cf108920e63e78838904b1f3c41248098f9e20223efc7cf0fbd208e4118842906f208c41b481f9082207a3b6c8410ed9005e42f80168fb7217c3ed46eb90da1baa433c86b0dd5218e43186ea909321a4375471190ce1baa34ac8490d29005e3888016a2f30e040ec82db078545260309148a1db01a487651778d7a419a817c093205d40a604990289fbf01ac7ef44d7812a135a05ac08f01693f3e0348fce84c301a4130426980d209a2132c06904c9098e034826284cf01a4133429d81260a727ebc0931fad11ae035846a828f019c0a3408180ca0202059c08f01650506033814080fb019403e4fc581223f120c3c091030d06160488184831702440c5446d80d611b2237c06b08dd45d635e86d4a00710b48014fef809a3fba107c04f041d3ee60348fb8a2e7174401b51718f521e564238794a2db0ea416241c383ca05120e0c1c30dda0702181c2d501e60fdc181506f80ce07948375117811607641c0916d02d502be04780fb015d16862d185a1222e0f1a8b7c1e9040d11c60358470a2db1d74146512183d216ea841c3a507391e2e32d870a8ebb1e2c3ae47cb90461f2a3bac2df00c207648908775210545ae16f81d90702420c1e387758eea21343e347fb8f9e1fea3abc85d0ead1de604380e9054e010c0504715802e1c543bc5169812207bc8ab5167823200da8b2c2371fa904fe03481e506a204fa8b1c1e501c1458606480cd0b791e1e3c3828ca2bf0194026807c8e83140c33e40c38e82030a846c04900ca42328aec04d1fe5456e0269024a2b3042c28080e0a2af042c8aac50301c1454e0818079804e007c03c506f827e00748374083809e020a8a8c3f50419416e3f087248e77030c82d873aa29f01740468717226145363ac87e2a03b017480e4833909620ca8a5c42309a1428685080c2a2930b6484151478216450a8a2c7e30fe7217c3f9514381260b94070514180ba030c39d885d0e4a01dc0029128a27f0c44070513d820e081a7f6cfed0a3144ee03482e701c144e62468514a26f076404481130672429289ac5d5048d44ce01d80a48e87030c3a1882310861952896c0ef09e644b280ec271203944c6275805d0846120422d501da03a)) (q (ReplayFast.packedGroup 6 0xda46ec649046a0bfc1594897876e0fea43fc055016921e604a8093239d131e65d8f2308f63c92143d30101350a163889037065d05a621c8540813b480c03b409b921e21fc44b888b1282242c4ad88dd10f2025404780850036024c0168091238225ec12582391d02359477e8ee502ce05a404e809b050a0a1c26348d587621ed636087b4912f225c4a547238b821c8a44bc88b112e23542cf8957126e23da4abc0950122166c2c548e991d2352426c8d4491d3136c26e8e5691ab222c46a88e9126f1aec36b48e991164bf406980d1019e0fcc2dd88e891e31af436b48e9812602447468f61070204ec721489791aa222c06980d1019e024447485b511e21aec1f988f71d1a3d841de895d02ca225a47bc9570b4625da478c88b0dad23a644586d701a6033c04a80910d321aec2dd858e91ab21fc44588fd11131b5c04a80930d2e190a43fc88b11aa2244444887f121623c40b2808f012223a46a8488991aa224444488f7121624dc37188958dd61eb4446c12b0fa12226485888d261e1ab43718095012622242c9883b10a21b3444a862b0c3a4c2a989c6eb0f5a4c4611c90d8a61f02540498649112b470444a48f78c9623da986c64d0ded4c2e04a80930c86172c45d53098cb219ea474c09f11d136d66e08db5032634aa983c331260b1eb442d86ce926f165c2ca8936a60720b43d453018752023c049830f0591424e18c812b066136a618c83309b47208c86d44c99b76064c69144c7898e13248494d9b8f4a436249fc233047222da47bc0950126192449f488b911622461d5920c9117222c0958890911700ac00d813125fa024c04888f710fe220c19083310f461ebc44583212601242e04a80910b32483a47bc8f70056006c09880d1005a09840628ff125fa023c0488da31146242c09d8da1188a366c13884111b49368e47b802b003604c497e808f012602446d1813b1295368e6d18d9b080e36a2980c6b90276368c19f4d9b9b3634740c98d9c9b47368c1c08d9aa0831ae482051ff811e02448ff52ff803600b412152fd819e00ac0a352fb909220b42ef495d92ba0ef4478523789e648da97cc01b005a092297ac33f25d34bc4366493fa38224fa73cc6e31075357e04a809323c9354e6af8d529b871ab497a4d5fa5d2370c0ca8d5e9aa7354c73c52f7a5e20cfa97ac33f25e71b3c978c72110b54bbe356832106624bb689b833ea5d71bb420d4db78cb619f26a9cdb70332354a974c191032634b26b0c1951ac14b9e38b8458a5cb0bb41128262a5c70b9c96f42ab8f4a20ec1558334845708ac11686a2a5c3022c16890daa5bf0874131514589e6108c230914509a14b76083841106294b6e13e8f2ea5b30b7c0f087e4a5af014496ac0fd057202c2969c1ed072a0612968c107259f079c07052cd820e07a407052cb8a1e11ba964c2e5259144d614f9134a5930ad4963c21f053921be437884ea58b136c26c8d2ea58743a47e152c19a6e054c68e50e1a1c215c21a1c10901f634d219dc33b0d120d0a95fc56d0995396624b848d1cb14af6306826882d7075c089816aa5770ba418a52b981260bbc07052b78222044c68f52b580b600da87fc215054a43fa959c6c50d454ac6168821505420a2a957c4fb0bea116a956c0df019a098c00f807ca55707ac08e8146a523141c94852a983da0e5417783e8a54f0e5481752a5a06e1f52951c3c906460e62950c3bd1f863f2c824529f8b82178294ec6bf0dad4a6e08c8184a533171493652978a4a14f294ac59b0ddd4a4e1789028a52310b4235528f8d3214f2946c6d50d2e17b2945c3190f5a0cba944c5990a4a14fa2bac5a30ae94a1e2928542a50b0ed41c35283845e0cba940c319076e0cfa93fd27524fb1eec81b87d0a4f70a5c80d52798b8a18f293bc3a70ddd49d6044808b249149ce1d8839aa4df166c93752718ed2219a937c17d0b1149b622585eaa4d71a9c367526985de0fba933c7db100549960978542a4c717242e38036a27f0c2489f52618cd2038292fd0ef07f549761d286eea4b70a5c31f52598dd61a0c36752578b8a17b292ac6e310c20c6c8608388a4a70a5c1cc52518cb619e2927c3cf24954936187867ca497196c383524986360e22923d0e90d9d49161d192438b321bba86bc2ef072a435a920c0610fd242d484487e5001a095a91fc08d09ee209a91ec08f01f60382747c01d048520ce21284a7202117fe41985fe9ca3015484c4e1187020f1a707ce0f03ae3942707ce111c1e077c7474e1183ba07640f08e10a47704241054e5183b607647285239a16e1f8a91bc423090e416e22d905b00ed48d628681e30b0216d2919c1e902124552807c05f0aa221a4807813ca4630b541fb83c2a45f00fc077827d092601da916c5cb0c7948ae16a83f721b61f2c1e1522983d604740c24fc58b023f12913c5f50ca148963519005006e171c125522381d6011427080a4a44306140c481250b0d445e16c821707020ce488b521f83ca1024106521d83ce083290dc4b7010148662a4813ca40f12ac0a19207236d485e0f88140a2e7174c8b952158ad216d2909c5030b75484630186090d45483e292858ca41b1674377520b8a6e1bba904c6c30e09481e1a48355240b10c421786a2a12b022c16d90948f0f022c16d83810f0d480e8458256a403103c37751ff8b3a071a8fecff303ca) (ReplayFast.packedGroup 6 0x22ae98287d08c33053c75d421b99be086c30c84871e363b6c4b34619803225bc032861912ce188c7d98d168c33036406a89470c3222aa78dc457128d086e66f806b00ca086c7d98d008437086c23980d9018e01ac7d98f87091a3c6a10dc01912de3e9410d4fb58d120cc27d9c0191f6625ba7d2cfa51f6715744a34fa588e60364063851f0a7201ac0328d011f373e6c24b84991f493e6e7cd849b1f3d381624c8e068437086c0358e0501b20354703801912de188c30c8966843711cc06c80c70436382e24084870a3e382a10dc06508e6006471e856718b1086610d82190d293ea623c8cf69f47170c2f64ea99d52332a7b2c7f30ee53b6e2428edb1f653c6e28f8f9a9e331e9419a4edb81b2035430cce4d0b75185630c86970c293b062428f709cdb11ec7b34e4d8d824d1a71cc3b520c531ee4288c478f4a0cba618c23721b130be6178c491856064c6234c2f985e30c40ca8c7a985f06640c88c2e99bf11cc00c8566924f24b467248eb8f4e1f42472c06b00ca317423f8c548db30054002905a8033006449385651255006606a8019018e083436c80d900d601a403388e511d616ec71c89471c9a04ec4798cdf0c2e186434f870306dd3936035806700ca31e423f8c6e9c7301ac033849909023886731814f1d85337e4578075128e259c035806519bd387603a8cdf8c4e115c6824cc587520c3c20d492d890212347b24019924e41642b2801891530eac94a489d8b36405a00cc9270db2019c03288a9125a24bc240847f18f22274033892f0902019423f8c7908ea33f40348ccb0da600640138cc5268a092465a853904d6317466f81490822327a662c065125e11fc03484811c3a332a497c06b00d201944978cc11a0a33141378273195a3b6c66c4cc580ca01ac033889d18dd24be0358067093201d471c8e6291cb01ac03288e51f4e1264681492d8db2019436b88eb1e362396240847f1a3122a6472806700ca331403488a9125a38d471f8c6504fa09ec7198edb1c4124b603380650032009c4548253125e1af49a2892d049208dc718827518c5249e36c851300d6019c0328f191c9a3b0482984c10daa23944758927027639b2760cfa31e320dcc7604fa38d7e1b52726cf190db2393403580651a2a12047d14f778a96388278cc6d90a2601ac03284c11c793b6676c82771e313dbe135826d19b93d26981832e9e8f447c1824f439c5a32c40a78e9e9d9709c40ac8dce9ce731a40a68c4e9c9b23ac36a4c9d9c76053c75546d98db223ac64e86d49c7b251c2af892a9c3b23cc129896691d7036406a8e728db31b6464e806900ce251c45588eb1cda3d1471e83711c3a227271ecc9d11d6019c736894711560354063820d029e3b2a70ec2751f6523ae64e894711d638f4455806701aa031c106815b1c3938f6034806711d638f464e86d906e245d44a6c8f312ce094c45748eb928e32740a988ab80d6019c0328d1518ee152c68146d9993a1b64033806b00d23dec7b78e4d1e5a152c36a86bd0d7e2534475825311551b6606c80d50db13b0606c80d51ef61b6636c8e738d7616ea66dcce902a231aa64ec0d901aa336c2dd8c9c9cd305246354dc19b82053c0aa8da69b8337040a58e16827b09743a6813c9cc331cc657c14918ad32762b280d5018e019c73986d3193a08341b893431cd232bc44e4c9d8aca019464e93431a2132760348067193a398471e4c9d80d63272739c56501b2031c28f8f76993b053c64e8ecf1d82121c4544e6180d6019c7398e61090e09d44544f3d9e863d1c79e85f51e913d0e7a18fa70bee3ea27a1c5f90bf63ed278dc06b1edd3ab61d285910ddd3aa61358cde9b57053c0aa8daa9c730dc444e4cdb8aca3ab2662c13b124d32be03480650032009c657824904864d1471c8d13198a09cc1878cda9c7301a4033807511ca24bc1298f431c7209f40a78f1b08223aa2756c6bb115e01ac0348065125601d49a18cff1a263ab466250f184e63292756c5f90c5a259c9a28960993b01a40328ead193a09d47674ded9bda313c13a8dda9d5301a40328c991d5209d47644edb8032009c8788372995f01a4032934b269a3b6c13a8caea69b01a4032826f04f633129a5c06900ca344c7a1826d1e152276455813b11394d26138826d1dd54d1e03580690cc218629a2c06b00d2170c30b534381b2031c28f53418afa135a99fcff1267b007c130533b8c7218ec308523183a648c299cc2d321a51c3e3878256a097075c0ec904aa66f0e941cd533583d60502999c21326630b8412b52a38a2a466e8cd8804809301249515085809e4212997c021005200bc01a8fc10a814cb6287846aa6570374066820ca65319b4993c5cb0c214c9621384d6a6471b0c38345818b0241b2990d06904c14c7e266865110461fe298ec56d02e144be0f082e3225d4c6e0eb811302794c6602f81df21b54c5e2c18fe8a62b0b6412e530f8242051a985c1dd02794a8e07c807ca537095c949d2930ef51e3e145878f25271f3c3284da39b461942901c45100ae17ba8e7d25f0da1463e0d7929a9ec318d43514efd87464a8a3b1c8511052177a0cfc763033d3b9635d86d49d1b0e8c3774e818cc2390e36087049a9312fc8c784c29a8b012c03f49778d860f54384495d83ce4ae24a0c5c523824a4c31e48f78b8617aa227c5c5052218fa223c447089e))) (q (q (ReplayFast.packedGroup 6 0x50ce1198a64a86327d42cb8bdaa85b156ca168da8a85f03cc72e542d82524a224e1cb750b2e270aa15c597132950a65eb859713e14d463629350a84f2f742cb89f6a84b1664292805b00ae150a939d06302c649caa11c2ff1f7d508619186bf0d45507e81b93f0a83b0cf412786148e3b1c74366541b86460e82a0cc6491075505e3d68fbca82b20ac3ea54138b462fb28eac18723aa0e72a08c5511a714e060819380a81f0c644cb832ea81b20dc3f4540b846e283a2fec4570c4615743678857106a17f2a04c649280f08e486ac5c10d524352a02c3b120b9500e9818334a20b441434054018d8a0daa8f0c10723c20c529ffc23918f731ec7e153fd8d761c129fdc6b70c3a43aa9ebc6a927ad4fe602980b4a7ef19349fac2fb0cfd4fce11c93f186320cba9bcc59b074e4de2982d3050dd54fbe11c83349a0300d40108d00a7db027c27353eb82160c52945d28b0dd54f5617d93d4a7d30e8c19183c907354f9e7e882b08fff027c43387ff09cd340621a84271a014a0e18c9282a7cb19349f1c2fb0cf54f861db914ea7bf014c84c80ff0d014ea61db93a8a7bb417c36553a389fe4e8a9edc52d030616229ecc237253d4f5e30e86cca7ab144c34053d387be1b0c38451d5830e47529e8d01b073207b40c35009a012178263dc31918f54f3e0b289cea79b02547e0853d0a7e109c0968036a797168c2b746f98d62168c37c53c981ba0fc28b3c0950a7a14fc2139166a7330ecc9cc493181aa24c2924c16524914f1e0f683eea78b00c483653c382520cc2881d1030d9d4f06349832ea77f1acc1db86f6a08b41148dd53bd876a438c81e91baa7771b0430d53b9886a4ede21385eaa76b08b410f85eca767411c37b53b183220fea9d7c369275b07ac08e8186a75731ec36853a98f4e36a29c9c6df27253ed641d871110a240dc7da86cca74f1af430848439e322142242c485108545963159164a74b008412453a38a1619f29d0c0db04194e7e924904521b121be43786cea73b115c2fe539b88ae380a9ccd25f1f854e5e12085eea72b078c0705393907621448715391876a21529c7c4ab0c294e3635d87088417078c10550f7a1ee1bda9c5c6df0d4e491a9c4d0e90da14a8e07892a2a63f13dc98f52a18d664a8284ac1d921291e1e0ec87868ec718743b15387820202029c2c0f7060d4b6603092d8a70713bc2d5500f83be403a708c2db1c21489e27d9226a18703c4861501d81de4072858c6df216140862899020a43f041c90f4e0b8086382a9c0c2e7267d38162438e04a63b076c98e521983be48628dcc0eb23714b4617492d08aeb148c2ba428985b60a2280fc0f5203d404e0799012a6ff13dc268487189e621c2435c2dd10d521a60318868a6df16649b7534d89d64d329a2c1ef2689039e02080e6a66b047499a52bd85ea4af29bec3b71089460e0fa9182a47707a491d485d81ca2172813c3a3204d16060f7858087170bbc1c54fc583de3f127ebc2ed1fad4dee2fd870ea6f305f49bbc5890d420e7a9bac50d10654dce81c8330a6e308e4158536f82fa4d4a9b6c21d04c14dae35886f4a6d31a6436a536787aa4c8a9b2c621046a192494f536385ce099a9b0c621046a19249afc27f253e20a43bf535d8062007412446d9843a099212cc6d904b14d6e34f8616a6b310449a15315883e117273dc0ff01651c3e36c870e9ac3085c98a40d981b2358473d50218902315a7cdc6c50b861842242c4852041210e2428d131086345a242c4851f3516060928580a6af084c16f8254a31703e48c55355843e091a9a9c5250b1141962ca9064a6a31a8c214934f8b9e00da9a6c42109b2132a9a5c3f307e20e8c1cf4ed9824a161483648e59db209c44725347808e122c2ee843ea4130fbc90483e8a68b14242c185b8932f265c11982371349265e4c38239132d4d0e083820c86c718543088363028d4cc614b82c4a2fb0b9c1315029810201fc0668fa9804240427c2c6470bbd1d8e35485c10ec61b323b7c5fb266108f6399876f04793b6e37a8fcb0d9d39761098eda9c7b14d437747318e62382a06ac0d500d601a44a3845712ce355e32c861487170e2c8144d01848617ba497c3372551086e32a8405043503660cc81911aad035623980d901aa4d0c0a5806b00ce24ba62bcc57091a124c7cf492f9cba126473148e584da3bba073c19901ce028a10dc6f107e10356032806b01b23394032806b00ce31bc23980d5018e38f46808567268633fc0a48c97041a0dc449740d988e60364063851f0436239403580651f523e146794fa99c0a33f423a8d129f0b33fc2458d049c0b11fc7d448e581b22394063917c91cb3814249848d11ca01ac7cf4e0b854e0292702c8e5043601ac9a28c579f0a12647c548e5890e120423d821b08e60364063851f1f29086e10d847301b2031c70285391c160194239853901b2031c472851f18ad38160358065268a4d1c7008e0518a94d1e29c821aa60b1eb419a511f8d561b3a10dc21b268a4d1c88f9304a68f12140358f9aa0c34184366534588e64d0a88fc06b00ca1214810911f08fa344a982c06b00ce01946808c6f0a92251a88fc06b00ca408468b505b842e434a7d9c14f1cdd3e9698185e6890b121424384811f5d1dc616c87709f0f21bc8714f1ba192095a76dc26b2671310668484dd1881337e0be83230735) (ReplayFast.packedGroup 6 0x1e94a918b28a6f317149bc953b8bde54be93b952f298754ec96494c2a6f317142288a910bda4424aa7863f0c9a3b6ca60859f26f25592ab3c283237555961da8a84aac70244049839ea78b4f1414e4e1b812a386aab0c1f50735557e1da8384a87350e486c555d809a01fa9dbc17b276d54e606f9538aab70b94175863eaab317147d186592aaf4b2431f555585ca0a72aa9c04f00fd52fe06494beaa2f17142f6953f2a2d554606d908eaa9f4424a9d554da4ae552ea9d9549a212551e2e2953eaa73033418a51b9808a46e2a61d5272a8e54e2110c69f0442530aaa3c65d274649e2aa2c1ed20d93a3e0188e8eaa8717142cd92572a765506884953f80b617aa70dc427006d316670d8dc718b2053c6d6553d8ca61f3c3e6553b8b8a18fc321865d2a73340426b5537861e0b3270dcc9b18ea055470d4c9b8292052c64d553586f23312a99cac3046629a2408c31b102154c621984d6a42f0dac90b8366a9431674a5054d18b8a5342a97c525294154b6a288c048f4f1e9c19741b383661bbaa95c2f304c53ece7668fb31a2d05ce0b981c503ca049a940c6b325012c865b383b3164154a61da83faaa4b5494a5455278b8a49e4321821f2a3144de9f89137250105de0bb8588aa4b366c3e9549d825a05e4a4e52f78d4e4bdc93554fb8d8a542c3514aeba9f62baaa88c3b515a528ee5108a33076628ea9a4c233273d449ea8891271425335666a8ca726923b52a91ca372a4308cc86c551f86d6547609086a2aa3711fc24c8ce4aa33190c32f829caa2f171432191090bd9542e1929516a2b301548ac503da37640f43684cd5aa163352a68d4d10c7d545e1938036aa2b140c28f550daa1a1a02a89cc790aa23412a88c3b7077a288aa87c2f504c5543628f85050cf5530635394c09db71a9c76d4aeb965a0ef4575550b84ee09ac65d5509875a4832a83c4b12a0b1b54a81c6dd0d7e0dcaa80cceb1ea609c479754ff8b3a3f0401b812d0a7d43de3508366870f0ed487b8386a9fb0ed41c14cd59e2e4d2466a54fb876e0ed456e54f98d7e0c9c1b3489d913a3c5c13a8cd4a08b43641da9044a9ef0c6c18c8ad8a9a30eb42e286430a1617ac213929509ad510ea6893be8f0f085c3c34a598d5629629dbc52d0b114dde36690e328852276139827d197500a61d685c5052e18fc014889d02fa166c9bb839d05ee1c0c0fa91d2913b17141e6c2970c7e190c28593b709ad00a644e82970b8a190c31f850b012a135c0148297075a53d41e5839d02ea197c07043cb87960f32a7ac3ad01520c3416454f38a1a1302157c23910561e4c15754f196d604ec56f546584725192a77c17d0b1953b606580c907e140ce2d19032a9d70ba41f854e9876e0fe2819c5232065539e3d693c0a97752ec43054e58fe6200a407c523101d0f861f086690e0d538e2ce853ea89715845f652c386324b0c2ad944b0a7d5186a3085e0a69f17349a752738b4649ca2b8c6930ae1534e32494d2a4e7214442788131f9249cc2b8486f8d4e21baa69c2390e2220ae4159037066a0cbc094869129a6150aa70c7370a29537e07b8516a9bb08e492c54db8cc23a0433d91d10cf11cbe3ec872e902b18743158a66901f1ae409d880f0ae1155e19888150aad5366061881f0b4d438635885230b46438482454d7948e164c52d540b8472502aa6ac14b1c89534e21c85e4a9a3411c9f854cf8202072aa66d2a50661203e4078556a99714242da518780d6461a907c59d02fa483aa64ca8f046a28d2a63d20508e1531617a9320a98717ac02d8242a9831b3c7e586f6a97f037428f54bd8242050aa5dd03f0ae152e68bf94b780aa0722a5ac34b07312e9ea4f858c8d5f1abc5d354b38b462f1aa58c0cd0b7552be41d88730de952b6333851b0cf1523618c833ea2ff07148bf81c8a567170c9595259a4b21eb4a46832e850b08cc14254ab86321ab419e54a985fe0fe2011c0910046526aa53d49307312c7e35386ad0d522c7aa52c14106c9528e284850b27f952862b3853ca93f14242dd549d874e523c1cd81e70389526e1cd839d0126524aa4cc09101260e72a4bc0c5019e08348ff54958ac2158c5d1549386520cac01b54918d9e2b8e35686ab15c5523e0e281c901f6083292cc85b24b152363478689248d522e2c98aa4a9130e64a43c6370d4552161e78708a907167493b54818406105aa3fc55b0a894f0e2908693278551f618b832ea8f71a6429886d4a8f308cc197536b8b464daaa3bc6170c2651d62879010a7874f0c2a15473845e42eaa38c1630ae54f2e29193caa8df0c8c1ef839aa8db08cc9f8546b8fa60ff2a2ed45d034551a62e185eea8cf0a9c19a48158f4a2032407c80f1029519687194639faa21443488c46a8c31a247a4545f8252156c42186d08ecf1d9c3b590370dd61a3c199545d8ece1dac81b86eb0d1e0cc2a29c64928a5516e291856ea8b308e455c5457847208dc50353a9825607ec9d45455980a164c5ed545384724a2a506c239046e2832a28c5a317e1513e602859513e9513642993d6a89704a482154499e5209c4673544796ea164c5c0544597ae164c6004beb8d4e1aac5f554438d521aac5fe51d5a6ba4752a20c69f07314dce18c812b26e60682a1fc5990a4a14f4944943d884e0164229543b825236a2a1ccac5046629aaa1bc6cf045e210aa1ad0030c29)) (q (ReplayFast.packedGroup 6 0x583628e8680a0ff03dc83f560b8d661b7c1de9070ac13172c31f4247852e0a6c1235607846e4432afac65b0cf257d433d5605a8c64d8c33d56039e5e393c19c8f62a913078c89e4fc5872e3f14a4456018b9619ac31f55ff8dc63efaafec3e7028157ee11c9460a363007c8d8435786ae0982afcc051006e04b405a55f7846e5182abac66b26cd4bc6288957490230ef4356862510224bc4871556183de558278fc6c11dc319ac3094ea99dc23aa465a4ee19dc209c41368ef49dc33b8413b8f1ea8cb1a9c3249464abeb4ff48e88754abe71bb416455a18b3a5682af5c0590a7954ee1de832107051e7e2e5953a8edb57ac3b6879eabe3046408d8588abdf16742a155ed8cb248b2af5c1990f3d57a60cc81911a99579e7ac85f91e41579616f825aa1ef1a6487b537b89f64dea7a9c0e500ed39de280846e9c973eec1d987b69b8f371c7808f5304d63cba6e3cdc704f209bc78b4dc79dd609cc76a4db988763e126a8cd511a4936ce010807c9abb34dc6dc81931b8d35466d981931b790aae6978d251a6213ec109841f08ee0aaa3cfcd5d032235423b6c1951ced08f602182a7047a382a0ffc1ff0eda1e7a66dce4b19b53916af2815b029e3912af2d5e718d15616af2815b2b09579e0a88cdcabcb32c40a88c629c97056c0a78e4aa0d3099c131835320d1578e01d80a0a587164c96155df8b8a577aaf0c11302d9577eaad9156abbb08ac14e55db8a124c92aecc4230ada1342622c1511889575e2b48186abab08ac81755d388021bba6d7c14f1b5d57462528468ab930074ae455cf86420e12ae6c1f30289572e525809f141556a602d8037089256a29c2c5e92b5141fe16b907f270957260198452a22f34b468e8d1f1a4a445c69355c7829234aa3efc2d1060d1ce63ef8738a437041490d55c5809a17ac12455c3935a265412989f2ab8308941768260ab7f1af4adec26701b60512a47d48f03ca0712addc101041956e60a281430192007403e55b78a0e10b423848398bee4ccc3bd88390c6556d6920845b2b67003c00a90d2ab632e3c0fd89f6ab5f13f432b546385ea099aa30d4630d0a5182a31d4630d993d1e0778f4700ed56b686c8a80ab5713ac28b55a980b6092aad3c05b28ee097c12155a58a12135a40dc5a702da1d6440d55a38b96184aad0cfc10a7916962d280c2a7474e8c32e863cab3f1bb429f559d89aa161aacdc5972725448e1d49122ab33165c9c4559780b6386a89bc6b3226d429e0f180910212429a848c1e721211cfe02e873eab2b41a413255938126023c163889aa68f13649a35155820a01940fa9154ab23024c17680e0ab1f13cc2118458ab1b12948de422d853a08b431e440388061bba8d4c1df235136960aa814f1b49562e2e2863eab13196c33d55878cb618fa9a9c59926a556160a78e2cab0703bc03b55818fba10faa77c5cb24b540e681c819ca08f411c3e852f38766253271bc3a7073525be2ce8e8c929b0c6c1c2493988f63e52495c14b0292327a479c7a50dc60c6c34a883b0b224f0a457c31925e60d0206ac8af127225bc06a892b11e6251e35f906691e723cc49c896f01aa24ac4a3801900d601a4033813b22ee419c4a694ef0a8e38daa77c93912de01a403386bd129a38d43698e3aa2cb0c841d9833c92cf196c4b0c30f0cf524e606a892b12724a644b04939a9de259c2e086a91272191c8b254ef80d601a46ab546b80d601a403386c52a9e1a7c1b75253874a494aa33d25b052e51029dbc44b11ed4d5e306950e8e2b084c38a9356a70b0b5c9c24e1183b23842998c59b29dd4a5e1d293309c1703a4705522b8b364eda5acc6df16b143e62cc9296a1670b8c87c504b839e412a765c1d324550ff61368eca855717ec859876e85530ff437282a9055651aa1fec83b0e221f4c81b946707f955fe2c98710aafb1aec38282f72719012e025807c8ceb1b0433a8706aaf7536c3da55798212434292fd25f0d99498609593068ccf199c93055778cce0382abac2eb259955ce1ec83d701c15336a6695289bef37dc674814b1c9555c631f8fd70c3555be1a786a2a3a71a6434d812680470e9c0488093019e03448e980228b8f171c22485eaaadb1a7c34b8368aad7182c351556983ea0fbaaa7c6c50c2d5276a49949caa871494294906c8df716747ee86faa93b1674a4e8036aa5f172411f85eca743032c9d04b9583c641b2590cb21172954960f381c0a98700dc0bc949aa7670ed49d990d89cd30d5435146fb9cd2224437d855b2a8614949449523035e16342c484d30b760324aa8950c9cd3530caa192769b8337046488e6918a14f969f283f889c70c6caaf449d89c61272a61c5c5298617b2a1cc2332a4924c615083f88df71714a9786fb2a86114493b954f12623062912c6e3223924c6292890b0b8a24c42f68e8f0442489435286cf10a21e94a1c8b6096b31b843718b588df71becab2c8f71f46170c22891092a77196431f5533a1b24de615091ba8df71714aa1953b26f22244aa19277171a1714aa7852516be54cc1da90452722436414181630f4618fc2c48fc90c9a167c37d554f88a2553a9bcd3790b8a54be2f795432a5d4de6935954324ee4de422888510f4a1a9c2e285ed045e442431f864d29820ed45ae8b35065e1a442fe8b4aaa9f553c92b5523aa861bba9bcc8912a864de4935885124ee) (q (ReplayFast.packedGroup 6 0x23f468281f303d23882480c53120d123f6471868091771a0447188ba91f7040c04148e38206020245dc099090a22ec67f848b19e622cc3408679220a197406a92cd192e14e42dd8c5503e6236e0a48c6e91b351ec2c648c18aee576a45dc0d50cf21974882868101324b3424c8ebf18ae14e40aa8e009167357c00cc65b2bea4ff42cf8018914f1f5c87d40d981b2357204cc0990126587c3cf89650c3a25aa44dc6a720e1222613a827d1bb5221e15282a31b9d034e1d195628133024c3cf809901a600bc23848858d361a7c3084879829637ba38bc31b2999090e2438c5681330264047801b012600b444d887904860b2cb0f8248848722cc44488a7018a034418a827b04fa017404a808f010a006c049802d0122090c45d8eeb1de239fc7778d631dc6098c1a8834b09e6108c24380e50be63894776845b03ae0b6c38b4879916609ec13e88890d7e229c06880c50036024c01680910dae21e44428315048622ec73f8ee306960e0477648858d7e1b5c13e8275019e03141d6820511820afc44286d504fa221c00d802b026207ec0958dbe910b033c0628205003600ac098808f012222140958d511b7e0d446d248c1819e0314102801b005604c413d808f0122230444284c9825613246d848c18daa09ec460888780ea159444348c1803600ac098888383f604ac6dd487984f609f406780c50056006c43c87f9075a24040988205110607ec0958dbf057e36ea43cc0d1005a22ec43c8262917b034c067890b0b69222644488a706e522ee06880c5003600b418a82431145229e82c8287019e034482c80930122333c1e7934b0d3e05aa451c27504fa09ec769489b917a024cb0f897b0c421e7c4c0487b8bf2341a40ec3ad23fd1fe604980910646406a2edc1951ab50db661b836d18660a8461c436d85460a946524099ac3e02621abc69b26b5065e69185dd1a5d026604c80c500363fc204cc09301220d5c2ed809907be506a04cc5db06ae0264b1387f92c5617d42fc86f1066e0344047801b012600b4048893704c609246508cb718fe30d46668215054a065c65e8e1106da0a220cbc6f1069a1c0c632819719911fe6068801b012600b404889791302245482c892304c622ec124823721b231f46518ca10f4a0e0413991b48bb70d5c04c80d1019e1fe42ed89811306245482c83ef12460ed4068801b005a098c45d8249197a09bc65445db8ff20d5c04c96270bf2207431088bd01a2033c016905907de098c46088a30bb632f240ec0d1019e00b44bd897f122641641f78921076a098c65e47f986ae0264b1380d10036024c01680910646406c12587f90bf2207446c893f04c6328240ed6270bf2006c016824b01321884068802d04c6226c11c8ca08ff3006c016809301220c8c80d824b1dfa0344062897911b608e413188bb062a1fde8788ca086af0264b1380cf0056006c0168d5f0fee17e447d8147117609241ab813b04de318a3fbc0d1005a09a40678093012232dc63f816b0d3e4d2c65e962f07420e0448088e3076e246a1abc5f9129d065e0488c7f03ae0254661842309e600bc00d85510ada16b440e90b508b211cc23c8453197d05ae04a80930c85026606880cf01260244b16809902d61a6c362934a82d7172c04c80d1005a185c1ab8617013258b4b1486d712e50266b16962700c6025404780850126024447e819725fa21ec4538e0f02d6317c6168c6718ee31c42b684f90846134416d856d07021fe43fb87fb0f1a42743a2931d02de02640088288916f42d422d416b832e4bf443d85f3011e00ac0498091116e310c6438cd307020b6c48b87e321461d6487f816b1966063c0ca912518b5245e04a8d0b084613cc017801b08b611cc23c845319f522de2a8894a90f717cc04a809119da32044538c6d10f633ba453c0d3019e16ea43dc5510ada45120cbc6bd0dae0244049941b20b2065c43d890f0bb7006c0168249012602441da89210bb6229a43dc01b005a0924049809112fe246c46085db846e24920cbc01b005a092404880932836023c61d8c8119a232a415285db032e228a2edc093011e32a406880cf018a00ac00d826f04f232f466b8351062a4d0c63682cb192605241d6813118a5065e0478093116e229c44d95930bb60becaff82cb032e0eb443d48fd91fa0244049941b122e25ec00d802d229923f647e83752c5f333c14348fdac5a26144bd801b012600b404888fd2836245c8a6c8bd049208dc654892598fa0e0465148fd92f6006c01688fd229a24946678917117a09241de8237195145361db8ce0999f024c0488ccea107024c0489082999f0e8c1ce486990d2453498e4c37986e328c1538cceac4f21e4b13562d8d821984993562981a2033c049809106964d2ab13d6292c4e1884459562781a2006c0169627116d58ae4bd8621117958a645d80d1003600b4b13c263198209bc1248cac908718ac11b884321c50cb601a80330659589637495f78c5657da149c3a52c4a0a4ca535625806e060ca4d56238b2e26e2b10c5c500660a5c195925b2382406c285818309ad587e049809523814e5e2289396ac3b0a5c1d292972c370b2cb0cc0fd2131311e62386910bc5585e2c18ff6ac2b191ca3054578d5a42b49f85433a8ae50cc55f509ba1362942b09c691065d43a687493d6abf71924afd5611852e3bf2b07c21f2b2d) (ReplayFast.packedGroup 6 0x34a407b8ced0bf2349417a804708b2350c2858d331306499c9a34d43820201948b180e11a3a07a4a0840478bba011c20f87e30fb64d1c6a18d329b7f09ec13c8c2b1b6234a26a1c7eb0e5a1fa441b8d5b1b6a30ac3188db10a1634a46a186329b6b03c403b4d438bea34f42fc8d2505ea01a43f5872d216a0264276806301ee48bc6a18c2b020203840e681e70fca0b546964ced99da116a6d8cd2b1ac634dc1078d2f22b6348c023863100ca02649788d39083e356c276806308224d0c0f181e51a3e347404481130aa211643f187db002e4d1c10a8da59a66367631c8d268c63358c69b820f1a5e107c6ad8d3d18ee17d49578d290fd2456c41b81970c621b248838d2a9ac7040422a85130ab6358c25c80809ac7013c7f94d5d81ee14626adc48108fa11d46158d539a6e083c6974d43811a34cc0458d2718ee18e469e4d3f86a234aa685c5f51a5e065c23c92af19db5034319478f85ba1e3a66bc6a10d3217cc2fa94c71a61334eae08cd1869634aa661d0031a6132fe21184211a6234bc2548082997b01843a290d30ff60054268464f8de219bc3278d3c9973022c82d4cafa552347a63ec10518fa11cc8af4c7d85c213ec2fd8cb7195e31f265bc2731a7532be2fd84fb216a432422d80150edd32a607b82e104e212049bd4ca583d234e2651c0f303aa321a650c4f309da34cc69a809522a932466488d2719274a4c3b84c918a1a07d403282ef25720e5408085811a42074468e818d24524aac2bc836118da5772643c5f704e60b4c640800d2535320616980611b4526062fb88c11301118e69a85f305a6230404c806d05f6450427684f109de34c469e8d3900d6100c690810d1ff634b40a78d1d03e6118c80148c18002003404e44038be607a4286806b0c1a349469d82d304e60264332923301c234d40808c2b0932180c69984032005180e04684eb2281100e69d8d35020230ac24c860d1a4a09cc2f981e9118234b42318d1d08060ce469795e5211648ba231c463013209cc30185f300d6320419b95e5212e1c9403b803902820484a7d48c18a1a18263819120880718346928d3b00d602649788d2904e6180c30488c1262e18e488b81e905ee1c0c20183f107de0c8c351857f1f9932060a3930f023e484263fcc771a7531f641e865098ef0b5c07b847f09da489c3f888010a3131ce0e6814498e334ec637c26f22b6348a181d27d129907fe18183f703a607fa636c3ad0152072a3a0d4a9254a51e2333c0e10cce1d048f64aa98c92191c554476d8eda36d2590ceb31922054c70b4aeb95d62c82633cae7077a2ca262fc15302b2056c6ce4c578512437498d4925874a2492629cc53054a0a846a14c539a7e0a8c71241778b3605da621d2c51bfd30ee61d8e0909ba34d261dc4e109b234ca61cc0f12336260a61bc0f3226530d620f92ae9867196433c4c2d89da11f428c4c1d804211aa5e1c4d913062cde40187f30999260e26c95aa93030b8413a914092ff143c33c497b8a1e11c24bcc2dd0ca525ae35e89658cb2568a4a7c94b1e023cbc1368cea9297252c13a826f194d252e76a827b197524fe9b18937ab821e7a492d01b03da0e6244ec89d2a01248e1108244924329ec11c8b1092371a7c31b934a922f0ed41db8ad8922b28dc0fd8994917b042420688a383d20832444cded111231741388de6911322241398c4c8fef3aa445e88a30fed012e082804a91b30edca8842c3858622cc18a48bd9d5209e413d826f197122ee32582b08deb148c2aa46afaab6153e32f867a862b140ca5f85ba858722cc3408679220a197416186d50dba1a64357854f0dda40042dd80c903de1634a1f9257057e0c52357c40b0a9f490c80044778c8e2e5a161c2c323ce11dc33c86590c9a167c45985b30b321494921854311662eec09486af0dea21cc3d2854f1732165c4e683a7114f1f4459a46af8d621aba2a7c6df1732153c5da48838c8e2a522a7c64710750b0e33c865d1166246c45985b30a9e035433c865d220a1a0445e92cd08ee1964326859f116614d446c84270c6a15fc29c85bb019207cc0fa8dc10a721bbc06a88b30da647cc35182fb06e60c54a10950b2a120b0c15f93971176220c52195b117862efc31082371d45220e3588b6d0dea21dc45389b1144a2cdc11b88829177272c5d58b6b16620ed46a9454f91f61a0223bc681122a23ec06a86790cba44143408659238622ec23b8915117a4b3448b854f090e11fc64c8539195d245e49086790cb2470c45d8917090e11fc6394917924219e432c91c31176245c2408c78924319e432e88b303e616ea2a7c6790cba19648e188bb122e1204459854f19e224060fa85ba8a9f19e432c91c31176245c24089150d0211dc882854f0672332c4808cea8a9f19e432c91c31176245c2408ceb0d0219e432c91c3117611dc06a865d220a245445e92cd122e120464f81d101ea307427682fb11662404665854f1912246e0f785ba8a9f0b7c031808910da1f9422b854f0aa64324850825d042608643be8280922f035433c865d220a1a0445e92cd1a263b2448b8ffd03e6053c73549178cf2197445980c90b75245633c8659238622ec47e8e0512263e5423d8d129227120423a8cfc88ef1214081807d009e11dc241847908fe3e4223bc9131f2a11dc7d7491388ea11f47cb48bb8cf2197445985bb1176))))) (q (q (q (ReplayFast.packedGroup 6 0x117a099c0c901b6098400f821d1fe247f4615407980f2032412f81331a7610fc6948279232a348a03cc0c901b601e413151fd9a4609ec69d44699a6e4b040ad81e51a4101ce69d84691a42079496080731a5511a60ad8d2b1a6e01ce85980db08d234940398d1d0e1b0d4438650b389f613c427b8d311a6a34cc66bc4ab200511a62fb827505c2073466b8d1d03ca3484076898108e6121c24984991a6234bc2348d3499af0b840a78d2103d2079c69c8d2d0672096c3bd87cf216501ce0a78d2103ce34b40f48d390de613f469581332582193402f921901e201cc69a8d3b0e16335c8fe883d216a49f40388a43095634c293ec55108bd48660f38d2d05c607a469c86f309fa078c68f8089039a036c06187450f921f3c32a85f304ce4b9419b8e111a4d47f60f38d2d05c607a469c86f309fa195466bc0dd01b617cc66b9068a38b003c69384610be64b928c4d5c10116349a7f9c33704c13b8e035809901c24ae416782f305d2349c6928d29042e462412b877b0f9e47126dfc4e90a0234d424c80f10a3136c628d913a9ac73fc46154cd3844a349c01a802d004e0b7469e8cd31ff634e42a88d311aa718344bd4cd385a249f46944a538132294c6968d0b19a6349a529c2d505c6294a685c2d105ba294e6948d3d0216141489d4259890e09d42fc82589043142469c443f82060b9c1318ff10d8a34740238d2125fa34ec01c804d009e065c695834b1a5a20846978d3b1a6a122c0238d2101ea017c081808126b612bc69884ed083e3b8c3f190b50fb6422c21f8d27267630ea410c0471a42486c9a3470d84c200c40a145ab9b6a09ec6918d2b06a241da107c10722c504fe27584210999011e10785ab1a6201ec69d80471a6e358c69a8fe31a5e107c695915d1fe6065c00f801d027e34742a5870d2a1e342c69e470da8d2294a107cd2b104234742d58d3100f648646968d3b013201948ae8ff3041e348c0cb801f04f236fc6948d3505ce4e0433b921b2466098c1a98d3d1a6e34e43868f9b0a961bcc5fc45ab80f634ec08085ab1a5645740408d23095e09e4694938108220d4c36a837c8b5716ac410c07b1a7e41ba2d5cd3b00f6019408085ab1a7207a404c850d01c20bd489d8081095a19fa2d5cd1d1aa616ac2f9807b243234b469e86f303ba04040238d370a9236c441093831a6a46ae2568db31fc936c6411807b1aa634f427e92191a5a1bcc17186529aa701ec6ff93568b5734f403d92191a5a34740ee80471a6e152427e807b243234b437982e30caa20fc40f85aa90730ce48a4877b0fd6152c98a420f841e34dc027810100fa3f8c2548d351ac634c203dcd251a76040403d8d3d1aa634a48ad80811fe2348c239804f04de20e26a9cd531a6234ec13981010102457423984a918af348c41cc197107101ee6928d3b0202315c6948d531a6201ec040915d0952065c2f88dee9aa734ec13980471a6e358c69a8fe31a5e107c24185f905a604047f8915d0072348c0cb82132355011e69d8101243602048ae8d35095e348c0238d3098af34ec0808c572436020469a84af1b6234c262bcd2523fa315c20884091aa5315e8fe83371a6e019469d809925e234e41758101207619dc14f8d351b6234c4287807b25a243748b18d271a5a078c68e82171a3e152462b51fd9a6e019469d809925e234e4175906f1a3a1524318903b0cee0a7c69a8db11a62143c03d92d121ba349c69681e3042e0ce462b8d1e9aa747f41b24047808e358c6a952199a560bcc1a5933d1fe51d3e239849308d61094697407b8a1e0404032809312ba0bc469680e122c60b7c0f481e31a3a34e419c92b700f61d3c844941b042609541378d3a80f7486469b84af00f60084a3a5189813217e42fb8d31231234f2a0dd15d1a4550462f982ed1a4e0b9c69482f51a7a017c16792e11046195406f80db0de21bcca06c5bb1a714d6e690934782a234da98dc2ed1a4e022c1738d2905ea34f402f82cf01ee13c46d1531783ba017c19c813d0fca4294864801104b904f6005800d02794c3e12e874d26354bf60e881d306bb34741ae8d2ca56b0a8418252af829e347294dc35d028e4a4e08f951ca4fb041c690810324cf053c61552279a6656dc6985183880a460a8ffc14f1c0146d62a88e00a3371f846688fcf1f7234c42f9845f090e34ea862d0c51a553fae2778feaa2ab34d41a1810509563484615914d82b634da8a3c4f11a6945160fa9184a13f34ac84f8d22a20f04140818680a1ff3f7c69a50f1813234ea86ec06502060382845c08b05b61f92838c0b9017e13b427584ef09e234c46998d391a7a0254adb92f1080634a282dc2d305b234a48a38d269ffb14148c24fcd817202fc1a1810709da13ac27784f11a5234c46998d391a7a100cadb4ef1885a3f7a214c42925693bb66958eeb86a23472771c45b255e17cc2fc8d3d1a4a01e4a874ea981ee11d47544ed3823a0502754c805130539fe68e8e21a66a347a70bc4751a5e013c239807e9c1f17e469d4e0982020d0c6158d5b04ee00f46da4e01828e34726ffc21d1a4637b403c4def9a4e348c69482c7054237ba6f6c229044a349c11780cd020634a416382a11bda12a469d85ef032e37be13c8a089bdb00d48084de7a022033403e4ca189f2328469c4d4383ce4d0a318c4111a55011e20f8d5b09da02643188db10bba) (ReplayFast.packedGroup 6 0x457e1f886f10ca94346016802703be07440ee8d391a4234b428692d0a03f0b842a885fb261d3fb624c8d3a9c4334b40ee8d1d03b238827f2c07302813ea613895829cd334c473485f51a7539a6698841f09da11cc6ffc45b216a201480f46319a5e34c420f84ed00c6025423980f100e614246ff8d3d0c62348473480650206437489d914305d234946938d2d0bf6074c45b908a9cd3144c25e463180e6041c318820c9bff1424289807305d6437425e4ced864e04847344c6f81e21f0e2898d33187656aa39dc50f00e60bac87890dc88d30bdc032807302061014878957707e1117617590d083d30414040407b80e60b3c16b90dd1a5101e64718d2880e701cc615807908e607a469880dd01923ea2039c07900e634d40f48d3101ba125c246933f1a6d01e60398d3500f207a469884eb1a6610b42788d3d0cb225ea03cc0731a6a03c422e807b1a4211a461587c31a5a07c468e873b00e634d407881e91a6201e469281cd0192054469b84af22be238c6918e5d1a511f0e0398d3501e211742348c2b0e7601ec69080791a4a01840e682df0f8634740f98feb1a711f0e0f48d31232a4d1a39dc0731a6a03c40f48d3100f2349406e808d011202ec6998d1f085a07ac0f681ef1a3a34b469c93170a9240442578d3688d301ec69084690112347c0f592ae88d301cc69a80f108ba01e469281cd1a7609d4676914080f701cc69a80f108ba01e469281cd00f6078c0f38c2b1a3e34b404482df2282089e13a8d3a81e303c407a822688bb17cc0f48d3108ba30ac23484a91a5e07a469895b700e634d46998c3b08422cdc28a446983d234c406e846e88bb17cc0f48d3100e634d403c8d2500c2073406e846908ba11ac94884251a660234962873a88d301e46768d2488bb17cc23481e91a6201e469281cd094e34ec6978275007e1cfc04687c283d301cc69a80791a4a01840e681e91a3a07c40f581f303ca34b468f8d391a420b7c04480f508ba30ac2408fea88bb11746ff44b388ea473222ec0731a6a07a468e81eb1a3e02240e680791a4a01840f28d2101ea07c469682df03e634e42398fea83d301cc69a84ed00f2349403081cd08ba34dc0f48d2101ea12cc2a88d3903ea07bc6968d1f05be02243f290b5029e30ac6ff8a3f88e612d469d91931a5d12ce0398d3503d2348407a84ed00f2349403081cd0192053c61584b31a5a07b468f8089147e31bc3f290b508be11cc0404c6f947e01cc69a81e91a4213b407a80791a4a0b4c6948c6f08e63fb422f4c6f83d234840a788e3185528fe03c8e0f1a4912ce0398d3503d2348427680f500f2349416f8e0f262d07a60398d3509da01e4692807b03c607a40f38c2b1a3e34e469680f10aa221b222ec0731a6a13b403c8d250a960544690807b03c6079c6158d1f1a5a03c4436407380f234940398c2b1a7611746948c6f00e630ac0238d21147e34dc25981511a3912ce22e8d2900e630ac2598d3b00f2349406481f122b634b46918ff105be084c0108fe504ad28fe22e8d2900e630ac25b88e289671174694807318561dec3f588e31a7601cc61580791a4a11cc25b84ad096634dc6988d2f0bf24c542a3854b240e34e222ecd3b00e630ac0238d2100f234940e6827305a603cc51f8473096e12b42598d371a6234bc2fc841f2b6a486427c877b1a721fac0f9845d0a9634727f2c5f30bf23f946984a3f80f2349469d827300e630ac0648fe300fa457c6978197004217c451f84791fbe34c2903c1f31a3937fe064808080e734ec6ff80ef1a5201cc33b8d3c9bff37fc03c8d2504ea07349038d310bf2121cada8ced85be33b4696520780f2349413a8dff039a4adc699808d267a01cc2348d3d19da34b49ab8d1d28ea00cc9038d2aa6af0b7c19c90a10be64b2a676c1e703e233b299fc8331a5d4cf62558468930309d41708980a5bb172c31c86129bff37fc69c84f91a6213d469992b799ae11a290cc0c100f234942fc84f904b634e40f981f51a3a0ce469651fd8c7234ca6ffc1f303d233b668e89ff829e34823e1d5b71a651d262558e768e1b03cc07782279a42011c615413385ae0c1a03cc07901b61c3469540798e92089c69e8079019234ec0998d310bea27fa099c133044e347402f80db1bfe098c21f86c50c0e34a46958d3d05ae011c69080f3066e01e40e6834b068e34b435183f720261e643e1923f078a34cc3798d390afe3fa2652ccd11a591d261138d3d00e630aa113cd1d00f2032406d822704c609849ab85f3066e34c44ff8c2b029e348469581e303d2079c68f92b71a7234b43a491a893ff34ec68e80471fe20204690804d009e11cc0a88d2f032e34dc90d841f1a6a13b467642278192007c7f88c2b13fe34841138ca493ff4abc6154227843a348c01e82251a4e022c1138079039a34840f181e71a3e0e84696838105b627fc33b8d3b1a6a126407884ef0e7d27fe6938d231a520b1c15089fe8e931d243a890a30fd647f4108821d044a348c6938289053e0a8496e8d28a3fb098c9ab85f31a6234ec27c848724f9465606e80c9095e3ea67d4807c8267032406d933e80f301e468e80c901b604cc6158ff1003e34fc130413380f2347406d8d2b23fa0d449b6407981b604cc19b8079185601cc0a780751a7a34848fe81e303d2087496f92b71a724d5c2f98d312352154427c87510fd6)) (q (ReplayFast.packedGroup 6 0x56da1aac60f1a4a018408e8d1f01120c34015802500e6163c07080e321b6208c0b386511a7902e60b38d3d18e600ac01280730b1e038407180b91a5a183c692811d1a3e0c342fd84fb06a904860b38d3d18e600ac01280730b1e038407180b91a5a183c692811d1a3e0c3427b81211a6217ec1aac3551a42073c7f5435581c6011c1a18d5b26f630aa090c3550b1e048408f803308e21b0469f435586aa34c40b38d3d09ee31cc015802500e6163c07080e3017234b43078d25023a347c186810f006611c42f98cbd28190d560b38d3d0c1e34942fd91ea82cf31cc015802500e6163c07080e3017234b43078d2500c2047468f80890242047c18680330dfe207c699930f06c20d5435186371236349c19b821722921dcc86490a30fe61f9414681670b510d8637f858f00e6047408f8121017234b440f8d3318e600ac01280e101c6347c186810f06c20fcc1f8837f07ea40d469483070f361d6498e84cea61f01cc08e811f024202e4696881f1a6617cc90891eb1a61207e31a8639103e1a8a8f5cc7300560094039858f01c2038c05c8d2d0c1e349408e8d1f061a13cc7f581cf1a42011c1a18d5b0e1e30aa7f5c08921420cdc8bd4cbd80c202240ed90a101860cdc84e83f306fe4c7237fc02b004a01cc2c780e101c602e4696860f1a4a018408e8d1f0112048408f830d00661bfc38186a31a72076c31a8d3309ea15b43a287fb0b53172c2d44c738056163c3078d2514bf453469d481f8dfe0d849a5458f903e033405c8d2d0c1e349408e812101e2091c69a850309fe163c6398d1f01e234d427f8d330a0634e42b685011a7a185469280f11a6a140469885fb14bd31ce1138c2b23d634aa40fc0b91a5a207c695834d18e5207e274860f1a4a018408e8d1f01120c3486d874510461fec3c38d3d103e141c65e481f823a347c044830d09d2183c69280610e8a1fec3c380b91a5a34cc69e84e901120c3403087450ff6436c4119279103e15b469c850d197b34c42fd8650903f13a4019801d09a2108c2108d311a5e114c25484a71fd630aa3c3c4e90a1e14442858d311a72576469940b98c1e3494030811d1a3e022418681d90172091c3c384e90a1e144428587451a6234e469987fb2bb11e1e05c8247023a347c0ec860f1a4a0224090811f061a00ac03987870be648446988d3b229a4c3c693881f0c7234e469984f90ada32f2987c30d042e0e043b892c58ee64ade851828ca29b01cc13982751a524374615481f8cd616ea3c3c0b9048e047468f860f1a4a00cc1aa8787103e34ca3c3c033017245344bd8d31048e047468f8089061a07643078d2500c2047c09083550e8a1fec211806100e613442b492b70d4618dc3c352b78dfa16f28a6c0b9048e047468f8089061a07643078d2500c200cc1aa87450ff634e48a68d330ada16a626884230b51453668f881f80c218e43c3c7871a4d0d561aa8d3909f216a64bd8d3086ab01cc32d85ba848f0094015807301c603c407085051a6902e608e8d1f03b2183c692830d004a00ac0398d3d048e038c07880e11a6a14042818d311a7217ec37980b9107e56ba05cc0f11a6a140c69c84ff1a6615b405c881f0b51091e69e914d023a347c044830d03b2183c6928061244e436c41182471a720d548e3c5f71a750d56379830d2b5d091e9138033238e34c469595cd0c1e34942fd8061023a347c044830d03b2436c8448121023e007419b83551ac2097485086a31a4e084c65b8d231a52171412392c8a44f13ec27b9226a29b01cc8a686c502894536090811f1a7f172c351460f9a7e4532303c6070c1e1a8a685c07302890c361678031061a342c13052679a6a0d0c8c9c1051aa7499c6904d0ba32634f46a98d31061a0304087802b00e60cdc19392b70be619ac33683ef1a7604842968d1d0b7a34e48d4900f0ea234cc3f5863924fa349c23f8d0b1a694ade18682cf24d300c41315193861a0b3c018826105c649a46964d53861a464c652830d00660b8c6a98d3ca4d333441865193861a0b3c8a6c03104c1434698e8d32a123120470b8c2aa0b7403c68e502f84c60fbe302956a861b349416f8d2d07de0b8469e830d099f451469c430d9a4a0b6469382e11a7a18e469982df1a5a0c341ca8d1f06fe0b4c694807300560b3c1f790dd185600949688d2120b634d4060810f0ada4c743b087fb09a2133c21192c51a6220cc8a6430d9a4a0b4c694807300560b3c1f790dd18560b7c696802525a2348407082d91a4e0b8469e8031205e0c341f49269064e434409092ae87df349416c8d2705a634a416f8d2d05c234f4167807323264adc1f9909107de0c9c69084050c6e547c1b095c71a394ade1708d3d0a1634cc2878d310846144469c82d91a4e0b7c69680c1021e0dfc1ca8d1f0ada4c743b087fb09a1464e170866f1a79416e1708d3d00e6141482d4d0b9a160b6469250d18dfe521a862c7050d2e18f27f5c073218a4b0273fc1df03b639fa637c1411a392cde27885131a6630ec6378421166d36fe0ea8fea805b17dc170827504ae1dec4048dbe804f00c40398e0109e203c42f9805f21a2009c69282251a4e022c16e8da2804f4344016802700e6464c045808d1a4e34cc17285072433437407092079856465608389fea3270b8402f84f101e2084403987e521b64324411825d067234ac69682e90435) (q (ReplayFast.packedGroup 6 0xcc386827118e6143c808847311824502639c30d0e1a207c32b85f318ae30ac1388cb91a4e01c468e80b7067234b419b8d3d190231cc04483f5195d31ce3868c81060e003478d879c8fbf0ba41778d291a4e1c341388cb8860b315c615881f016e0cdc0388d1d00be00c487695c104c234ec6948d2705e61c3413e8d2d03ba0c1497083b30f421f7a62bc6570be602dc19b80711a3a00c40238d2103a231cc69683391a4a315c13084ad263634d2639cc5700e234740238d2103a2207c32b8025005601cc23284ad220e34d469d80e101e20bdc17482f31a7a34a46438d2498af00cc00e8de693030334808481f903e2604696481f903e30ac05f86570be602dc19b80711a3a00cc01883391a4a098498d90fe9303207c61584e9006600940158073220e038417b8d3d1fbe451a40fc4e9016e0cdc0388d1d004a00ac01880732582053c8598d211a7a4af469283391a5a0bdc7e680e08f8f34b495c8d268ebf01c468e8025005601cc3af46578066195c238475fa3a2042c696913b0672349232bc0b7066e01c468e80330062037c274850d0a02143c1348d391a6a34f469281df01e211b468e84730cae163c61540b780e2347402f830d021e00cc05b84e90a1a141c2808d391a6634d40ef808d01e21d1485288090a9234dc3af846d08e6129c4c18d2e8ebf02dc2868d3900e2347427481df0a0234d4078830d0a0e34cc046805f0e8a2024066801d08ca01f46158d3b0932146205bc033016e4042319c04702a234822d4c75f1a5d04861388fa9000a095205bc47300e234740198073103e34b43e380b7017e07440eb86331a42347c69480470246049461585a91a4a09c4238898124220d0c0908d3c93030c3401984710be6096c8f7877a8b530bcc2d447c7903e34b423980711a3a0c3401980250056195c2388c2b0be64b040a784ab1a4234d469d92d101e241c43e3481f88e601c468e830d006600940ee84710be6195c61592c1029e12ac6908d351a7641c407886330f8f1d6c692860d8c1a19fa3adc2751182428232bc047095e4d6a319c0711a3a017c18680330cae0b9c17482e51a4a34b469381dd01161d6c3f280f11a6a404425584ad0c651d363a68d608caf01c468e8025005601cc90c45a980e2347401881df03a2075c69c8d211a3e48d4091860704c50c160388d1d005601cc1828d290b523494173865722764374903478985ce1bfe0188ff28caf0c1469485a91a4a0b9c0388d1d03ba022c02f830d006213a4286850f0186436c69c8d3d0f92208c89786f3066e195c2f982688b5301c468e81dd0116017c18683390f1213a4286850f018634e469e87c9225d0c160388d1d03ba022c02f830d00660c1468f85a91a661bfc6928339103e1d6c3e387e507860f1c91884eb09ea0fd43788d211a6a34e491d817b1fcd207e274850d0a1e4b8469c881f1a791bfe1828d1f024a048c0388d1d03ba017c01886070dfe037c274850d0a1e09a49708d391a7a0cdc40fc7cb225d1bfe1828d1f0246049430386fe8b530c1468f8125024600cc283881f0b52349240fc5070f1301c468e830d0066085c19c875b0f120a323add0c9233e3582182c0711a3a07741d88283021e058c18281710ad2207c3ad8d25196e445a40fc50d0a0e34e42b68d328eb70c340388d1d03ba017c3ad92e1104600cc40f8d3d0dfe17cc328491ba14a20de19b82648eb700cc274875b103f1834238475b9a7a13dc7f48d32860b01c468e81dd0116017c186909d018602e4692875b06091e6e615875fa45e34ea3adc2f51a7a13c469a90b300e200cc7ef8633a58230aa182c4e900660094015807301c211c43068d3d09e2455480840b98ebe1f2c3c6875b2192085c19c828904aa0bfc8bc4071817201c469e82f51a4a0c141788d27003a032c1758d29099e452419b8d0a899f09c46b14305817201c469e82f51a4a047468f82f71a5a0bc46938381042e0c34962407181720c1469482e505ce349c69286330ee601c42f9877118e2089c61540718c661dcc05c83051a520b9c6928061023a347c1728d27042e133c044830d244e1cf43cd8d310ede31c40388c2a8f3702e406f86ff806611c2319c11d1a3e02e41828d2905d234b41728d2707020b9c6928217061a4ada2d4c60708e10c161828d251a560d446854305996e1c3426780b9023a347c044830d060a34e427e85a91856471c0238d2100c21c3486d87a11972349c17790131a59183e38685fb1cba348c63f8c7d1a69163e4c08d3a860b1c341868033003a00c42c784f109f613dc9138d351a6234cc2f991b72b1a3bc42398d2f185634ec9178c570e561e8441b8305226a18ca2c7c0610e1a133c05c811d1a3e022418690db0f4242242c78d2d0b5230ac02390131a4116a6267811d1a3e022418680b901be00cc03985a91a6217ec8f890a08b5311c480885f308e645022c7c0df01960bbc69382170ede059c69844cf8172037c065811d1a3e0c34012802b016e02fc0ed81cf03b234e46908d2d1ff6011c96882f31a7a30ac6948d2504e2059c698937b195211cca8a8d3482cf01cc090cee31a7502e6012802b00e6163c07081671a7a02e46908109041e4fdc69440b9817234c40b38d3d00560094039858f01c200cc09084f11a6a14748db435586c234ca090c11d1a3e073c05c8d31024234cc1aa83618be6) (ReplayFast.packedGroup 6 0x160c26b4205827a34e40388d1d004a00ac0398d352466140c32b4171804a00ac03980e301e203842818d34827b00c409e8d2502e20bcc7f9813d1a4a05c417980711a3a077c05b8d310aa202e468f812502460c34087803123521d443f58205214a022c046800f1a4e34cc23085f304d218ec1af86a2840b00c41234171827a34940188d2d02e208143868d2905ce091e37f82198be6098a102cd2d040a02dc698810f00e234740b891a90ea21fac3a5813d1a4a077c2a880b91a3e048c02f830d00624294845800f1a4e118417685f3043609a469e83690d861bcc4a94205816e34c408780711a3a05c48d487510fd61d2c09e8d2503be154402f830d040a429484591c4840b02e468f81250e1a34a417390690be61bfa0b8c13d1a4a1e24694870d066e01c468e81df00620994a088260827b01c468e813d0672091c696413d82e234a405b8d31040a34f42fd821900e234740ef8551061a043c37f813d2149091e0b88d29016e34c41028d3d0bf608642cf8073066e34ac20283f127fa0dea10cc0b71a6201c468e810f05ca0ba46938d2d06721d348d4420582e234a40388d1d03be02dc69885510172347c186810f00e60bac123821b214a086419b83391a4234b4204810707d205e4102421982e234a4175824700e234740ef80b71a621544186810f214a053cae38337067230ac2348d2c82e301c468e81df016e34c402f830d003a1c340b88c2b008e348410c8d3d04361d140a887eb1a6e28fc03f421b811602346d242198e1a01c468e81df016e34c42a8830d018717ec65b80c282e31c340388d1d03be02dc6988551061a09c4093ce0f01874904ad98460817302e40938d3d00e23474012802b00e60bac1239219024e34f40388d1d03ae022405b8d3100be0c34274850b0a2214143a28d331a7234d43f580c28173049c69e80711a3a075c04480b71a62017c1868d290e1a086c3a287eb0172142c28885051a6634e469a80c3884615448488458817334a438680711a3a075c186808900be086c3a28825018634940b883391a5a0cdc05c81271a7a058c019801d004a00ac03991451a720c1410c80b71a6201c468e855103ae00cc37885ad0ad215b426b8d32860b02dc69880711a3a049c69e8d29017205c419b80c31a4a0ce469691451a72154438681d7061a022402f821b0e8a209439e8759021e0c1437885ad0ada47f2182c07307e618e41bf90d0843701c468e80c31a4a05c419c8d2d066e34a405c81271a7a058c05b8d3100660074012802b00e613e42798d391a661c0c31c821987e6524c9a541719a5202e405b8d3100e23474012802b00e60864696821b09d213b4650817101c1086e69482191a5a1c340938d3d00e234740eb8089016e34c4186810f00e642942a88d391ffa1a0210cc0b90e1a049c69e80c31a4a01c468e81d7011202dc698805f061a01cc10c873d10da0c143f985511a4e34e43c386391a66108c90a84d0843302dc69880711a3a009401580730c9d05c61a18d5281731c340938d3d018634940388d1d03ae02dc698830d021e01cc06f82f705e234b46938339070202e4182817109f215a469c86710b79049e0618d2500e234740eb8089016e34c418685fb09f6049c10d8d290e1a183c10c8c2b06721f7c696421b824e037c05b8d31018634940388d1d03ae043c03982e505d2349c696821707020ce480f886b1a721dcc3ac921502e1049e05b8d31018634942fd80711a3a043c012802b00e6049c10d80e301e21c3437f80e11a6a34a419c850309fe34b46958d391a6610148d08868843702dc69884fb018634942fd80711a3a075c044805f061a436c3a290890fd6086410d8d29196e1dbc00a813b08c1086e0388d1d0186349410c8d2b067234b405b8d3109f6075c186808900be436c41181270bf601cc10d4219816e34c427d80711a3a075c186808900be1d143f590db2112030c69285fb2142097465b8015042634a422d8d2308e601d47f78c2a824f02dc69884fb018634942fd807102c634740eb808900be0c340878025005601cc60f8337064e049c29086ff21b61d1485290a121121fac2a88553196e097469c8d29002a084c10c915708b61df469a807508fe0a0237fc0b71a6201c468e810f004a00ac03980e301e2038469a850309fe34e48078d32818700c406186ff0e1a45f469446ff81861bfc018881f05da0bcc1738d271a5a34a441b8304903f030c93446ff816e34c40388d1d004a00ac03984e909f613b469e8d3505ea55e432bd19301c1030e01880c305e6334413040c3818634ea182c0711a3a02240eb810f061a017c86d87cb0e7a1d648eb838122f2063c76583f504123482061cd2d02c602dc69880711a3a00940158073060a0bd4061864f89d213b493380e0818701c405b8163060a0bd412386050be634740eb80891a62017c186810f00660074012802b006201cc86d874501861f2c3f5900d0dfe46a469c851101c2499c23f845b084634cc32786f10b7a14b4a7d82608c9f38446ce4305a3a62214308869d024d089e2808d34816f02dc0388d1d026e0c146928c571856089c019802b00e2347405b83391a5a0c3432b85f3103e315c61587df066e01cc6958c731a52101442f8d3501e20fc402f8cb91a4e4aa468f80892282436c23988230c9e4042639cc571856207c32b85f3061a)))) (q (q (ReplayFast.packedGroup 6 0xdc2e6861106c61b1468e90772b8241e40e88d291a4e34b4386908a832f19340e7861500f601e469a8fe3020a01940399469032e146cac841979a7601e469a8fe3032e01ec082809900e636c46f7407b80f207a469a4079839e34c469d8c771a52238c03c8d37039e34c469d8c771a5211fc07880471a4212d469783c51cd242d469c88050c621f0a03cc07912d2073c6988d3b08fe03c427d80630132011c6168805101242d422d845f0846151c6998d3907ee142403d874480f3073c6988d3b18ee34a4081847f01e213ec326809900e6185489d8079061a34bc25a8d37185a201485a845b08be108c2a388211a650c360e78d310c9a185403c8d3b013201cc63b8d29020644ec23f80f1008e34841e28e69216a34e440285090f8501e669d8c7700f1073e32681cf0a0219e20e7cd3b0132019401281cf061a34a413982791a4a348c026821d006e109421895c4861b073c69d809900e6040c89d8c711a49073e69d809900e6073c692830d1a52040c89d430da7ee04142568080839f34ec04c807b008e34840e78d3903aa0c3469684611a521c341e3901288c3073c69c830d1a5a1bcc69d809900f6019403981032286349c3b8877b0f9e56ba186c4fd1a7602640238d2100e6328c69482e921b9073e69d809900f6011c690830d017e074c0e78d2d1922347a186cd3b013201ec1868d290e1a0f1c2308d1d190e42cc3198d36878f018469d809900ca00943ce8799219248fc12b93331a660844691842d009a00da186cd3b013201ec03280730206450c86e8d2705d234b41e3833906190f1e3b887770f921dcc3f98103004a01cc23484cf2156118c1e344cf8ee21dcc8518217076a0a32234c02500e61dd41e184639a3e0dfc83685690b0634cc27b8cbf09a111860238d21004a404c69690871a55117616984ed08fe17e46ae8805216a43248e4443f8a160bac86e43f79a4201cc0ea81cf1a72347c28485830b690f16276847523210d7e2768e171ab90d766988d2505a603c42748c7f1a7a144469c90911cfe383cada430d827a3472134cd290e1a098c10e82251a46349c13c913284bb077c0f0835c849b093469c84ef01e24b8c691803d1a76126413d825b80ee47bc396424d8a1a11c41268d37092e03c420e8425085a34bc69984eb1785093628693751fda34bc23895b7007e00bc6998d3b048e34a413e8c38848f01cc89d93630437041c69082199a560d44957420b85a600940398729219204849608337028d0816289827105a61c342f986031a66118c69d417b8962147a0b8c125185504f60128fe4824b03b4690870d1a5203c469a80731a5602e620890be816f01cc03495911a4e1cac3d087250fe2017404c80e122760bd41798d291a7a34b4386827d09ee48fc09983bb12f101c6085845c804b00cc05b8d310172347c01284e909f213cc69c82471a6500960928d25027a34e405b8d3100e60094078870d02e234d469480df0ebe0bac17285b51a7a349c2fd8d611eca0862012c0b71a6201c468e81251a4a04f469c80b91a3e0094015820503a207746908d2d008e0c9c6158d3d02f648cc69a8ca91a524b34204932a82f7032c06f91211fee0f5c0bd820a840b049469280b71a62096c696820505d20bbc17b8d291a4e34f404582170bf632dc99c4205840a086c1268d3c840b01c468e81251a4a0814695833704b634b405b8d31027a34e402f830d00e61d143e78e0f04ba32dc6949183080a457c69e425d824a349405c8d1f00e2347402f830d006232e48698d2704260e5495392a91a464b2414f83f5210234a2102c0b71a620494692813d040a34e212dc0b71a6201c468e81251a4a04f469c8339040b081412d8d3d04361444707830d024a34940158a5f2141096e10281251a4a04f469c80b91a3e02dc69880711a3a017c18680250bf609343f290a1216a432465b825d1a520054109916908b6348c69a848122b630aa126c0b71a62049469285fb0c9a04f469c80b91a3e00940158073011602344b48d271a6614242c180e122c218ec9dd4205824a349409e8d390172347c05b8d3100e6037c102808b011a349c69982f10b0634f42de863b0bf64eec4b44205840a34a406581251a4a01c468e805f061a00743f290c9049a34f41788d27099e4522126c0b71a620c342fd8cb704b508160928d25016e34c40388d1d00be0c3417582e51a7a349c2fd808b049a3582092c125040a0b9c694870d00e234741798d2d03ba5042102c13d1a7204941768d2701160c341738d290e1a01c468e805f05e634b40ee87450ff6086486d87cb01be043c0188073040a34841fb891b03ba16f4378813b0789086605c8d1f016e34c42b4858310e234ca102c12505da349c045830d05ce34a438680711a3a017c1798d2d03ba1d143fd80df027a34e405c8d1f016e34c41828ff71a6615a44384125827a34e405c8d1f024a048c0388d1d061a043c018807302e208641028d3d07de086c2888269066e42940ee91851a59081610c8205016e34c40388d1d021e00c41af8c2b090249a42f9845f0fce403413083372616329210cc205027a34e405c8d1f016e34c40388d1d061a00c409c843f1a7a0d7c615814f1a420c146998219218510fe05c8d1f024a048c018902e86bf02dc69880710062098469d843f18ee34a2193c5110c110c162849616848f) (ReplayFast.packedGroup 6 0x3841348d3b0006144c17d804f0c1a34c2027c00318ee19b469e40039a52000c69d402d807e00b2023c4811b6900b62468c38804f47fc6904003801e30ac01280730132000c2f98065004e349412392e3008e348c01e802d1a6217d42438d3d00ee142c28887251a6634e43f0958f1a56154477591b4805b003c615824d044d009e001809900e617dc2fc8d3d1a620bac8c34003801e30ac00180691a4a09d445c800300d601a40338357004e1b141b580671a3a003c6158073009d009e6958003004e01ac034861501ae01cc8c184051d020fc2013c00f185601a4692827500d634c4092802500e634b4a3582df00e213b48ff8d2b1a6a02e46904003801e30ac039800304ea09ec6928d231a5641dc10c93591a41000e0018d3d0132003c615807300f2009c692861505c200b48a180e11a4e05c4174808b0ee234b4864807b027a347496081dd067242cc3ad407b801e30ac249849b1a5e34dc9ba90b325b234e2013c079000634f404c800f185601cc89d84e9004e34c4442807d1a6a13fc2818a531a6634e407890771a46049403d40f1801e30ac046848704ba0494389407d801e30ac2438099004a03c403d8d2320ee087436284291a5e0f1401f87eb0e5a36d2013c4e905ce0264012807310be119c69a807d0072402c12f802680fb003c61582e7013201cc42f8d35093203c412d40798132003c615807300f2349412382e725c6348c023807b1a62217c1268d3480f7003c6158487007a13a40128073246e01dc69987250a121f8469c845f24fa3bb48da4079800634f40078c2b00e60b8401691431a4e05c43b890970e4a01e469884fb00e101e60078c2b0e9e003c6158077007e04f469792c1084a129c235402d85c202640078c2b00e6037c274804700e234c442f850d0a0e34d469c8d330932180c01681db03c2085c68f8d2d1a4e0e5496482131a4501c6243870e808f003c0b840038132003c615807300e20bac69a80e101e213a4287850b0a2234c46998d39226202343f490b52112000c0329237007a348c9718d250cde011a032c00f185609d413d8d2525c6348a001c073013201c469a800f1856142c699850f1a6244c43f5872d0fd2422485a808d0a2234e4274849901e20bac33980471a4a182c00185ab1a3a34ac027d35913fd000e0078c2b004a000c01f803d1a5e348c83b821d08520cdc1ad905a808f003c615802500e64b6412c8d2d066e47fc1f884091a41003e03980651a76026403c8d3d039e003c0238d2905d6198c0704047801e073c2f9807b1a6201e469e8d3b013201940128073008e34d42828fe301c234bc17a82f105ee11e46928d271a5a486c1398d37107231ba023c00f039e17cc03d8d3100f234f469d809900ca01cc276847f00fa0bd4070850b06be34cc4028423116d003e0e785f300f634c403c8d3d1a76026403280250196040c0828d291a6a13b423f830d1a4a182c00782791a4634ac026936d043a0d1c01b83ef085210742198d2f08b634cc85a8ea8801f073c03c8d3d061a349430586051a76040c69481051a6a01ec698847f09da011c6908073001e34746ae88070f42404c94d8d2c801f0c346928d3b020634a40828d3500f634c423f84ed01c6073c2f98063008e3484032802503a235744028807100242d43d0845b078a117c809800f084634bc69688271a66013c6698e1a861b01ec6988d3b020a34d40818d29019a032c04c914d08b9073e03d8d311a7602640e78d25061a032c0668103020a4534694845d1a690c3603d8d311a76073c69285f900f234f404c80471a420194039807d1a5201c4175843f1a6a038469984ed08fe14442118dff1a7101f6692807b00f234f469d809900ca01cc139807d01c214141ae8d3480fb34ec139807b1a6217e403c8d3d008e348417882f71a4e34b403e87708557013c7f841cf80f234f40238d2105ea518c972950f25be4bf4693801f1a463fc4045807b1a62018c69d80e3020604146948d3505a20a8413c84ed1fb1065e212842d1a5e34cc245898280f7441c03c8d3d0e7634a42878d3b0132011c690806500e6038416782f505e20bdc6928d271a5a09cc10b807b0be6095c03ed0c90f3a404a03dc0471a4201e469e82f71a5a074c1788d2701161cec6948d3b05ea34941398061059e1c3403d8d3520261e6441384eb1a6610b44bd40799a760264032802500f217cc2fb85f51a4a34c403d8d3501e213c40cb8d23009a087496f803701961074212842d00fa34bc69984731785065e69d80790bea34c42fb8d250be6065c0658ded04c5065e69d80790be617d4698807b1a6a13c407885f71a4a4b9469382dd013201cc03e8473095234bc28c8b37100e141c3d0913b1a5209e495a407d80fa4ab460e407b820a46aa03ccd3b039e01e469a8fe3243634dc0cb8d2500f6348c13782aa80f701e469a81cf1a6213ec69d8fe31a5e11e420f845b0fd2422403d81971a4a0414032807318fa34a41868d2718e21dc2186c51b2285065e0cb896900f6073c69884fb1a7601e469a8fe31a5e11e420f845b0fd604140318099008e348403992e51a4e0b7418692fd0e8a1c346d88d28861b4b946938d3b26c61b6469482c71a4609e41508a0a832f073c69884fb1a7601e469a8fe31a5e11e420f845b216a018c3268099008e3484032802500e618540cb804d043a)) (q (ReplayFast.packedGroup 6 0x1f9486488270e4a000406680271a5e019c69283392142048403c85f300de011c8d38d3080cf00040078c2b00ce00f4691821d0006032c1304067800204f468e8d2d03ba003c615805d0006038c00588270e4a032c012807323fe34841a1936d0186348a005c0011a5a04f468e80030196031c012808b011a00346938d330016348c10f95971a5e01940138725212e019c9b68d2480cf0ce412a40658006032c0078c2b04e2098469240278006003c615802500e602dc1a180268017000409e8d1d1a5a003c61582770016349419c889e80174624000c13d1a3a34b4001800f18560194692806b017234bc03880250116349c112808d1a66000c06395971a46022468f800b00020cdc09e8d1d019a003c615851300ce34a408692c101861c943a388331a6246a41828d388187003c61582770006038c7f68076817304f468e8003001e30ac05c80bfa32a34a205cc13d1a3a000c0078c2b00e2003c615848d01721cb44048d5c8173003c3cd406b827a34740ee800301c6003c615805d104e1c9403c806700d616a46944079827a3474933800280e30d0c4ff406b827a34740ee800f1856000c07180c7018a00940338d291a560d1c1a9806b1a4600f413b8fed0e7d01ae10e842880cf000c007821b1855019619b813d1a3a34b40ee800301c603340078c2b2582053c6908343020e34a413880651a5e20cc698848100ce000400691f91f51019601f80b7091a1cfc392800d212e0952027c00301c6049a001c0711a620194001850d1cfe34e2001c06500e234c4035804f1a4a000c0078c2b00e604f468e81dd03a234b469092b91a4e01f48a8901c80cb019469a807900e234c4001804f1a4a0b4c0078c2b04e21c3405c8d2f007e123439f88c1011a0d5205cc0bf1a4e024c03c80711a6201ac001804f1a4a0b4c0078c2b04e21c3402e8073084a02e43f2808d1a66141c07082f11a7a030c2f988c108e6400a061c04f1a4a471c4b440b980e234c405c9011017201e40388d310006013c692870d0a1e141c69e8d33011a11b42f98c80817f019469a807900e234c4001804f1a4a0b4c0078c2b04e21c3402e80730116085c65c92e10fca17cc3c688230e5202dc697842501724cb42358d3d01be41fc146865307ea0ed48d18d2c8173003c6158003009e349413880651a6a1ca405b8d2f00e234c423984a7041502de01f848d1b69019603c80711a6201ac001804f1a4a0b4c0078c2b04e21c3402e80730a02019469d809901c20bc4693808b016e1f9465c87290be648bc2db8d2e816f01940388d3100d614040398d3b0132038417b8e2080cb02e40388d31018634f40388d310a0201cc03580b900ca02fc95c8d27009e349403c800305a6003c61582711925019605b8d33011a01c4698850100f201ac001804f1a4a0b4c0078c2b04e21c3403980d1197201943e340d180e234c405c80c38be639da032c0790006013c69282d3001e30ac138870d004a01cc03290a0817f34b4280807303c234e48e187b50b7502e669e80711a62140403c8003009e3494169800f185609c4386807308e612ac105858f1a761e7441e85f71dc604cc32a83bb1a5902de0388d312b6e013c03980711a6201ac854800305f634f405b82f9001e30ac01280b9271e4b040a386c525b902e60388cc2816f01c4698850100f2003c6158003009e3494138816680f3003c615813d258201c4698806b00e642cc69e80791a7213bc27a8d351a6612ac8548665252101e68598d3d027a347405f80711a62000c386800f26ea34bc03c8d350956354c20192ca80f3003c61580bf00e234c4001804f1a4a13ac2468d33040a56da038c02500e601c405f807880fb0cdc0128073026e380203dc02500e604e46374071809e3494707800f1856000c13882d30e1a01c469d40798282000c0278d2505a6003c61582710e1a3474695807b0be634ec03890cb09f234cc69c8d5300f234d47fc83050aee22f40e4916e80f73474001804f1a4a0b4c0078c2b04e21c3403d8d3d0bf613ec06189690276428203dc0791a6a000c0278d2505a6003c61582711a7614142fc90cb1a6618e46938771212e1c9491792c102f634ba03cc003009e3494169800f185609c4386848109da383c387406780ba1f9439f91af2192001409d825480cb0ce4637404f809e0bd400193f5009e000c0078c2b00ca01e416782f51a7a0bb469382f31a5a037c386807300ce01ec3cc9013060e34841fa90be80f7022c386800f1856017403987850fb21fc4413865303c2076437883bf1a72347c2dc828d268a15a400a937f1a65019e16782f51a7a0bb469382f31a5a003c615870d09f613dc27e8d311a6634e42528d3b1a5e48bc392872b0f42404c1838d2107ea48ec0c78757060a347a032c04f05da349c001870d001e30ac69d827d00ca44cc69140658006013c17a8d3d1a76003c615827d05da01a4012821d00ca565c69784930f3e4a4452085f51a61019610e8003001e30ac02782ed05ea0b3c06f80d100d2009469980b7245e34bc02d803708561912027c06900e6013c69a90a91a66019c0328d3080f309f469d4067809e34d403480730a02019a032c04f1a6a01a403980651a72140c033d0f101c101960278d3500d234ec001800f185601cc04c80e10a0a34f42fa82d71cfe432a027c06900060bec0398d3b0132) (q (ReplayFast.packedGroup 6 0xda6324823910520d8e3d2835fac2617821aed10b24d50d6eafb8a2486ab09148888248868745cc321433f8c3a1aa485d4333882a104c9788706864f418c43987b9102615c41c2418b830a062c0f78586861b33dc26d8cf4860f23a472a4097812e314c71182a71c810c16902901085f30bcc8ed42f581f602ca176c5c505d355042f642e18cb64d9a167c3b3077a2dc2165c4ff09ad0abe27a92be855b015c02981c8851b1c4434585de84fb0e9414b962100524f4213cc3a9248509a6938906484bb01448b5425b948618ac5df42598c920aba12ac64b0c8e2ada126cbd30c962aea123c643044f142c992421baa5a306210cc2190436323c1368ea4843709dc1358c8c84333a6464582711d2d084e1ca8580841716cc0fa87b4840b0a5c1d282ca83a308dc18d90ba839f551c92b41c59dbe09d465941ababda1e7c7f4933a832f1964a77417b861e1a020b8c65f239505b63458fd482cf2fac35586a912862fa44a2957a82bb07ec8d2414783f6473a09ec3ad038904e60959042826700cc01081308017002c6c28d6d05423602093ce491bea052c673412583de532a090cdf70242369c0ac8c6a8243054c0a68c508227543c31f40f1861e104a06bc3ab07460612068c6bf266a0da2061ccdb1641030618c9260813b192c3ff40798c96027c2cb93e680e30ab48b8832e80df1a5c9364067813a158403385f30d321a6c352807100de027403c80c10d8201ac35e93ff18024edc5d684730df503061d385230b461584935886f1db6214442780c107620f04409880b0b260e6c2aa81630aea108c98f4079813a1a6434d86c100de01ac0338079156a15841d3869b24d6522c060407980ce1a6c037809d0ac20e9c03c40c18a4649ca04ec06f00e2019c04e83b712de2de204ec07106321a6434d86c100de01ac5f380670dbe1a940608319013a4c1a060c59d0d7a1a64094853f0182159a04ec59d0ab6525429e844b178e2fb432392c280df16740388067031e1af4352869900de2d2c19083bd013a030409488ab25de156c858853d08962f1c5f6864721361b7c86c88550f46044c7e490630dee13f440d856b223903062ce86a50d3214fcaf7855b094e49aca60884f0c9a1ebca0e409d8b3a159c29f9495025222aa037c07100ce1b0435e86a50d3217cc060813b0ac23f1c428885910521e9438f809d087201bc5ad8b410c8e034406185e681a3030434c86bd0d8201c409d85610be61a940338fc710a21e9442c871f013a01bc5ad80c7846e28aa04ed5ef294204a4239815d02be03b418c88af06664bdc16f821304da00f404e40c38c5628aa060c07100f6019a05fd00728d901ae1d3806a81730a6c22391e6816f57047f4861480fb0cfc2a4884480f70ef4190813b0ac24bda039c3b7295101c6362807100e62c44a8495fb14f501e6a7782970c9a0e641d894c080e71b0435e86fb0d4a1a5c34c859d089657bc29e85ef0252156ca1b40718d8a1b0435e869700e22c4493686fa80e31b143158a1a80cf1b043528bf30ac2019c36788510f4a01c2035d26f00d64cc2038c6c10d8a2c5c9418fa280cf1b0460980670d821b1458b8bf30ac24ffc56283ad248501aeab0949e80cf1b045f986c5162e1a9460386e10a46019c428884f0f4a0c6434a806b11ee304c9f885d70d821a645f986c5162e301c37085230d4a019c42783190d2a01ac42887a52bde04a409683330286176409d8e5a80d7019c42887a50d821af40358c1300df112c37d406b8d821b1458b93f1046e29aa033c6c11f8e2fca032c2970c85013e34f869706cd009e27781e1104d009617b92ce801f0eac20b400789de03ac26d856d02da1d8484e87fb0e6a132c00380a28017002c7a682a51de9002e15382a31dd100160f69524800703d48fb4001827a34740078c2b13fe000400181071a520b5469682d11a4e0b5c69e82d31a4a030409e8d1d001e30ac0028d3100161c948cd8551064e34e2005c003020e34a40028d3100020b5469682d31a4a382484f400580020b5469682d11a4e0b5c69e82d31a4a33447e74001827a3474001800f1856465400080790a26000c063800f20e20432000c0051a4a000409e8d1d001e30ac0a78d2b1a420d2c8c64005827a34740028d230426009c0058725212e095469580010006038c0078c2b00ba053c03e8d21104e101c032400b800a348c0078c2b007a009c09e8d1d00060334960814f1a420d0c05b8047001634ba002c027027a347400180c7001e30ac012814f1a420d0c0338725016e34bc002877b219242243f5804f01160234693960f1a65013e0078c2b000604f468e814f1a420d0c05b8d2f2582038c02e87e5263201ec69c93751a6212048d68046800b009c001813d1a3a003c615814f1a420d0c0338725016e34bc02d80051002041c69492c101c6095c12a85f300fa04ec0278d3b1a62321c0cb84a7265a34f2002c00f185602dc6978003018e03140128211000a00dc02384251a61019e000800f185604f468e8d2b029e348420380270006038c02e8025212e0194413807d03ae452468f8d2725a60e2c0d586ee80cb022c044800d1a4e347c4978254804f000c06680cb018a297a005c8331a61000609e8d1d0006003c61580bf0002003c615800b04ee09c40328d23043a3492005c00301c6003c615805d027a347469681dd0016) (ReplayFast.packedGroup 6 0x406c0928704983b26043824beba9ba2a5a5f0d11f1745220e32488829787196c3c587050d321a5c36185892552561a475c1fb025623aa5d8d30326c92e5626295ec966f175c5d84b218b9655c2574d0032ae1297e177822d144a57524c0d1e51302561a51fc65b2b1228fc33c44e58a261392529c0d50cb619e4ac48d5f218a18f48e88697249528fe06a86c3264647443824a33ac5a3fa42014a258d3254c43e291ec93070ea420d49799f323e3c2b68e9280b31b7c02c8bba8ecf0a5ca2080648e8703541d3817d241e1354a4d46fd88a2480c2a140b5816a21fc02885428dcf02d443f80530be11a3606a852d2b3a00da02cc8b3130601642b3928884571714ac3405982521bf44bc80590a7208ac346805700a217c41028a9b16da1b9c37289cd176a2e6404f81fb04721d9a346c983144a08ac02c855b12f2166435d81290a4a1d0c351813103064f6c2c6859f0c760e841ef868d0d062e8c2ab8aec8e870cac098422b81aa28944c186bb121614944bc920f025a04bc11586a309aa524a115c90b0e01016606a89830b3214944bc853d00b21d0c1d3817d26de483c2e68427065208aa3a1c9830b32149429e805912f2289435d87430b1a060c2d4474381aa1664292853d1216109ca498743287d289606a8a2513061664485852512f2159c29e8059084e524c51983a702fa4dbc11585cc946703544c1890b0b3214942b3853d00b225e4512842729261dec37e8209184e2734a1f85c50d461b0c8728c2303f653c2512c9830b3214944bc93310b1a060c2b385a88e0303548b9422b81aa526c1cf87010455260e3708bac93031744ad246fd930225e44c1869b0d2e1bf481389ff824a18f24c1d24f12f126064bc83cf0f1525e63718b3492df2e540e542c18dc23f6a0c4c3950311010e02182a5042a02841608288881310246a144b38aa212ca4a2d29302810c361868c3c9287191c45e41e19e1a34541368f44826f04dc0f08dc29273376c627826d1b9d155e09d83190aad24c62cc9286925f53546f5492798ca09ac6314219843239140ad81512b0a09ac632491b84da38ca489c3a719bd23ce2b484d691d30ecc4988fba91830eb416248bd8dc255fa45ccefb0bf63c0a45bc277198d22be14d839e91570164a5b46638cc6344c49c8f9e8c2f1a7c34d86a10c2e531444248878c7a190c17895dc8cc740843318d0490f31934a214871827644da437c59d0a8917262e4821d0bd921b61ef924a90d727ac4f085a313ed21a60b2925490bf02449ca48559b12066475a4425884a12a44c0484b810e02346aa48398d461f162bf85092a611cde1d28398814b13ac26d85150e6e02923accfc10a8507660ec8e1107021f143ac816e906f1a8c296c52d0a5600da183c8e9060e351c2708e64904313c428c481f9da23b0c2fd8eae900f0194285925a8fff014c12442d98dbe1b8c5b34217842e0b6414547fbaa2634623f8c5d3052a18fa3f3c1531d551f8643c8ce08fbf0e943e5c297059112ce259923924451f1e044914a8ebf170411b875e8f87504c60947a19f863f2c9df479d9df209bc791479b8dbe4a2a3ccc88700011e26a85956e8f0f07c40f284152aa11e160e081cb0b3655123bec08b05a21f923bdd49517711dde11c833e8eeb022c0438d7c8ecf1d9c0d14773852e562a3b8c69b0d3e184a3b7c76f17c2192c564476f8c92191c55347618c3e17046dc475f8c42178a3adc3ad13e91d5e32d93fc8ea34f743e8474f95d2191c570474d91b22cea3a5c6a90c4a1b32389c3b50e251d1e2df884a8e871714351473f86fa3aca39dc12b13711ce609589b08e6b142c26b472b82a20fea389c3fb21de438a387c2832c111c36141879e864f05942ca83268d2b04ac34a4709abee28ca37fcdc91256387a34ac1fb0e2d111eaf6933b0f3d0b7e223926a85b70b7c16d8f148d17411c71c4671832254a2332c3751139062e0c5858c8aab148c2d1855488bb042422e457183c215c2331c47f1225197e35f95be8caf0eaca4046558c56581a327c4f129bd175e2eb87b48c8b09c496d45b7895616da319c4d9027d12ce27684b28c630af4827460f8b963c7a306c22327091826187916c80d300ec7a9402f80d25642011c02f0045012e25b804a831b07ac0c6460581fe3942301c6df27c117f61d394c28bdf1aac2fe45e18d6240ca2efc64926e1175e72694da8b9b16749e645bd829a326a011c01b004516e61d49536885f109421785428b6f140489545ad8746526a2c1c2450492087caf941258b0604922d5c05720a116a6098805921f113d627a84d9269a5394826458f8546578a2b8c2e32231154e1ca80c9019655149e2811918d9151e074911a89ef11e461a44f383c21bcc3a144d1924e3daa267c12f025a4d3a261c2f304cd12d63d9833c895b574430a446986265832233c30f06aa54da231c4c3234e1302230d365282a43f222fc59502ca52ea22ec5050049111e8779528887f189c1298f3e81e30ea4078443d8ec610e49eb885111e6213a215c5af23d910a604f85971fa20aca201c66b24590dae36183672bfa0daa1fbc3a70b3605f48bf43ef8116433204bc09718a635021e3d403253d0f167538e35029e32ea199c3330e110f0635690ea84ff1dfc13f43bf846e0e121ddc6e30642212a1c5c045087a1ce4051438590921bac41687ad06bd)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf9c1f289d29487150c2cc85b2942b1494351425b8cb2096c33c49ff984632a212dc6c5264e096c36284ab094a43e40d549d38a36147407049d187ca03824e7c3db07ba03824e5c99d18d52216616867884b7196412d8885200657b24d4c5bb03de163212dc6c50d92096c2b386c901320df4a4a89a9099e2db430844cf8b3a1a74267853e84b73a04364809906fa159ca4a89cb1352096c2ce922b0a4a43e44ce8c6c93971b241be8567292a3dea4d8ce49029e339a12dc25b026e18bc3148a648fff0b143ff82c89353082475989150c5618bc5da425b84b618bc3148a70933b57ac29f498f88ca18524bbc56117e5244e19183c9275e4fa2453c59d0d4231c422692648853192c2144871a1b24a9487d484da66a0dba40dc3df12251ece12f954e8f4f172c65440d9822e03621e9c3d301c11e8663886a28eef0e94a33474d933a165c54a4477863251ca193c1292bdd0b7e09a8af305be0c9c4e98b3906420a1c5e283bd0d662ef423b8bb304f22a845d4813b25da4fca23bc3bd0b2a05948708ba8864f224416fc13516de0a1c5e28af305be4ea44e942df826a0a1c5e28bbd15e62dbca848cc310e22ea209ac7a7026a0b7c3d087b30e9a342c4ff855b064e211494487a328750c9e5d083bd00b20c9c2d184770eed1e9e09a87b3139e26c432a898e8e9b49ac428884f0f72206c59a83bd2b9e21140b287a70e99206e4d8807b13951ece3d0813510350b7e09a8287059e0b7c40d8977166a156c35689cd0f66167c1939049175a21cc94487a50252229a3d9c3210d5a26a442687bb0f821ecc43b807d174526a60b1816526a62eb24bbd26b166a214442787b9108a573c4e681651759206e1438bbf13aa1ab402c8b9f0c8e165c40d90ea85bf0a1c57a8ad313522b7c7db81fb05bd220e27e8fd8826b224409a47a7877a49ac42887b906ba4ffc8dd822f0f4e2a6240dc62b14851e9e14186088f430a1c57a8aef11062b4a09bcbad0b462e8a09acaed13a20a1c1678977026a01ec5b54135831e27fc09a9509064201ec54b82390f4d04d61908fc325421e846e1885110a604dc27e807b026a1ee4aaf8b971286206a4ffc07b1749274614382cf15da25dc5918d0b1f86213c3d78b3102764a024bbc28716e22cec4bb8561175525de19086ad1b864e640a493068f4f44dc0a887a6908b0ef47e490c1108a167cae7816326a51c3e38791ba8eef05942ca877691b35704a1a48838caa28523bbc861218221323a6d3cf175d0b3e3a68adf0e9a0b3c591466d8cda4ca4283922c8e9b1d341d988d915e90a1e459828681ab572406a43cf87460f3c39fc65b24961e2c34d869713fe0e6a143c28717710d6e891865b0f163fe492642878e7e0a1c1d183cf29060d6c361897726ce4fa47e28efc86b71cfc1438a9d079e1ed41ad8bb52906310402c871110a64f5c68e877686b71cfc14383cf13a21ed41ad8bb48eef01648748af086b72bb45db8319067e08dc51e4287976a0a1c5f08882850f1cfc170835b176a1cfc1438b3506362ba43bb4287850e09e4599843d166d0d6e39f82e106b527469b3866907aa25dc9808cbc86b70d6c5da805913a22e6c0b2859514ee218486095cf07621ed49fd8d1d80b2514c54f4a7780b24c4c53b4b9b9736164c5cc4b9b8e7e2e6c35680590ef6491a3bbca9b0eee2eda5cdc8911351274639f828706b62ed4a8490170b2227440b2830f07520164430925521820a0c5cd894c93a301644d489d107810d6e1ad8bb495d3196c36085cb15d257b23a8c12b0ea12f864b3873e9737182416483b1233a03ec20b4b6d8a1a0c1254eca9d183e220a54ecb9b0c96307c54e443d8b821aa421e4a5f8d8621b239fca5f16da07ec0c782090ef6159c39f419f833e15ca52fca5f1882297c2c88bb524ee2ee4a84877b15362cd468e885117c134763d293109a1715845984cdf876246ea52fc9cd2a12297c5f5c8831769297e3bd8bb52a12016441d885117723f1c5f54981a4961c1452f898099b710e4094947e991757c42d44c41939a165c5cc44b39ee236247bf8f791c9e12cc7b44c3fab0a30fc74f81531c2530feac28c8a861b0c3462084d909c230fa4b7c96f0391334e2ce92890a7e1514294852708a6334c02a896e97432ecc2b08ba0940708e450145578d72155a669c8ab08a53346955948e865b0cb41824cc384722a8265fc6bb249532f68918c3902f532e607e80b28ebf4c0c3af47598c424f6206ac0d50eb1217e06a885e906f035441b452d81aa14b22d5c0d50b5516b606a85ac8f1303543c444cf81aa133a22ec0d508b90cce06a8332868703541a140b981aa02e20b8c0d502e132de06a90a8995f0354acb402581aa0092333c0d50ccd0a4e06a829299530354a7d4ca581aa498a651c0d52bbd328606a95f899370354ad44c9381aa5682648c0d5294d323e06a9572990f0354abc4c8181aa429a63fc0d525e117f606a85fc98fb0354a4e4c7781aa386a1e5c0d5079531ce06a94fe98e30354a854c6f81aa524a636c0d526a131ae06a91668b9b03542e6495d81aa257262bc0d52285314e06a92cc989f035489f4c3d81aa48f261cc0d5246530d606a8ffa985b03548e84c2b81aa45a2613c0d52069038606a80e0806f035401b4c2381aa3f0260ec65b052e30724e8c61d0bae274260fc65b24b60a5c34f869723ca) (ReplayFast.packedGroup 6 0x294c4c08d5b1b5f1a5cac34da7889a24c269cc63f0c82174426b44bbac3a0144102425da3b2097406684ba8cdf34e4321863f004219ba023d1db0e0900f601e80469b4b1e646e64d359a6a0e6a6cec1710c7d10de2968436981b2aa46064589a78e55a42c44d85806e13541a14d6dab4a135c38580dd24110bde17b82ef0c7d358e35586a917e93586342900885f319ac3608e8105f21c1a6adc65b2b1219e4aaa80350595260632d89809aab0c841d98dc29a6f07ec0ce4c6783f6268a58bc6470dd5245e58b891718cd096ea1f825a987734dc4fa4c0d97c6192c5654bd18dbe1b8460643f184aa2f42186c3991aa60fc2183cc3b061a052c1834d53873207b41cf492ba522466431e4097812e052c1b64491892224ac62e4d5199e23adc0aa8dfa9a8f4b2c687ce770cf11ace9488d0f006a1aca4abc9571a8714b42c4452b82fa166c29584d50b19350606f93c89a7b4cac8904d0d8bee17d47994b1796c22e3c1d98b168d67174468644b58d661bdc25a88749a771b7ca57443789aa10da69cd61b058931ae6358f5e9a6f07ec5c64d178d3a05ac6114d0f88d64cb494880df04593436a8c863c831700cc2cc84d5031512ee23884ba993b1b843718b56989714243204ba7974e162225cc2cb1fd212e23f0c7e11c8d30be7248f5d06723ca25cece0d173a345a264c4c9185d2eee7a1826d19391bfe2b68d0c892b3b242408ec289231bfc0aa8dae891f12445dd849b091e125467b4c439a6e31e261dcc3b188637f224bcc4b04d63132248cbbb092e12442448d12892f33f424b8f9485e70bcc83447858f0a105a63ace671cb231d25ddcbbb1a1e122c2468d169a1f343c2498fae925724ac63c48d98cb257b446c879e8bb7196459044c9899209b42ed4d379cd6123472d4ce399c63df269ad33506c9117622e8cc49a67400c965927899f333e465d4d2fa02a44aa3bdc77b292a34ba09bc5b3026d34c679581531c6934b669685f70bf23dca696cf250bea3cc2666cf791ed213846c4487b90f633042fa8ccc9a533cec79c84751e8133e679284811e5104de09b8f7a996351d42564bbb9f2e3e4424c8cf8916f22dc7b78cb104e23bca45bcf1d116e3b72497cbbb04e224ba5ddcde3029638ea22ed30108b921ee2fb887a8cc7032c06d8206826f04dc5dd42438486198a671cec119d52ea66948ba90932122c6714ba999d612347b4492d975234b2268c4d1125a39b46734d2f8abe2fc2696cceb1ef212047b8492d925a11d46714d2b81be42f2694cf7919ce124c7b3477f8efe0a025d6cbad17b1349e2c9859713d52fe62b08bf8936f349c2cb8593136d349e59f8595136534965a185971375066e37490fd05fe066a691c5950b2627625bec6a90d562df2338c4e30ce21f42146c6cd10a2214c414828c9a4304a421c89309a3f166492e4d1d8f4a342e11b93f08337066c11982b299d304ac19a827702c1330e04080491a8a533a65ec12f025a3292651c13b1c9d228e23d8cea82e7050c0a2811f02e520864f881fb171104d6364813481ef03dc41045558d6215522c7c0e50b1d05b6341816c831307b40c44767874a1d9a425c10911451c56044884a80fb1ac403e445f8dc6117a123c2470c7d03461b880d084d31b8c13446e580c21c520e8c62b03a102762cb809c8173024c05c416d8dca05b2060c6ad0181000e0ea800283ff03cc0ff400783b6001a650c08f19410a4e84182929923587c6514c73a932324261ec1e318792e760a58e6e882b05148bd81e5082927b64f68597173931b635586ad160931ae723815319c130b661687049837112c2f84be18c2a4e3c30995d1251d176e6a895e90bb639d25e2c0c92a8528be5e28a2d0c3a28ba5e2c62b0c4a2d8a209c37908252efe4d6859715f12ef6a158a4689e713f4279446588ca16d24d7c9af0b2e2bea5d7c59713e52eb62c98c0296632cc41624bab81f60b2212dc25b251105960b2939e93ab27542cb8b9e8487090c7028cf3091633fa5d4d51b19ce121c7b54ba59eda121c6744ba1a97e0fca4f6c9ed0b26276a5cec59517a12e6e35386f695e31e8c3d7902c928b31ec51044ad895a19e22f4c5e915e119be33784d68cd3036c4a243e587ca19a499149ff889227fa5cbc52d0b0d10a636f842887ff0ffc37749ff8b8611444ff444f8c4a2e7212fc5c70d8a23dc7d185c32b4d044e972811281b34cd406c402f84be4a64017426384c6543c2274b6f819642625b6d1090f3d2dae0fd89f2966f2e643258a9a95e314c4351425f84be2bc451e8625176d2cc68ce82c895eb104480a912b0d01088634f822095e75574aa985f0844308842f6445d92c205ec22e80f085cf0b9c8344af18c5e188c533425f805e026436288f71f46170c02d85c728ee097c4ff435da4d6216c3eb88510f720ed41ae937921f52bbe1da86f895d311146394adf82e219e2569ca5d0c4a3022550d2e525be0b12539ca7315a500be0178815154229923e1c7c318012b4e5388625183529ce30e862b14e52a863128c0e953b135c01a829c845b08b4320466d8a3e44ac085841884b714942cc818b02321632017ca9d1866096c362802f297e02643368659184e19ea017cefd27d20f2419186c50a361474426802f030206aa54ec25b15331b143cf865912ca25847eb4a97819252c2233c3a908cd2a5632c896094ef)) (q (ReplayFast.packedGroup 6 0x43a4355855b0a821a842c48b4c85f3011c017864705f257dc1ea84e5087a509c5d793bd076a0a0c1f6864d2c1113962cb898a87ab191cafb802f27260a344d28439025224c45ac83d48643191cafb8165075e011c19081f98d8607e2190c02f0c8e57ec19086e3067e165c4c3433fabf64e4c55990ea8643266cacd8a8a85f3276c0b2804714461b8c017878f0c8e4e4c146938921d610e42ad86ab21f22df45198b7e83f3490c4c0404783f2589417c81f90c56139438481650c5608dcafb83210cea011c56a858906360cfc57e46038ad23fa2272c2f903f218ac2728709160113960fc82f90c56438c9c9885106421e9468581f90caa277a1e0c6ad0c5642b468542f993b607e652382f9013218740fc85d714cd07e60b2864705f218744ca8a372856286c53588ad116207e217cc64724ae180ca3082f90b2e26244cb867513160ecc4c9813b1b910be63239393051a269421c812905f20f04370893114b50be609495fb02ca28844fe89310cea0be42728a1e8c0705943018a128d0b3304ac3460382ca26342cb86472bf60f0450086e30cea288a272c1292bf643a437186e114f619d44d741fd8cb6294c33c84c509c907e636f8603076e3efc0fc81fd1136219416b84fd1b450a3614686850d064bea4efc67515a926be4988b50933f57ec4cf475193f22fe43a88b648183158406049a59f6a1a0c347906092af166c4ab418b8a4a062a037c06f20cd26661d68cd2833f16540cf44f385c613ca4c8c0f51b7d1a366fd868c8aa7154c0c4436f8b32322c94442e785ce0dba20dc3ab04060de420d416582ca0f6652995890cb60c3c18583130cf232dc1ec87070f161a6c61585b1204e356a384c23728ad0cf618c831b14210c8652489af067909466af85d682cb22440b287090c56495c1288a0b177a495c4d2862b0c3a00bc4b0864d0cb20c82384c89124ae29941288165005e0c3c30485b92b82373a1eaca5921d5059612883a9241a0f54a13899104a20c3c3049297050609e40b286470e1257dc4cc4165949e277c5a38bd5046e05924c8c3d512bb495c60943d587aa54241284675852e58746b684bb003a0084498888d0d3e19d493d488d80ca201c26b43d5a1c621443dc825124ae1b2430485b9050625741bc8a27111a09e45078647132219541ea8842911b27c487188510f4a22345ad4a27851e289a4aeccc501e2405407d895c944f0f249f49123202a30f2507d3932bee2ef24c8ca27132249245224a0b952a29ca4d2c30f252d0c865178a4b143e191cb054251a4ae094419089a5181a00bcafd95f7141d05b60b68d6121d52696190825124ae22440179465134a2a944edc6472bed0c8692b83211825176e80185da8643224492b8251157e00bc87188510f4a1b7c70083210c96276c1198a0982560cd2128c25111b219643cf8c33016e5704256938f21f126be35690ac8e1b1c341584251a4ae09445398891135e28245de86df14ca1874a298a1e9413282430e8a0a935f1b7c92b862b0c4a50a45638bdf0c961c4481b8dfc84a3495c12889af14ca519450349af941e57ec53849a5977a3322128d25704a2303458f8db9046e435460b4251a4ae37fc4d2903104a1269687188510f4a16744d78afb134a424c53e4db9963636e45654dffa1c621443d28dfe9c0350a441d4afb8c9651b457d4dff949257da128ce8d04a126be87188510f4a4e4c4d79093281d2a1e53e8811150d37f63158625158e51b458c44138756104a524cd0b06790c861908a489bf7024404a858a9bef32e473d868098ef08e45054b9798ee2e5a426c323109a0e6a052c0eb0149089e2e28226957b1b8455e42278c86089cac54def9ada17c26f6ca250c7937ae06f906a997b1a7465e95ee94c73bf49f492e514c525be2ce801d025e25ba531d3ad06c9266653188691331379e3c491229bb707cc9a943d5825626ca199c3d50d860cca570cae115aa4ef45804c7d853631f26e7d18b0fed3736a36905f0e9536e6856946c848f0a5c1234daf8dda0b326b6d61d00aa0812692c1ef01c12d0e1199456940b165c9f649eda5ca52d23c7c59713190cf6323864914f10c86323864914090946871884f0d4e1b7c19090eb1686094453e864b15f509461de8250864327b46928845135d0946871884f0f5e21443dc83ed1f0e13f43538811064254ec19e828304a21e7c3c7864b17bd2d0e5a1864b150d332635386df21c643ac4288a492832191c5024a499412192c524427b929e40946e341c5838a09ec1378cc899b3588c5a040b78cb21e7c05b95ec8cc336e456144658cc211924e8c3e713a133062e8865b1ada479260ed291265a19024c7c8e5198209ac66c46738ce6263a335d5b70cd5249614b8daf183919d649281868cd725ec320461ba6c6003a232c6c11c861c1c30881f508c90be62e586c10cd60be42018fe90c350f5e1eb86749b931ab419092f496ab094c5aa4dc3a2f605140f29122808f1a7c34d80470522561a5fdc56113c10d6e1ad865b07ae0f6458ec9d324991ade35b8b090d6a2c7235bc6b70d722fea2e4c5c904c936e62b08aaa9b633a8c718814f196908a613295c10452561a41cc10b0a3d162636085cb1d0220e420142698b2a09a2231d4f308c50bde34b869905ee1622023c65b008e492a21bc437006d2c9e37086e3164d36ae6d58e609ab7) (ReplayFast.packedGroup 6 0x5624928810b09fe092c17295870d2e30b492542e585ca315c2d88bc30f16166c1f192c7008d092e529925109fe5624085865b059634e401a80211a020b9462b829d04960f8c02383a70e7d1d7e3af8c308efb08e48ef432d865a4042275c5cb0c7e0ad412240e981d21df226cc4eb09b241322a5c143028a00740648ff084d722b4472899704d6263c2a58c64932f32b42a58c6291cb239413b82711eed0ff60ac83fd1237054c6d045bd98b2317c48d85bd02ae318248dcc5f188a3122456c8ad0a96389448d8c688433086445b4993a24e28ea229c143297a0074019845293173ae42438c948f374cac89541c983961e6c0e44987911225bc4c3814d02b231a41398c64930f24bc663827319b925be5ce814d02b231e2163d5c126c60b1a4b3cf3519de09d47c1495d943604ec5284913a6d21502485c0cb23b923766118540915b263c77748ab9b8a32640a58e18913711bc23680cd1b6521b6856833489f33c9427c8f2c90d300bc1f6486588ae027c6c64859889632f42f54399a5ca54ac1cc48158d3a4e5c61147a197562cc23cdc1e3268515fe2bf85b486670eac199479998e217a2152c2a51e951bf60fd89e0831714942cc85c5142a062c37e8c708f1f1afc228853108921e822edc6c50bb51d9653186c512251d46362879f1fae25923a7c3a906651d0e0008799054e37a2217c133085d034619183c901a24fa2398c59d025e22acaf74709825e1134af746f78b96221c7f48b208dc753e4a52468d825e369a307d3351bb6183a21bc931025e04b4380843688a7114c2a0466f8646494a307c5990c1d199e19183df24a518c6361886d1301179669385e48c1f14945d345fda84a011a2f2cd23179d176ea008117242d12e62ed95ec88ef02ac4b7441b82e22c72209cae91925100e2cd922b0d190f9e01a93a4828f051c2fe43d58b3a05f43a1812f115624c21bbc5d506ee0ee64b382f886ef01f436485d50b3a059417c92f9061e3a34209841b1a5625840129534867f175417cc24502c90ade6bb85fb1b21096e7c085fb1e6d05a6b0095c10c1d051e14d8c7281c30de4078407d8baa011c11780e1028e05a404c861d15f24fc43d18c7b06322f642eb8b7517ba0edc03e8bc682d3011c117945715f1051e07081690c3a18ac0238147149505a60b481fd8d5a11dc023416981c22be20a3c79f2bda19641228631249a119c010942505950386023822f01c2165c5df8bfb18f5038607080470c8e08bc92c94610132175c4bb95ed24b2156c36f879b10921bac41687ad065e0cd434881290bca10e47db9289265e12e2070c047045e191c40a946081831e6c5894047a4ae011c5eb80c124ae011ca1480e1005e0be435590eb0dc6051c361886d16b5051e92b8047018250a4070802f05f21aac19f90ea81c3011c92b825b05f20adc07086e11801038692b804718da50a406087111092491c81b87fd1622156c6d483190252051c609865b03fa03840b442b7a4ae05940238c6d2852030436482b706ee08244108c24867f1b7c023895c856f1c449239037285a2c4212dc16524ae011c5c441f980fa1e8a0a3c6df27160edc03e886081c31a746f640c18182192c07081f924ae051a0fcd25702ca011c01783231712438c42d87d709ca011c92b8abe81c3495c02380c102ca00bc5c4825b03f20be435586cd10a21ee45ad82b70d8605941f280e124961a141d8956685f3011c92b8bec83f3495c0b28047018200bc5c4825b075e07e4606425ba1c6096c4f842b78d561d42146c4c50506190a060c0c10c96011c92b828d0cea2afa146d257008e31b44f8828d10a2216c3d287b90fae2c446d48b5b07664ec4979428da8961b3a03ecfc90f5e01f212dcb5b0477214442d87a50f721f5c33840ef909e216c7e487d727ca1bda060c16524ae011c4e28b7b01821d3a023c047005e0be4afd80ef0cea2a92077c16505f2011c077802f04b62f74afb823b0dc610f45de828d27120cfc4d284390ab61664094854117b22894201423b99b208ec1468d211349096e871939310a2216c4e18cd90f4a1ee43eb867113b103be077816505f2011c1dc825b0b322f745a086c307ca28cc925868507620a0c8dd87bb10a64f5c5ec425b808e05941ea825b0d860f946af865b0dde492c342870507ce0adc80c866684b7011c17c8b4101c3242c361802f24ae0f9432d924b08560ec41f38c4f01c219f407f8a77058e096c141855b20790f5617c8bdc87730ebc0fc8aa8867f4e241468cdb134908ee4db83d50dc22cfa0a3c6750cdd03be17c833f0c921ba4023802f02ca1c240fd80ef0e26158459e40efa1c6216438f88510f4a1d9435381fb028e440c1dc812b19d20cd40b081a3047603bc3984709964a04ac879433f8c92011c0178165067e19d44cf466f94be30322c4c287173d13969299405252d0cfe871885b0fae21443d289c1136643eca9493bd0caa436407990b88643027c46e42f98642011c52f82f886430be41908047005e57ec2cb8ead13450c8617c8047005e191c33a828d0872269409489312bf64e4c55e833e85f3191cafb8bbd05f2191c1908047005e0a344d28439025224c427286e3087a43ac9c486ab0ab615142a086ed0d3a28cc33789e517d20a0c43444e5805e0a3421c89a5025224c4afb83d50dc228a21eac9a502520a3421c90eb2712))) (q (q (ReplayFast.packedGroup 6 0x3ca406687431e5e122c4198f228e8704247948f2508fe3cba397c2a30e3718e478a4109820a32ec08486579d4e194e06485708c7b0f140aa91151bb915c61e281550ae118ee1e28571a2523772284ce85266a38d2283c37709d300bcafd438385f61edc1c14495abee28aa214c02f1f0d10862c88fdc87971eb450442a985525172176c2ed04550f0e17d8283118103fe18783a902f6258428283cb01fe1f2a147c28f05910e660c18d8486ff0b444c843618c961c4219ec8ad0f3d09ae13588b68533108426e82af0e5e028a0eec13b03b907be239889b20ea11b473b8033028631d20eec47303ba226c83a846d1cee00cc0a18c4283bb398c0e190e52b723b0c70381551a09025e04b87431b49074e00f91f482ff12540bf848708fe32620bfcebf0932325a0bac5690b65013eb088771048a05940bf8efd05324fa41d183c9009e18e40e9832301a6309c0c082e1268a2244b088771048a0a6c06883f50d8e07740ba821b1e25077677b86ef0afa4eb42088e9b09ae04cc19e41d38cfa320420b417586fe0cdc0ba81c585c613f489786f32a7905d6171837f066e1bbc2be93ad1c5e07741e187cd0f9e05d427d8fe91e0d05d617183230ca20d840ba417f91223bf402786390c7658443b8824505c20a6c1e483a3064603441fa833709d24e8c283850909a605943b286c70822086c7898f0506fe0b8c0ba883f0f920f0c2b881d31d4105d617186530ca21bcc2f98f07073217ec76f404f8646034c9f483c9009e05d40bf865d02e2309c32b417f87463bf414d83232bda0e641e4871b0c7a1a5c214404f87463bf414d83232bda0e641e4817f0d2e10a4027417f874618f4921865d07463bf419195ed2c221dc412282e105320a0c06993e9079203443c5817110be07bc20b82fb038a423481181650d8e091410d8a691d4235ac6eb819902fd07161d18efd27d20c8c069817103de0a6c1cc877105c25844068824502ca086c3638f11038a29a23c5c313082e04243404771ac22545c1e480b88e370f241d183231a691b1e50686c68e1349b42b346c794de08cc564467f8dd6505c875467187ce135a330c0291bdd0cce1b8833288530e8c21446358c4a515a304c22f24ad15de1d59522893b21441178d9a88530c8c4f6884c83a30ed40e8861d0e264ef4afd83ed1f0e1c7407981d505ba220a111c3a3052e0c3c30487df0ffe4d741f38053044640ac1a1880726810ebe017946486cb172caf69003274d0a4e3eb87ad0f8219c20d7d0d9167505fe4f789a713ba08cc7e940b9812a06bc9dc80b909ae033406e8ade817306bc34093b9099e02541b293450b0a15f42bb817f11ee170c02d8ca920ee1964aac879f286a4f6c05c417f8aee08bc1b2857d0b0a133c9a282fb277206bc04a942502fe31bc9ed82931d1a329401b85eb24da1a8c10f88fb183a18fc326843924de18d429f83af0ab61a9449686d306ea12744fa8c1917b610a4561449d805e1b3c9d5885110ae1a4434787910fda198424e8ac10bde2aaa24ec64b2b321c6c15989e1093a27ca330cbd90bde2f1a24ac495193d0ebe1d7812b139918d60948539090a0ebe6208059066a1eb459b86ea82ff15dca1283650afa161426781af012a198433c850b0c6a17ac936867f1fde0ebc45491f32402309c914817f026237021d7cfef220a0afc81d9551075e463c37d94e30d7e1b4c9558dc08cc30d942be86ee8aef06bc2f686350cf10b9e34b869f05ce55b21b2c36526a509d66708f2104ea3d8a1b2c7c50aee495c0d784cf0cf21bbc31a82bf0c721e7c971866103e61c248f9836512461a8c363926d05851c262bb9257035e441437782bf211e198237bcc6f0741198628484cf0b7506be2e2926d035d13fe964867a884f1abc4e941afa3ce495c27f93250cc2171404a890b0a4a16649a981af043a272c9b6878f0acd06be92b866109fe479c99285c5035e14949a9867f0d7e133c37d856706dd06be8f3842709fe171492b93250a4a19849a9867f2022355c28f81050b3244ac26792ab0d8e1bbc0d785390da637020d7d289035e0dba33fc6a3200a048c65746618cc2133c90946618b8a49b4a5f4611947228c41da8a74899f1e2c32d850923ce19e433d93250b623242201d12307521e821c8d21b0d010cf66e981491c5109668969023219d08965b58b8a835717543648433013200bc31485cb0f3e57b432c85d704b225943088225085a06ac50a833d05be0e9c1c883d4867b14943848413006e100c253812d1485096621980990bae00bc12c862b0d321a6c35284cf02521984035833d260d1986219802f016d133e219802f016e1a64a7195ef0cb257b43cf84d31066570430a404b8096408c34044b9846e280a219d483099e1b1432c95ed097210cc26a95090ded12e636285cb02d612e4453860f942a239225cd5090d8a12e2267c5cb02d6175c26783770f3e0a0c32c859d0d922364ae089650c2a1dc45f080b70d3219fc346806b0c1e4b541bd83eb1efa580c2538ccd15c1133e2ad95ed0f3e262c2e6822500ce259212cc59d0ab61b2404c84cf0f3e57b432c8283131617343f88225286a25945f086990cfe0bec12c866093171674097899d25121a640d548e583561b1405b48adaa92091239fc15102a6327a2a7d483043e0a74964854e85cb262c23c8493192d092e32d8d5f14a6) (ReplayFast.packedGroup 6 0x3dc65d40159ae2138402280130036013476a8f2f0bba005c78b8dc71c1608f439980152b01005e270804500123a9c00880170fba110a00bc4e101d6201428a401189e213bc7988c7f1e59002600180091976004471a8149225a3772009c0031fe1004699a80091976000c0088ddd02ae3cac8f490851e463a146ee81912226004c23984b7095e3ca427c80f500be42346b8401380060202008c0091976000c420400983ee01b40aa815b078a3774795811700123cb400980110286050499a85db01ba3a148d395b708de3c8c79384ab0ada13d47944011802601b40fb815b1e56002479681551bba0f1408b80ed1e4a010c742808f002214e49a98f23098e00fc20f8131026601446b8819305320e2c2708f2705963ca2008c1f11c6e045c03685391e46131c0a1836b066e43dc1b381770d4a3c9401f818f03e23c8406e80db1d0a13e479681d501da01740fb8537002235c40e3802705320eb40528a9d1e4d00460c781f11e42036c79281d501da017403681bf002215340528063083e00fc0f88f2101ba02240ea80ed00ba01b410f80e708b6005c393807719aa0ae43c34017843e3b541088035083e3c8404481f718521f6c00b8441022a17642ee84d725ae17fc7938f1708322e1a073d0b50fca0b5496b8f1680233c9420f803f1e420754076805d00da473400887e30fd6018c3ed872d043e110403b82371da9023e03681f70ae1010e03681f7266a0f12009c06d03ee056c79580091e5a05546ee83c501da1a8434d869f002635c401d80e7066e0d6419183251e4214e479180e900863c9427c8669099a00ec79681d501da064c14c8f2702c63c8401d8f2d00ba023c07e80a59e2a0b6c05240fd810e0a7431c829f1e62028417187188087045c0a09335019e3a140c982991e4e10b4adb85ab0c263b5431c80431e2903a629c8f23007601b423984c7091a400c79491b7266a3c9c0998e85031e0a62073c06d03ee05546ee90e50789023e07380279d0a3c8401d80871e5a017414c91cd1e4e42d484587e51e2a0b8c31c8f30802701b40fb815b1e5600240aa8ddd078a03b402e8027011e4392008cf2501123c5416d90952116436c0098011216a1e341448459053e33e48ac84c6811f07ac742808903e23c8406d8051011e3cb40ea8117066e0c8c1928c71026210740c789570a72018c78a82db070202945a4856d1e4e10b479284f9098e4b9a052c381011216841c0808902de076484e85a480c73c8414e829f05720af478b8cd503fd017e270803da9c246e2013c3c5023e0502001c0030206042434040038006042406280cd0196009c7538c531b6e4482013c1f700133a9c31e8cba800704247948f2d09de1d0c0018f25004e35c402f8ea70202041c65d8f17007600f479384db0012029417e92a2807b040465d81071e2e00f40848f2909de1d0c07180630a2a200c85b872f10b9018e0838f17020232ec043806302123ca4277874301c6032427086391e463c5416880e921461e3439e931903b638d47698e8481d30a8c168806305164ac41088ed5195e03dc07481db03be3a1408e8e3481ef1ca42a4405f810e018c0848f290e86264401e81091e5213bc3a180f71976040c78b82d505a23c8478a805f100a200c85a87f30c723c9c21184db2b1e0abc26585511d0a15a471a83950319017e3a1810900be3ca207bc06d03ee194a073c5391e4500f6798803d1e2e040c65d81070cad00f6043806302123ca4277874301c60b5c07b8801104e1f1c0ef8508804f000c7928f2d004e3c9c07c8cbb02123ca479680e7007a3c8a073c4d910061fcc319403d9e4e023407d8ea701fa3c5c03181091e521d0c01e837f1e2900f602a80fd01f2042479480e7007a0af4a8b9354807b32ec66a803d1da9039e396880901cd009e0848f2909de1d0c07180270a31039e3a181091e5213bc02fc0e30a31009e07d80f900c6042479484ef01c6200402f80fd0311000e7968003004e3c9c0738cbb020606260c48f1681cf009c79381891e2e041c75380e702aa37720c4c2d705a21c6c79840e780da0324107402782123ca427780c9004e201440187290fe642dc0c48f1701fa041c0818d711d4e136c073863a841f44a41e241898e86042479482d505a23c8478a820f1ae206247918549084a32ea0c4d34d237215a42b6818f03123a122a4c64500d1083e07c80fb19763a9c0aa83c5237e3772013c74302123ca4071851509b635c407e8d5d1e2d000e0848f291e5a13bc0018d7101f203f407d8f17004e32ec02e81091e5213bc071880100bf1f1c26683c4804f1d0c0848d5d1e51000e0848f291e5a13bc3a180e3019a021c0018e3500be077c41387451002209428a84e109b63c8c7938fe90ad2169c2a488331e55000e0848f291e5a13bc07180cd019603140018ea70202083c65d8f1700ba009c3e384cda66a3a12013c03b0e86038c392864500ed002665d803b00ba3c5c04381091e5213bc3a180e30196136c052851525460a7c151880119aa3c543e38027258e3a141ca8f208007021c0848f291e5a13bc3b287d90006002436d8f2709b6133236dc05d1976400cadb84af0a963cbc36d802f12d91d963a181091e52038c06688010a2a138426d8f231e4e20cc8018f2b0952056c65d474382123ca406684730e863cac244847d1e4646cc79247438212)) (q (ReplayFast.packedGroup 6 0x46c5af8b35145618bc0b986d110a21e9408e85c324ae08bc0c486c5065e0c5c307418982362d7c59a8a2b0c5e05cc08e8ad90d5a1b2c42887a50229046e08d811c82e704740b9811b16bd05ce59a855d1695031e42880c71e3105be11b82ff06d21dfa08eca2b023a2b6459a8b5b02ee2d0208ec17302de2d7c59a8b5b168210ec3238a2b0c5a08dc2f3882f10621fbc3c1818916ba0474829855b00ea127c0c6c457169504765a0864708762d8431682370bce20b436f8b291092047466c4189a2ea156c03a828127aa128a0b9c16f16be2cd45ad8b410876191c487817303120ccc5948a2b023b18b411b85e710621e0c03a828105fe167408e4189966a2d6c5a08ad9145605de21d86470c5a08dc7d28d0a82e726e459a8b5b168210ec3238a2b0c5a08dc2f383cb106105be5a08b5b0c8e125209cc13916be189456c82530be60dd4a2b8003046e17245ad413996be189456c813916862a1209ccb5f15b2094c356862525d252ac1d880e0822f17cc56c8b5d02de2d6c5a5813b1456094c31081730272045c4b08dc328c638fa0b9cb4b16ba2b6459a845703b905be5ae8ad900de2cd46998b4b08ae28acb02843e827f19644b5893f0cf504e60378b5b0aca28ac56c917520ce2d7435d82530c42245c1f58f370cbe394a08ecfdd1509046e050806f16ba28ac5a58b3515e6351c70e4117950a2ec468541158c124fc2087c3750005042615b8d98820f3b0c75e847b193d03f6a27813913dd03de11c922481eb159407a94832a1225cc5618859182208e4a2a922516bd03d62b28c050aca03d407e944f01ed03f60fb8c3b05c254d207bc6e10e2240dc433876913ea04ac134819d21262d7c0b183a528de2c5207ac56501ea30eca278c05171a27d456186e102560aa207ac3cf0aca513c64e8711206e2b0c07e8c1525320b8435b80f701ea148c5af831b0e46304207ece812aea1b041eb8465041616d434e93210ce503d62b280f5161103de4f79093161d03d62b2895121264fcc4f3885917ed03c632c836481db013c1bb40eb838645ec20b40e98692050a073c8db192d03969f58678815f165c1b040a5aa7e495a051c4ff2b150286aac9308811f2a2456783b5152501dea058a7104662b2a034d0e5297a05ca031d5c1009e3f5a02fc5c500ca08fc120962109aa00da028c051023206b4098405d84a6000a021cdd71bca09b462d4041aa72554462b403f8b462e0a01ec4b123cd00ae1da8868804f02e4a8b40258b36497200dc7e71919005eaf38f62802726a42d9401189da138423a8016801315a47f0400786322bc46d4400380123a9c0098cbb003600446b880131976039402e8087000e3ca40048ea700060094103916f039a079c0f28f2d1e4238d40138473095612c479284f91e46154420f8459216a1f9417182d51e6219dc78b402780123a9c00180071e520094a5f8206804b001c794801319763cbc0128493090e3c8cae88f24804b00940048ea7000e3ca401385b71e623cbc04c80111ae2004c65d80e500ba021c0038f2900123a9c30a8d2d148222742048f2109e63cb4425830b1871009e0038f2900123a9c282912a804b00446b88013197600ec0038f2900123a9c0018473095612c479780990a36009c33b80251e2e227479082d51e8e0a7c15182a71e2a22b476a40279e463c947978473031e00446b88013197600ec07280091d4e3cc469684fb09ee1f8c3f487eb216e208c39680a10a9201a414f8f17129647ec4568f2105b61942009c0071e52486c0048ea7002643d46ee40158262046c29e40139e56001c7948fe300123a9c094814d1c6a21bc7fa401180123a9c89c80091d4e000c103908d1976002475381e51c6a052c0084007800e42340048ea70006004c10381e51c6a079c10480071976052c6ee80f120f9004e003800922723a9a008c0af1bb9001e00880071c6a00547918cbb1a62052c29c8ddc8023005479180030555001e01380130086001c2898cf900123a9c8878ddd1ae24cd4742819503ca05040158011008205140018f2f005e00fc793803d1a5a185494e8bc08027002475381e502820074009404388e6001c0048ea7221e37746b893351d0a065401381e5028200ac0088041028a000c797802f007e3c9c01e8d2d0c2a305490f86e2807f136c00b400780123a9c8878ddd1ae24cd4742819503ca050408780151e46001c25384a9007e3caa003d1bd20063cb40038f26807f056465d403d85d6142c8b140278006005479182ab1976009c24c8f2e804f009c0c78d710006005479182ab197600ec78b803d1daa33543bc91011b6900f6013818f1ae2000c00a8f23055632ec01d8f1701d6016c2a48727216e163c0508f15053e4422013cf2f0006005479182ab19763c5c6b880091d4e12642a4872d101245bc79684ef1ab9006e7958d3102b2443c6ee401781d65384051401580060054239848d010232ea00acd7109c200247538015002e009c067840900364d0a013c0091d4e004427080eb004e0a7ca709222804f0024753801109c203ac013818f0079009e0048ea7002213840758517100642dc8dc80091d4e47842078cbb227a52240f28e851a6206549058ddc80373c840488093199e3a1478a8381120d005e00a8cbb1e2e35c400b84e10e661fd4402885d0c9e0a8c7988f150c7204fc79340179e2e) (q (ReplayFast.packedGroup 6 0x2244000905300aa02b406c812b003645d40378a1f147a0d249cd40d9a0a60004448821100aa02b409d812b1b5902b6a5e81430386036443f854080ab0844448800120a604a487281d30266211c0f7822b027638b402a8a3d22ea02b202ac1d3108e439409d8e2d026607bc8bb805521ca04ec0e9917704ca38ec099812903f217e42fb8e5f12f639c2115d05300020844872889103a604cc0f7812913fa287449083350f5220b41389177143e08ac21c8d4908d244b2138d0531122000410890e503a604cc42381ef124227f46a28f4320fa35a404f8a1683df04a48ba806f147a11b465081ef142e27f44328a1e83df04ec0f795cb1a950846448899481d7414c0a181c301d603620adcc7902b6387a0fcce6f21ca38320d1c6b50d72287a0a9c469055502b60f7805598ee29b2019d5090489006e1228dad1baa04ec490400194a245d400d90530dba22440568001045e0154129803326ba050c36c886302a616f4199841106b1054e00d9053112202b4000822f00aa094c019935d02861b644318c4d1236378a02ac32515ee2c14323815280670b5c122401b815a000412282d70dba2244056800110c62794095905326ba050c36c85bd08222222000c0ad00aa0c2444886dd20a600cc0008129003627945838bcb17ea36a42cb82370f561da42dc8469155e44b404f95850345006e0008129015a414c00d8af7160a191c11b81538c420f1a00dc00104b2094c36e9053112200040e9826500aa02b4019815306ce006a0a9d58502a6331c0a88c6482a701b413b8153116e10440fc415382a6056c70a84111c65000682986dd11220154056803304e2101c108840d08220b444f18bc90256000404f82cd15590b4611b8621067226ac4eb82530c8e0b4417e8f0e8673188411b812b1bb108464f28b0717962fd409582370002367c6e9809f06722abc1088dca84e3414c36e889100aa02b4019827113ca2fd4095823706990b46310935e84e3414c36e889100aa02b401985bd00da09c4192812b04a6278c9b085b9134109c61a682d1046e084458282531b7a378c0a88da08067431c95590e50286070cae6854b00620074019938d04ca16b426489b5135627944f189e904a608dc1de8ed6815b01bc18440559122414c02a826506ca099a02ac89100aa02b49ef425d8b7a104413840559122097430280552c321a0212ec6dd211a0c24448905304ba0d9e20887f684bb09741b38d4881d7050c075801d2c310d9e01981430b790976099825c86cb007c5b7435982b224ba1a6cdbb1baa05446cf434988da41d4997430997462fbc313889120a601d4184832504a60d24aa980811136152c0f480cb0202099c6948157029a38521a4c12920a60ccc1328031028625ba199ccc702ae053464681c318c90c9609589aa86132e8c03a8bef0c4e224482983090666074c132832519950cce03a862718b90c265d19553010235140f480cb04ce0c24192c25316050c266f08de30912377a17ec15302b2367a138c271116d0b4611b82d085cb121483a848e85c7130c30d42db859a01342c141ef8276115c2af81ef1cbe439470142d7a11a013423342d5885e4042168c23315590b1e2b08ba2857b1f44063427184e20ff415e814d124d09c649c849704ee09c46e542bd87fa39ca00dc01b1c290ae66338a90856f01d452d42af8dd64604154c7ad2c250a7686c80c6851f175453d8921051e0ddc58a8565143645dc589936510621eb419a8129025626b4a71947b10dd0a3e53d8649051e2c5403e9407053306ac589428f8aca540c8334191929a06443e8428d805e1b32145d0370229005600a854485133efc91286eb05f608bc3e0956705890a0682c80fe84db20a411b8c4684d308e43249224820f0b94083423d8d5a523202fd61f00bd08ae324877c84231b64163420f875a11da105c3a707a905ae0b58d9c840f192c50240e9823e03a20ffc5cf0f65075e0eb95e08127024c63e41f980da2eea0f8c3ab0f0901166fd8b968023011400841eba18205ca0efc31918f607e49f841ddaa5e06fa0ecc02f21c507363ea905c830f4d740c341c78f721c3a051c0a324ad06fe2e280652c4232ba0d6d29901ff25840bd85052602242ca5f912b2246196c07f83f2833b0dc43a74197939e19ba050c1970141065635a86272739064e92b854f0455063642c86fa83134a6437d409d80f20a3404e41738cb608ac93c828319be133a09fc3a506120a3a02fc05f0cc104e687c945f1261045e248834d1aa1031e08d8a2b022e04e45af80c7276e2d6a063c0c707822b6209cc117018e04fa08bca2b16ba031c08b8138818f046c4a38b5f02e606245ad80c7005e243c9eb90e316ba175c5b041898236251c5af802f276e306c5ae822f0d5221b20b9c11b121e05cc5ad88590e7505ce08d894716be00bcafd8a85025654244dc411d845e011a08dc11d0c122cd4515811b16be18bc0b9818916ba1aa436588570f02064c0ca811b16be2cd4515862f02e606245ae86a90d96215c41a88510f4a542419786910d1e06344dc811b16be2cd4515862f02e606245ae86a90d96215c3f68b411696566422b84a109be127a0cac11b16be2cd4515862f02e606245ae86a90d9621443d28a85066a065417f8b29025622444dc418d84e2063430041958c5e1aa436588570f02064e03a82808313) (ReplayFast.packedGroup 6 0x347c4404153a8de15e49e941318182223c095927e82130a5c93d92530afa0ec4986864081a3006c48f86df0182034402f893b12c6191c44785970112023404388490dd61ff43b584e71a420682068c0c7076a0304475888e818325c400d948302120304a8480890116031c0689285076a1ee43e983f911620bfc46940d18112022c06888de8213542446388ff0112022c08441258f7249d2084d39f04662292068d349117d03063ab86bb24960304a8480d102121c0c04580891d1618fc044808b0b96174c4b495b71d0e17eca958e828213528c35d86390eaa07d42bf95d481a3030435d950901a218e49fe875504265752068c0c101a2049435d808701164e349fe957d03da0fa476c8d7b068a3d82060d5090182034465f9509011202340458e8905de196c11640d1836206ca060c6bb011a021c0458d7f0e2a03049c687550b0218dc44340c18d76021c046808b1afe1c54aea82ef03da084c32d92088037006c4b8895512920214044808d0116042406880c724ea4e7c3df80c1102e234c2ba819d12e904264aa8131075604242ca888e8263255437789490a4600042ad8089011a16442b988190f8249d406380d1026223d435d94850b3e203a098c97501a223d44a485910002156c04485a3101d006e0a9801b12e10426044808711ea4dcc447401ba48a00042b2801a816725a4043808b0212056c6b78d730c7217d46bc401b91520a0482c801b11e21b5c05989690d661a5c35782670262134c4b48089010e022c084815b1a9a35bc86b86390cda19e200dd05911520004044808701161b4c46c960512d21acc6fb81310212056c6a68d6f0b0a006a084c9690262021c0458d810c7204220adc0870bee17e46c986390ee904c604680871b1635d200dd5dd0616242c00d40b385ea32e409880b282a70214044808712e222a4447815311a6067447a81599276165c9b941538182022404585991d1a4e7c06340c1846622c203dc07d0b3a3f740ac8647000e01f40308a9b08761d8c0d58ac080d3542403e40678d3a14a4292852701b22234107803680c3054c2b0815306ee01a4571807d2922213c3d780c10dd2511c0308ae7018e53dc03d843d02760d045c78b8b049e172c0338ee082b30ddc0348b7481830ddc034807d000e0304a848a8c81830ddc0349491109e1ebc428881302a601f4003864715222b9c09d823d1cf20ec4063876704160a5c2628b810182148ca38415386ee01a45bc40c1874e0e741cf83b1062e4102030c3a7292e0182034c0690127520c03e4069812601a432395f714a1024e0348647018e03040494133abee281a060c56102763552049c07d087a0a62034c07d0b3a0ddc00386c9012618745e380c115aa2a041d6837b00d2328a060d3d7109e1ebc428861d0b821aa403e818f000e0304a848a7881831ee41d98fbb25e645941dd8dc9042e148c3ae81d6812701f40d58bd8800f001c09940618d1a14ac0be8093004731bc1cf4007a812001c0a981ab182d001e28383af0046031c0038061288e008c14f85d50d9208e4afd90d90c521e8c16f8845051d018600380230c9203dc36f945315a1001e011800704d2031a003c0230182519430e8159000e4a240d58bac800f008ca32802f018e0ed414f85d50d9218a416f86a7025253dc1478239000e0c0c9d988710d16077c03082d30112412c2b584fd060253620acc55b06ba031a011c02301830ebc03e402382a6008c035864928ca00bc30e823903562eb4060406b874e1494295817d00d61cc463741538a0e0a7c125413389d201f2098d07b083104661e883d281ff036412440eb9b5622aa074c30f0f42331206cc0350ba60a5403740c5861e100a037c63f0e6a190a02acfb30e7e056a021c0c90196031418989d31b6d006e178867c801f08040074015837a4baa000c8910002006c846955d009a456c037858310c60054a3d853e8037000402190530daa1af436c805501b24d7400d40d98086000436a805520a61af436c806f01b23a3c00dc1430035036682980fe8037006c07586dc80ab074c29d9017108d010e00086d512261a5c2f588628003010c4898259008617c4000905321ca006c61f805504320c3ca194055a0a645d406c40018dba074c099800120a6439400d84110cc64054130917508e209aa021c6dd01d2068c08c90530dba03a409884110036054c226961900aa0dbc772917504ba4aac87284c910d6078402181592b860cca0a9d05301d204c408c81c302a64a3422941c38dba03a40d1c53b23e5054e00d825d0db904c68ba936281d303a436e90530daa51ec35e82f304ce099433181d32b3e105a074c0e90233054caa9405580aa166408c4055a6d21b7400090532b9a006c4ce853f026604c40e990171d1e47cc29f917500aa0994135912d1dca2a5a08cd0010da903ae2de8411130d03a63fb801a81b30b8c0e98264815b52f407486a280ab14347ff401ba0a6000400d855f147a45dc0d1806f112201540568319132a296c5338a65025636a437085230b82465a056c0551122166429290f9251209e421c81290b5204646d4858d0f5213143fe8995140e081c5234055a0a6286a00dc055003609e4094800120a6286c18c8da914b61e8c29187af1016155c82085e10b3e0ec49c68a6a80ab006c1d48211112203ac1089053025625746d6401b8422))))) (q (q (q (ReplayFast.packedGroup 6 0x2cca030c06101122d4c045c65b014502260308089045e495c600408980c243643d190c102e63002011d257045e008c86c406181122dcc3238b27123a0184a2385d721d61aa45c2408980c2022459f95fb2c2a2a0c1179509008d022618d807b0d860f946af924b0d0a0ec453b8283070636da030c02f00c1021e492824a810b4c948f340798f4a0672039c2530c4e347411b827e80e30a8c1538ee680df40a40408101020a3de40248d891ee23514aa98df91ed221540084067999634142fd8d1a80cb16c438540638a06349201bc297073249ea011c1eb0f45006e1d3817d0a56171405282e90045003600d803710a2003414686ab03b2254c00d803710a2003414686a900cd0036037889f00de00dc43988510036018c1fa86c90d5a1b3403283b7277e193400685f30bee01c4ac58fb9021d003601b885100c6006c7e187d30f62003405e80bb0ca220f486482570e560cea038c01b006e21449eb88b480cb006c01b885100de01c44b493d7116a01bc032925723ce077403183f50036092c45f407180de02142eb88be80df00dc428801b00de23d435686cd0c5618bc038897d253224ca038c01b00c600dc42888f50d5a1b34317862b0e9625a42e5806510e61f4c9df80730c9a496c464929911ad01be00d803710a21d2c033c07912d1019601b88510fa61ec400d806300ca019c48c88e1063222843a590df11aa25a2033c03710a21ec400d80630116019c35691651c961b3413982fb2b1222fa033d2750f7a1e540458089273e08bc00d808724ae23e402385df2a12230a032c0c70112022c031801b0d4e0e1c32680370fa64f8c87d403780de00dc00d806700ca199c0ec80c105190196038822f00de019c1029297006e006c023802501560344367855b124a018c1fa802501b20e9414b813105d60c3434f85cd00c9019e0468071045e01bc01b87b90f4a006c042927511c23f0c6d4855b0252495c08a807d00ce538a046c0370f72006c14686ab24ea2422038c037003601c403787a5024a06740464125806e1e9400d80b39f7a0a32038c0710f721e9493a80b280e301c414640b3a7e22382038c7a51f7901be01b87b900360214044808b0166234c003896324ae08bc0378071051a1a1c35286890346062c1c4890c80df00dc00d88d3000e258c92b822f0f4a1e4403789690d524fc414681c280df006c469800712c63e8c03788f681831aac4a940b3816600dc4b1801b27ae06ac4b440b3803602c636481930311023600d807b024900de01b87b924ea018c00d884f1016215c41a88130f4a0fd40428089011a241405888c501660cd419793f102521a44349831711c200bcb0a8909022a171492b9397047e228461186a325661b0c4b48263123215d4486859902724a2417b844b1256156c4819057032a071412d40b38f7249d401b822f24ae045411b88a081631ee43c880870116177c0ac8609022900de40987a50f2202240468087011606840588037045e0cd419781290d2624c405981590562056c49a40b38112023446580c111a100de05881a10036214c40987a50f22021c0459257008e16749e18037033e177c465894311a100de1d38085126205f4295812f025a31bc4578036816306843c88087011601bc92b89630bbe234a037c43900361e943c88085045e183402d8335065e4fc40948317036606c4224844b0386075c46488cd0aba02cc05893f901f616741d383f72972051c2a9806e8167006c017844b011a021c0a98d951b2e36248018f9b01660d4c2f441d78f22056449d41c391ce056446141b380361e94197869127e21e4441480870116177c2f1802f118506c646b81591279068e409879101120234043808b0ae61ba42ca82b110f906861d2924300c6006c42d87d70f4a068411784e5008e1a8418b869f0662091c19341a18f4a06744298813065e4fc4349819f1276006cb0a8647005e22f4477419f8112023449e80c112b10676330822f065e0c5c02fc05f04f9056e374857282b3021c04588ba8263018c1fa82970eee009409840c18b2615ca03cc0850bad018e03c801b010a22c406088b100c601e400d874b12d225d40ec80b681a3006c35686ab11d9018e03c801b00c60764068897480c7018c458807900361d2c46c896881a30b8448f4063923e006c0318159005e056c45a80d124ad056e00d800704f222620acc063123e006c1bb92991169054e04680870116365431c8d8081a30224046808708d222a48ce8d951b12356405c857d07fd03062eb874b12d1018e00d891f00f205943a58969152a1e7c32c85cb048a018c25685ea80f3247c060885101a208bc3d28153009e01e20a9c01b06ee04969f888f8822b49d448840d182ca006a060c0790ee2030402f88511d1a164492b822f10261e94044808d27e223bc9e08572818317142bb8e8d0112021c04586e72a2e3404060806f0afa353a060d51724ae0a6c7478caf23cd01e6063812510a101c63dc92750f4a0454470401b80e2006c48f407180e20344469407180e208bc92b8071047208cc45a407180e20bfc45840718182021c04580710d1e01e449d40c18182223a068c0c1111e03444aa801b123e022404680871292148c0fd819e8263350469c40d181a2056c044808702b1034606881530262347c48c41538262031c47a83a502a649720adc1310182) (ReplayFast.packedGroup 6 0x4fa40b183c902e63a348918c0b0b2229840fb8237025640e419a413b817e013c5ab944f15762984119824d244902fe0af80bf016f01f458681fd016e2b4a05fc15f02762c3c60580bf0752302c4ad8a611a161eb4a2786ef0446327458b8bd2817f04ec55d8b0f289e192453080bf0de200640bb8bd2817f2f4405f415f82be04eca278b0f02e62aec12682ed17a202fc530415f808e08bc5859457253202dc0128623180504ee5f38153004a00042ad89eb161604ac849813b0f561c7c15b815e82d3045402383230cde49ec1ee8186826f0fc412a8649154503d60238c1f048903c619b807d171203c402381150cb6357c60f817b2b121a5caab40f181ea03c4023822f0be629cca2b41358322497a07ac0f5008e04d43cf8659056a19ea09ac047045e0cdc03e80f1026a27e45f180f51596303409b941f0f2504de04f870c826b0cdc0b480f5866e01f460740f181ea0bec33d833700fa03c432c8c0e81eb53a43ea88531f860cdc03e944a81e30cdc03e80f100fa1ab4366885b0fae27c40fd889681e3189453240efa95612d43d8864d038d0236ae0960880b3454c8be4025804a01640788bb680b328f40128027176a1884046805901ea0efa054c6eb0f5a20ec3d88da9076e4a040a4914e811b023437480250152009c5da80ef026a28f43ac823710621eb419a84210e7104d60128027176a0c6c51e86e90eb208dc7a440ef804a009c5da86e914fe0c6c51e84b91e921d62054c08d0b22497437783a70e9902360128027176a28f49b288310f5a08d42c89521066a02340548b230dde0eac39c40a98c4202a2046c025004e2ed49b288310f5a08d419a87970fae18842c88e8d0dde0e9c04689bf015305bc0aa8460811b1644746859703362da203cc0a9015619bc19189cf24f6201c0bc8700804b01e45dc813500f22ed45dc80590166214c01281a30e22191c4e480791772023409b80b310a601640d18711176a191c42d80ef16d20a4c59740ef977201e45da808d026e02cc429805903461c4432386a717d619bc1d880ef16d1068e5dc8bb52c4a28f209bc02500f20a1c4ea8079177201645da80b310a606bc388408d811a068c09b41af8c8e16220d1c591202d04de5dc8079176a02cc42980590e2203d63238b98811b2ee403c8287176a068c07680b310a21e9401784b9011900965dc807903462ed414380f501da2a6c5dc80250ace0b1c1be813681eb2ee40178079176a10cc0d180b310a21e9407a8567133204a415e40f5976a2ee45f58a9f087a03d20d1c0b310a200bc1b48bb480f32ee402c81a30166214c03c808b0df631041b08b9880f32a6c5dc81a3016621443d285c50bda08bc14e81a3177202cc03c885083472ee40458aed0346495c11781af07ea0c6414593f10faa1e8c3d68a9b0f5e216c0d082cf21be28f20d7cbb924ae08bc0d1808b15da1ab4145945710ea06bc0b981a116e20b3c98680a2835f28f446c803c83472ee404586fb15da016492b822f18820a2ca2b8361147a236422741a1aa5e19840df91e6826b2ed40498134833f3bd44718cb4832b047486c408b8cb60bb43b9808a83271b84a5d418b877205cc17683b882ff4d740b2412fa8660a72091c15b0df500f6312862f153d009e013803d0246000420084050dae1a5c37785350bd5019e43d8066808b04bc51e4027804e1afc36a804524ae41cc0bf4027807a0114aa882ed29d6009a01ec03d0002541206bc3eb0172549a01ec681007a035c29a91e681af035c369818b0b8e495c0bfd1e7039e05fa0c5c0d706e63a3402282ed0d02242c5d0812281af011411082ed0d0219ec94e86d70d2e1bbc0c585ed1216048ca8694bf1d1e53b406b934a831718e4a8b4123804e01162e2952f02e617b42f580a50316064c37682bf032a067c04881a1008a14b40918587106e1aec17b80b883431a040d085ec833f06542f68193057e17ac34086ed03160294a97819f03433f844a0419f9bf6350a0cac2c30bda064c15f86810bd605cca8341938dde17ac29a86d502e6540a0c5d25d0b320f320bfd61f0f3105ee33d8707110a1c12016c02d19c105ce94c81ad260211744b0817b0a0a54bc92b82410b8a44ac2e388151bcd05861bc845c82b7542417641598256058205dd3bf26fa13f41db83190fae1eb439083f907f64fc481680f303aa02ea0a9c5650001034601780d0828f343412d41398b9657b432c9175274e335c61940e581ca19ea098d2bb2a1904be075849102fe126423f88db18a9025e04b8a06825b0e9c0be83f70b360ab2092d3b704be02cc42887a50b86495c117961f0d8a08fc40a947d0d4502ce059828d0d521aac01790e305c2013c54c8bfc816700bc3688125292a0a34352924b0762357c35486ab2532175c53b8a551ac62df46db823701660732092c02f0da2438c4bb4115848a011a087c17b190e258207aca7f16720a1c5da83af167502ce81b88530165034633f86830d1e42ea006c00d03a10306006942e817b003437240bb801a3972046c1af221a29fa037c06f113902267b488a31ee100fe01f8b92810f3504480408583f62e02030c04905b5008e4598c068033301c0118019050e22cc6af8c0b24a2294cac48bd31fc20b2c7f48647006a008407a88dd204612fa00cc019295a02145294019925200645d9402387b2021c03082870046)) (q (ReplayFast.packedGroup 6 0x6e51b801b006e022c92b81a114d6286c11788790145006e01b85c50036022c92b85eb14d6281c4ca822f148e10e404e401b806e022c00d403794ca001e0038069006e01ac0234037806e191c01780b310a220a4117836280f724c40064037806e2dd407680072a1201ec063403780fa031c01b80070baa542407a4037806e2f7203ec06b00f701f4023849d016501aea848006806f01ec01b90e30caa0c6c07e910c806f031c03d8007012619bc1d8842907da19343f880372966003201bc3230ff201ac2fe803680f700bc03d4007867e001a071c5870019035e9a9800c800f04cc0038d5f01c5001e06b80c7000e056c03d80b302ce057a071c00700f602cc42d87d7005e057c3dc882901ae196c36183e50c6206ac2929323085608b4aee83b113a256dcac380e30b7e174c21b84391f0a178c5468a81046e0fe489991ba82cf1e942ea831b21b230c407e8c0d087a06ac566415f90a202cc03d415b800e2a42099c07d016621443d28829005e011c11781330c8e0d7a099c07d005e011c11780b310a21e9441480d706be1924ad640d7800e035c374813280d7206c03540d781ae191c0038aa481af01ec0598851005e001c9c9883b02da1b84117800d008e206c562401ba4ae587c06b801b2a99027636f809c82a71a74173413b889232c209bc027181d04d60c7813481ab00c406a41358eb64a52098c2371fc60094316807519690476641856d19e9044e121802481e3056c0c640d3868e0d5a044d129028214a42a140858ff219bc14b8197186a312a039c02517520224037c50105a9008e078802324ae0bb42e291e72a2e029405c9109044e166403795d31d1a41eca86406faa2e02e4a768130804703c4364817306ea171404591e724ae23640d0822f0b9224ac1f580a3017219348e082b500e6008c042806e80e703c4012855b15e601ca04dc0d3013503c603d80c181822e2458880c101e2044ca848abe822700942b18c7b0d5a1b3c42d87d710a21ee43d2946d11d228b4060948301e103be0788b1080ef2c6c03b945681830be41bb9509008e08bc5889457004a18bc017862311b2299a046c60b0119021601280850c46189c5344085a4ae08bc0128c15005e18bc63d8a1e80e7338c5d2848309363392011c99314d253044a2400d801a009c04280231706008c0428a3500460214077802500ea0304572800d06e601cc4788b84810b224404240f389a20092060c00d20b20302077c00d02a603060118b8081531b7c05440238182008c0429483018e0ed4a1c8a5a8183047455a40238046003200cc3b505110036042800d180e056ca8480c1003218c4586401981de003400c8c050d52188c366885110521d8404295092bf62a8a077c085001a3014a84801901de18a40d595fb157103be0608085001a301c602950902b604d45c18b0d156e302405987b510a2216c1d883df0f4a1ee43eb83f92a662d4a060c085001a301c0ad8d5f018203bc2eb8c0881df0304042800d180a542400c862903565164a2b40c1810a00346038c050b3a04d419b86ef074e196ca84801908e6056c2f986230d66030409b89810d2e0decac382831f7222b400188b901de1eec07987631f7610ec59f40f3810a542409a94c881df301400680190c465134060c085001a301c602859d026a1bbc1d386ad02b62e0c5a9831b07663724830814924bd0036079800d053e5534600400d81e6300406080ef026a003404280290b8a53449da837501422b5c514811316aa000a060c0ef018203cc6028135001a2e0c5728a35014220445c240ef81e6553455b40c1876a30143538085018244349de871d045e0f0a060c00d0182300c6028625143203046018c050c4a03cc0428a5d0636534414582830f7653f2060c3b5063603cc602800d0be61e7c14194fd208a1f043dc822f10ee1f4c92b8e39173643eca948b0d09fa075406080ee81e7301403d800d81e604ec08e8135180a00341d78a8e801b3014042813b03560474353815f119e2a0c0068ab882bf30141d7813b8de2057c08e8c05016603cc09d415f8312021209dc8510f4a04d455b8b8316a6548486c831b01f903cea4180848057438c42d87d7109e3f2442887b909c64ef43898e3921f600ac0ed82dd01e613f41f74135826a495c0b9954a826b301408e82f8824b191c36f918105522c5a08ed509010903f642d87d710a21ee4a9490fb186e53f205fc0b310a21e9405bc12b023a0cd2042c9eb017e021409a8c07016e049407e802702561c5c60080c714b60c8c11b83350f561e943b487d307f643f41d88ab5266e17940b18d36826b22cc05b4125816e22cc4f58b0b180e4ea407ec0bf170102de05f8b81180a059c4f5813b004a03f4603808b0cb6300405b80f50c5202cc99180c710a20ec43d287b9026903f6602813b004a059c07e86cf0aba2f9a07ec9eb180a03f492b822f0baa04ec0128851109e216c11d87a510161f5c06393f1065e067458586910d262ad45f381250aba17bc82b8a5b0de652a207ec0fd13d504ee4f584732532006407ec0b7016608ec0b480c6817f02fc09d80fd0166214c4f5818b180e1b7c0af8ab5015e2f3a0afc9eb027603f40b98c010316301c52d812b108504966018125180104ee82c80be81fb04ec605815f16ae0c6c64e80fd0c8e2f4a09dc1730275057e09d89ef017e) (q (ReplayFast.packedGroup 6 0x299209bc16b02c204da0cec4b120ce0004a81419b83023de20b4c1690139065e2c980ee804b11d4012419588fe00920c6c47d0049060e23d802483031204012417f891a00920bec499004905ee243802482e7120c012407580ea00920b5c627004905863168024827f122c012413588f2009208cc4930049043e2af8024821b115c01241078ad241b2006c58b001903fe2c6800c81f7134c00640f983020032078c4d5001903a62be800c81c316bc00640c583060032045c17d0019021e2cd800c810b16640064079826e062a038c02701e1006e2e186c50035019601881d30286370202dc05b00ca35f41508d8280cb01c415240638d7e486c36a404788760092020c107004900fe020803f008d0106020925080bf0b940124041983e017c1f180c901b6033cac4867702f61c2c34d80630742409c020405f80be0f8434b86ae80bf5624529810b196d011e459804680bb0c6c18c807c808f09440c5805f008e043c032805d06ea003c084946d0f5220b49b2808b000d0196128822880bf022c003805f046e030202fc0070c8e09440c5805f0f5220b494f80618c42030202fc0070182342c86c807c80b73b9c6b382a31ddd014e18180c6808708e40844015852e307c3cf818b002a1fe41ee80430fbe08141888c4f25c602140b581710ba2190433584d302fe3cf2021c3a52486307c14b80150ff201e433a832300be0e941ed83dd001e475200acc1f001e53b404380152906467433a4015983e003c6a08297074a04fc102830d0d3e0e4c3219353034219c2007c279001e058417085b302fe05cc1d4830f0dde018401285670ef6030403a8d14801f010c0298291018a0374980830f00ca003c08c83a90dde016c2dc83790029019602d85b90752462c0298291152a0c3c55087f70181016e02180530522031402d80dd26020d6c32d8c8f00c90316980841a80b7014c54a822f052e062c1d486ef0b2205cc00380ef02f2191c1c292250c4201a2029c04307520c3c0b982c9058a014c598813501fd010e021805b061e0ea416480a729ea03a406282c50dde4c040b982230ffe0f9c07f935d20f6174c3c4857b0685016e06580c900860a5c02d83f301c1016e0b9830f07521bbc07c851d0cfa18dc14a80fb0b720434101886302e60c3c1d486ef019203e428e82950cfa18dc07d85b926ba119c31c805b02820c1c07740fb875203ec0538983082e0d3c1a28d170d4503e607c82da817f08dc05f4007800e304209ac0070269023e003808e8317001c60a4189800e1b1a0c3c0070c2105fe003821a82f3001c16c4177800e1dba0b7c0070eb505b60038aea82d3001ca284167800e50c20b2c00712a1057e003898482b7001c5844133800e2d3a096c00717e1046e0038b2c822b001c5c6410f800e2bfa084c007154d03f60038bcc81eb001c5bb40ef800e2f6a076c00713b9036600389f481a3001c4d340c1800e29a205fc00714e902de0038ac28167001c54940b1800e2b3a057c007162902960038be48147001c5b340a1800e2ffa04ec0071831024e0038b4480fb001c56e4077800e271a035c007137901a60038a3080af001c4fd4047800e293201ec007156100de0038a56805f001c4f3402b8c3e0092011c5250019006e19186a2800f001c011803d0d920622003c023008e0eb4017800726020c3c454816502fe036407f87ff0156015c14881f10402043a003c069008e0a7c01780370036001c607895f018e2e243128811277a44345888215005501a6003803d1825011e0348047007a00dc003806b14e601da035c06b00d200bc01b801b000e01f40498b6306360ef43a082f91721024e03e806b1b9a006a03ec069008e00bc01b801b000e2b6c4908b190c4a4432035c069008e00f401780370036001c5658a87158d01a60588022808f008c364803d031200bc05988510f4a04ba01fcd5f147d00f60c5824b2a12008a017d483004700f401781a1008e08bc01f8023016621443d290d9023500fe94c802f80d202cc42887a5005e00f4333803e805f00bc034c0370036001c023822f162218d4607402f805e02cc02788510f4a00fe023822f053900be03480b310a21e94003803f00d600bc0ca8b2a805f02cc42887a5016e02cc42887a5005e00f414f801b000e224c4dd90d9046200aa035c007032a2d9201fc007182601a401e866f07620e9419182970166216c3eb884f1f92001c01b8d6310d210a432687f10ffe0bec1fc8b7b007e04243774069800e03ba01ec115007a006c119806b016621443d283350252171436480692a96011a035d299004500f601b801b00d64a6401e406b808e08bc01b808b26ee21443d2833502521714364954b00d31c249444037806e001c03480c100361b240358165008e0dd43cf88e52b821a3413d406b80d60cf2034c06906461d44035c0370f3e01ac32c86ef261213ac023859b11c901ae15d83ad008d01a601b85cb0d8a1a8c29080b310a2204c0038a15001a5114af68a33098a1f0c2b740378b963e8c3cf80a50142442200dc037132a02fc00d4037806e281c0038a65003602cc42887a524ae291c117864b053a0cd40688129025a535a01bc00714ca006c05988510f4a495c11780290539006e01b801b000e06b45324037806e006c0c5800714ca281c50d899514d61b7c14580af148d00de00d857705f1) (ReplayFast.packedGroup 6 0xf4021804f0232064c642404f9f1a15b4748404382fa04fc08e403d807a05f409f8cfa807b344408c8f92806f04ec4bc817f033900c60d18006804305fc0c08f8a80330084672802100323dc2017c8f1000d00b683a8e77005e3d5a00bc0030be6005c01895b7094e1d242578f5b1eae00b47ae40319ec6093c137827304ea3bdc8ad8f4e805f05fc7ae401982fa3daa00ac027000d003e06389e10d2a2fca003c00724ae08bc03b812d001e005400c87a50539006600780d1002a21cc06383b52722058c034400f801e045401f809d016e006432580ee80331b7c05b801902ce1bac3eb88490f2a0304045930505fe43f4159819901b1006600c80850046006c03880068037024404a4019803203bc32580b6803304b400c9483005e00c400d80ef007e05a40ba800703164a6469986e7021a027c6c74031a906059a00dc5f3007e0064370800710c21bac7e48037014202ec0ad801b0a4200c401f8168806f00fc0b4852300632e54160402f807e001c01e81090162148c2c985a30d6200ba00cc019000e00c401f815f014205a4038852308be015a018c03f014500660038197003204cc35885230b4600be69d82c10c9a131493c40198dc2001c1da8aef02ca02e4038802e800f001c03b80d1011a006403594830062164c0218109006e024a018c0d1011a02942d185230d62003c00c806b290601f436f8031007e001c43086f91016013c04740a5803201aca41807d011a001c07e803d0266164c07b406b803202ca027c5590aaa1bac3d6814d27dd006600a801902ce01f404680d100d61be4027813280d7001c007803f002a006403e80d10dbe01dc0b38849105a218481f8fc9011a01ac2d1936b28b61934262922d03161d640c34019875a005403e808d00ee034436f81970032031a046c08d002a029403b80d101b21a5406340a5aa12023605b808d290601dc0688007047200dc063408d816e034400386df02ce023203ec0070c8e03ba027c167007e05e403b8007009e015c05286470171013e0b3803f02f201dc0038695009e03b40b78647051101de007811480d702841da8132806300c4a8480312906031c06880b7000e08e40078115006f43643d18fc906360ed49c8874102c600dc034c6b12092167c2d180d6806302cc007803f002a05e40b38007006201dc07a811b0c8e2252018c0b3007e00540bc8167000e00c402b80ed02de01ac32380188063059c018803f000e1a540528647017e4892018c0b3007e00540bc816708aa001c05180930c8e2124054882d00fa01a43ac8031031502e637587c10e2240dc0c8914e816702dc06886df016605dc0b3800701b600bc07688490e2221843ca9037207e08e405c832f01d24f2c2d1831f063a13740a790af0bbd03a611c812481b703bc003816701a21b7c0bb88490f2a003c06083210229034601f809c816700fc04e804f809e003c08a86df02ce05dca1180370dbe059c00386f9011b021401194d2809f1b7c0bb800f016604240ae80d080631b14223400f807e00c4007804f07460176af6808d01b61bba027c00f1122059c07880e902f2017414280c0801f013c018800f0ea103c600780312aca05da074c00f016d02e60428023105500c60078030811708cc05b4061821a1bd2018c06125fe00c2030d25700c100c6030803f23ce112c09184510b8e3a3c64d91090062545cac5865d0172022c48080d703da0612018c3a31d1a00c4042409980460262030c00703160184074800f02ed03a60078189007e062c00385c11122067c0b3900881b7180c04240a781b64152014cca71c4e052c6e84021804205ec0ca8ce68043066c6754015802a068401483a5052e1d9c3bb839d0cba0084053816d01f1029e3bb865d210605c462780a70fbd008632e8297074a0b1410283110dde03a484c802111e5029e14b873706560e941ce87670192029caeb80f118dd027e04f80d883573d5c0c18f58833f1b840bc80851d19067674a8fb10ada3eb2018c031065240ac10f8d532bad064e684856d1a21053e37086eb29ce064a04ac09501fd02be74e8cab029e38aa045c50b11e500a601f808b01de00a40038647032e003c00a866f015d022e04583a7002a0a5c1ce40af813a045405480ae810737e40ce8df120ea37cc0bd819518a237d40828082833b04fc09a8df51cee37ca0b6c3e711e505260cf8f0b03023c22073c0e7092104ee68c86ff191104860908ebf1d9205ec64c4121824206040ca8c9e8243325c0be8ec281cf05f40ca80e681c7361c7a882a71dfd030e72481491d61016e1b6817b00b5019603281390339026604280e2811b57b43cf8d57011a4cea032c439033a04ec0d5844d088a129406080071fc600fc0618605024201940bb824501321b7c61080a500ae027c058409982ce0aba032c099001e01940ff8c230f4d048611b800680cb0dd40328249126e253a032c37504120192061c19d035612c422684a50a3a146c7f1803f0132104c01881ff0c2e22441ba81430242030c10693a110be06dc0f3839b02da31aa0d5c13b000e0584060413b818206749db890b1f463f8c0d581af0276185433b81ac835f067404c821d13fe4db20d6c5c32a9e19920d5c19d1f4611440078b6c833b06740c581ab0896018400341ab833a062c0b580c0833b06740d1c137034600ac53341a3804e)))) (q (q (ReplayFast.packedGroup 6 0x554c02380c7011601740478539000602f401c8a51076a00bc0b0801517d9000eaa980c7063605d40238017106641d4001804b017200e452883b512cd005e02b80171f3a05f4681405982c205ac03c40579f6234640c08fa6809b022c0188d3e8097156c29186b10dc2022c22a883320ea000c2aa850f0c261d1c406403d80963ec47c9803d026a40a47ce404b809604fc01e819520523e22025cf9902fe009468c90291f4d010e99a8018802714348018012806b035c99a804f00f600ce0328490804f01b42ce80b701ae02640d281a9034e320405a86808033009c00c80ea804f04840738daa8043058404d4007802217cc326867b000e0084972802702a618fa003c045013a19342f98d0f0cf619e40858011000e00cc79e86f3028e102405195090136207c03280408067004405980110c9a19e400385f31a1e05ac04e807500ce346401086f319e1000e03180028063034c001402f822e000a016cced0005009e1a8800280430d2c001401f811a000a00ec4bd0225006600c819502fa315200ccc5d0302381a00bc19502f63442005c05b001500460108002801b1bf401c4003803e015c03e80150006050c9ae811f003a00bcade917b21ca4aac01f808304f629ac006809f1c6e04ac4c483b700ed003601780311ec5001601b800c800700bc02b807d0006010c0028011007e520c03980a9005a024a008c03f0086015ca41853900e602a43f04005808600540198003002a253c133826501be242c01a91b10031000e02b804b0086009c01f8057243600148469085031e005c026805911c6040c00184af0cf202bc14f8fdd010e05d4259879d04de3bec0088d64809b0e4402b40178086005c03f4027802a4234026824522b60eb41aa4017807e015c9c38095016e009c05281e304ce1a6c71b80a9002e299a03fc057211a0704842807d290657bc5e280808087015c03e806d005e010c0248d45010201fc02780cb01920074aeb82670eda570c0014043805e015c03e80c10a7214dc02140c180da3702016c02d19c1024e0d58ce0804f024c01340bf81ba575a05ec5a3008d018e1a38606800f018c00340018002039205dc0010f3502e60008dea816f00049d040b580020722059c947000d02c600082b8815f00048f140ad80020892054c0011325029636b80068147000495d40a18002208204fc001224d027616180068137000448a4097800256c204ac0012b75024e00094ec81230004995408fa8f6001a046c6d3000d022e35f800680fb1594003407780022632039c00107d501c60008b8880db0004104406b800228da034c139000d017636a80068077000469e403980022de2013c00124390016003800519ce4a740134005800a3ac401c8f7502a2055c72490e71be900e60038565000a351403f80811bea0074064814101850016002801fa53a001a002c0010202423487a906f270e45747f882ab1bea392477f801f00723d9c0a681111eea12bc10493a12b763de47b58261000a107c0018f5d185e09bc05e40278002001c03680691d6208249d0818f00d6361c01d802711e2099c00180731ea201740384073800240ec9a18fdd03ca06e409340719b0e3d441698547053e0914071406b800208240de81b503763344093406980da05544d890e51be90176036944904ee4db477f402981ba033406f85030051015e36e8006808f001c0138c13008e05845354047800e009c6098057008e2f7202bc0070002009c609805714d609b402e80750ea6031ca4189f72b62056202ec007004e304c3af8139182d015e0878bf2809f554c6a2807a808b001c4a380070aca1b74010c00106e5006623580f28003013c00380010aca015c485800700d20064000856500420dc402280572ba2185c04d955300ca1b4c29c85312642185402e8c87092101a6003805700320dc402e814480af30cc022c04f000e00042b2802120ea0064aa986d306e214e42988057019e0174034806b05f6104401395c92866050c0a48137008901ae02b868100bb001c0008565297d015e0038021000214d4746800700320dc400081450aca008483a95530da614d429c85311122222c05a80572b2a017403487f7008a025c33195dc80d33a3c8028c9a80bb00642058007004238f40004057800e008400085652aa614e444880651a5e124200cc019009f001c00080210a6a405a00cc007004200640328027048a50cc7804019800e008400085652aa623c483a8018805332dc04c4021800e00042b2802111c60e42010c0070002159482c889100421a5c35e86d308ba010c37685370bd6105412294330051010e01880728043001c00085650dae017420688910dda41641d18057004201bc1d48027048a50cc0278db08043010c01080dd2006143404c9221006d017600386d7000215944488af5000e1bbc000853700d2001c82c80010aca52fc0a2805d00621242034c007010a1b5c000856520b201a40358021266a57340568037086a23ca035c08500d600fc0ba406b800e01a40008565202241641828431065a400c0428037072e190a034c007000241642b280dd028a25fc0104057a1ca52f42a1404f815e046409a8cac80870cb4010c0210086013c7ca40438086046409a8cfe804300840be813f032a33ca010c02119fa0094682404f9f3e060c689404399ee186472b4037806e) (ReplayFast.packedGroup 5 0x1e000803f02ea000ca418015008a003405680a1017a04340158fa6800b000ca41803f002a01140008013004e0104056802b014100060028003010a006c00080d70132031407c95b7000e01f425f844d09821c04213400780020264adb800301ae031400b8085000e006400e9125003a007c02880130082000c41c84bb0dde02c41c7800a803f0054a1e401d800a000c29f801f10721bbc33d838d1ec1006602f8001013256dc009803a800f000407d80988003005c00980010a1a00a40708511003204840068097015a04340038fab1f4205f4683401980fa118a000c005010a006c0018019074a007407f95b7007e029c480809d00fa12fc4ce84450dee18e4000401d800603e401f85ba803302143774013802e01b2002c003000a520c03640058d320174297807d0046023c01f8013002e001403780150042009a002c0170026008c34c803f02ea0174297807d0a52023c350801d20060c1405f8004802f520c00140138d32017403e81e90d32017403e88fc802303340404003807e000a007c53900660062001c045000601b400740038022000c00b80310f46202c045805d0ab6004c0ba804703d200bc05e8555002a0914a198f1102f632ca007c0110006005c01887a31016022c02e855b008e004c007855508aa00540164031802a04ba016c1e9048a50cc0108ea3004e0284098809a804f05d4020800d017a3e9c7cc81831a31005e00880030026022c0138031006a031c18d804700ba0054a5f80390a6a14bc00b80690e91005e045805d0ab61b840f480210082005c248800d101a050401685230d621d1a01cd4bf002a07a4037802109220504ae48088804307a403280410042028201ac59d103a0eb409e81cb002a52fc05580d5020d00c605d8002804f0044045804700ba004c00181290a7214cc29b82bd0f46202c01880bb004d00c6008808b02520af43d1880b00ba14dc2ad80470026000c22a806f0aaa00ba013c1e90082022c02e855b1fba005e006804d017a1ac403080ac8027008c008800303d2005c0238013004e035c99a8035007201ac01880750ff500c6035816100b201c401892b2806b035c0b180c7076a014c0948034804f0c54001c0110116000c0428023009e009c02e8013022614e401e8019266a07cca4f80fe807b022c02e804f0077044c29c804301ad004e01180852006004c04c40278006005e01d80268007000c0349387007a05d4048846f002d00be063802f008d00f6001806d018e011c05e802e800700f400180bd001f003c01c400382ea000a01ec175008e031c01780bd0007000c01e402f8b3a00e452883b528723f7455540038022)) (q (ReplayFast.packedGroup 2 0x654aa98eb88017004c7648ec3031a009476690851d79002601580150141001e022801100010016022800100060e9c2ce8cc2800301146a3800100264cd400280070242019400780548003000401f8175008a002473b900320ea00da004c001007e05d40228013000a001c090800900ca3b3c762856d1cf9) (q (ReplayFast.packedGroup 1 0x11bc0028003001600340568009021a3c246c88f55054e02c46d7925c80170114003846f0002004c005800f1d7e05cc09a8ec7210a3aea007c013027e) (ReplayFast.packedGroup 0 0x1a40038045000200144718002800b041428f400380020114aae8049000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32524 : (runProg 6 (evenMask 217) (s32524,get4 s32524 0) p32524).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H3_R1.H1 := by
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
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
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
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
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h26 h28 h30 h48 h64 h76 h84 h90 h102 h106 h107 h112 h116 h117 h120 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u42 := (R u106 Z2136 106)
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u126 (R u120 (R u117 Z2800 117) 120) 126)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s32524 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3689,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z787,(R Z5060 u84 84),Z787,Z787⟩,⟨Z1634,(R (R Z5817 u48 48) u112 112),Z1634,Z1634⟩,⟨Z2637,Z7153,Z2637,Z2637⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z4067,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R Z996 u28 28),(R Z5224 u102 102),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z1825,Z6770,Z1825,Z1825⟩,⟨(R (R u120 (R (R Z2930 u116 116) u118 118) 120) u128 128),(R Z7310 u28 28),(R (R u120 (R (R Z2930 u116 116) u118 118) 120) u128 128),(R (R u120 (R (R Z2930 u116 116) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u71 Z365 71),Z4372,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1196,(R Z5463 u102 102),Z1196,Z1196⟩,⟨(R u71 Z2010 71),Z6865,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3256,(R (R Z7529 u28 28) u116 116),Z3256,Z3256⟩⟩,⟨⟨Z641,Z4704,Z641,Z641⟩,⟨Z1461,(R (R Z5625 u48 48) u112 112),Z1461,Z1461⟩,⟨Z2334,(R Z6980 u116 116),Z2334,Z2334⟩,⟨Z3512,(R Z7780 u116 116),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3755,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z845 65),(R Z5101 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u1 Z1666 1),Z6047,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2670,Z7202,Z2670,Z2670⟩⟩,⟨⟨Z268,(R Z4135 u84 84),Z268,Z268⟩,⟨Z1077,Z5256,Z1077,Z1077⟩,⟨Z1843,Z6793,Z1843,Z1843⟩,⟨(R u121 Z2963 121),Z7408,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4448,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1248 57),Z5508,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2083,Z6886,Z2083,Z2083⟩,⟨Z3339,(R Z7588 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R Z677 u30 30),(R Z4928 u107 107),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R Z1499 u125 125),(R Z5672 u107 107),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2412,Z7040,Z2412,Z2412⟩,⟨Z3550,Z7826,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3823,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z909,(R Z5133 u84 84),Z909,Z909⟩,⟨(R Z1736 u42 42),Z6726,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),Z7227,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4188 u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1114,(R (R Z5293 u48 48) u112 112),Z1114,Z1114⟩,⟨(R Z1869 u116 116),Z6811,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u121 Z3055 121),Z7471,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4548 u102 102),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R Z1365 u28 28),(R (R (R Z5535 u48 48) u102 102) u112 112),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R u106 Z2186 106) u122 122),Z6905,(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨Z3386,Z7623,Z3386,Z3386⟩⟩,⟨⟨Z699,(R Z4980 u102 102),Z699,Z699⟩,⟨Z1571,Z5700,Z1571,Z1571⟩,⟨(R u57 Z2509 57),(R Z7072 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3596⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3873,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z964 u84 84),(R Z5170 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1791,Z6749,Z1791,Z1791⟩,⟨(R u120 Z2856 120),Z7275,(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R u71 Z333 71),Z4315,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1148 7),(R Z5432 u102 102),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1937,(R Z6839 u28 28),Z1937,Z1937⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7499 u116 116),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R (R u12 Z572 12) u28 28),(R (R Z4650 u48 48) u112 112),(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨Z1386,(R (R Z5571 u48 48) u112 112),Z1386,Z1386⟩,⟨(R u12 Z2252 12),Z6942,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3449,(R Z7738 u28 28),Z3449,Z3449⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5022 u48 48) u107 107) u112 112),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1594,(R Z5741 u102 102),Z1594,Z1594⟩,⟨(R Z2582 u58 58),Z7102,(R Z2582 u58 58),(R Z2582 u58 58)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3696,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R Z807 u76 76) u112 112),(R Z5067 u84 84),(R (R Z807 u76 76) u112 112),(R (R Z807 u76 76) u112 112)⟩,⟨Z1640,Z5823,Z1640,Z1640⟩,⟨Z2656,Z7158,Z2656,Z2656⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4080 u102 102),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1044,Z5233,Z1044,Z1044⟩,⟨Z1829,(R Z6777 u116 116),Z1829,Z1829⟩,⟨(R u57 Z2941 57),Z7337,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4387 u107 107),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u120 Z1212 120),(R Z5479 u107 107),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u71 Z2018 71),Z6869,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z7550 u116 116),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z649,(R Z4906 u84 84),Z649,Z649⟩,⟨(R Z1472 u30 30),(R (R Z5632 u48 48) u112 112),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R Z2344 u125 125),(R (R Z6999 u28 28) u116 116),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3521,Z7800,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3776,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z853 65),(R Z5107 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1694 65),(R Z6411 u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2680,Z7206,Z2680,Z2680⟩⟩,⟨⟨Z287,(R Z4142 u84 84),Z287,Z287⟩,⟨Z1092,(R Z5267 u102 102),Z1092,Z1092⟩,⟨Z1848,Z6797,Z1848,Z1848⟩,⟨(R u57 Z3020 57),Z7418,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z440,Z4484,Z440,Z440⟩,⟨(R u121 Z1279 121),(R (R Z5514 u48 48) u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6890,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3353,(R Z7592 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z681,Z4954,Z681,Z681⟩,⟨(R u126 Z1541 126),(R Z5678 u107 107),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2425 u48 48),Z7044,(R Z2425 u48 48),(R Z2425 u48 48)⟩,⟨Z3568,Z7831,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3833,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5142 u84 84) u102 102),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u106 Z1746 106),Z6733,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u62 Z2790 62),(R Z7252 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z320 71),Z4207,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1126 u118 118),Z5301,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z1876,Z6815,Z1876,Z1876⟩,⟨Z3071,(R Z7481 u116 116),Z3071,Z3071⟩⟩,⟨⟨(R u12 Z547 12),(R (R (R Z4595 u48 48) u107 107) u112 112),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1370,(R Z5551 u107 107),Z1370,Z1370⟩,⟨Z2196,Z6912,Z2196,Z2196⟩,⟨Z3424,Z7631,Z3424,Z3424⟩⟩,⟨⟨Z703,(R Z4991 u102 102),Z703,Z703⟩,⟨Z1580,(R (R Z5719 u102 102) u107 107),Z1580,Z1580⟩,⟨(R u121 Z2542 121),(R Z7080 u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3610⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3877,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z969,(R (R (R Z5176 u48 48) u84 84) u112 112),Z969,Z969⟩,⟨(R Z1813 u107 107),Z6753,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u120 Z2860 120),Z7284,(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4328 u102 102),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1163 71),Z5437,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1977,(R Z6844 u28 28),Z1977,Z1977⟩,⟨(R u62 Z3191 62),(R Z7510 u116 116),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z618,(R (R Z4655 u48 48) u112 112),Z618,Z618⟩,⟨Z1390,(R Z5587 u102 102),Z1390,Z1390⟩,⟨Z2295,Z6955,Z2295,Z2295⟩,⟨Z3456,(R (R Z7746 u28 28) u116 116),Z3456,Z3456⟩⟩,⟨⟨(R u71 Z740 71),(R Z5028 u107 107),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1600,(R Z5791 u107 107),Z1600,Z1600⟩,⟨Z2596,Z7107,Z2596,Z2596⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3733,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z811,(R Z5088 u84 84),Z811,Z811⟩,⟨Z1649,(R (R Z5841 u48 48) u112 112),Z1649,Z1649⟩,⟨(R Z2660 u116 116),Z7185,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4096 u48 48) u112 112),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u117 Z1053 117),(R (R Z5240 u48 48) u112 112),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1833,(R Z6783 u28 28),Z1833,Z1833⟩,⟨(R u57 Z2946 57),Z7372,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4399,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u120 Z1224 120),(R (R Z5488 u48 48) u112 112),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u71 Z2023 71),Z6875,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3319,(R Z7564 u116 116),Z3319,Z3319⟩⟩,⟨⟨Z653,(R (R Z4910 u84 84) u102 102),Z653,Z653⟩,⟨Z1484,Z5638,Z1484,Z1484⟩,⟨Z2348,(R Z7020 u116 116),Z2348,Z2348⟩,⟨Z3528,Z7808,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3783,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u26 Z866 26),(R Z5113 u84 84),(R u26 Z866 26),(R u26 Z866 26)⟩,⟨(R u65 Z1701 65),Z6716,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2687 u56 56),(R Z7213 u116 116),(R Z2687 u56 56),(R Z2687 u56 56)⟩⟩,⟨⟨(R Z296 u102 102),(R (R (R Z4163 u48 48) u84 84) u112 112),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R Z1101 u30 30),(R Z5283 u107 107),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1855,Z6802,Z1855,Z1855⟩,⟨(R u57 Z3030 57),(R Z7448 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4510,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R Z5523 u107 107),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R u106 Z2164 106),Z6894,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z3373,(R Z7596 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z686,Z4967,Z686,Z686⟩,⟨Z1553,Z5682,Z1553,Z1553⟩,⟨Z2443,Z7054,Z2443,Z2443⟩,⟨Z3574,(R Z7846 u116 116),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3859,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z919,(R (R (R (R Z5158 u48 48) u84 84) u107 107) u112 112),Z919,Z919⟩,⟨(R u106 Z1758 106),(R Z6738 u28 28),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R (R Z2848 u53 53) u56 56),Z7262,(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩⟩,⟨⟨(R u71 Z325 71),Z4223,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1132 7),Z5418,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z1897 u53 53),Z6820,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z7488 u116 116),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u12 Z553 12),(R Z4616 u107 107),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1375,(R (R Z5559 u48 48) u112 112),Z1375,Z1375⟩,⟨Z2207,(R Z6922 u28 28),Z2207,Z2207⟩,⟨Z3430,(R Z7692 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R u7 Z710 7),Z4997,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1584,(R Z5726 u102 102),Z1584,Z1584⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7085 u28 28),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3614⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3881,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z976,(R Z5182 u84 84),Z976,Z976⟩,⟨(R Z1817 u107 107),Z6758,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u117 Z2866 117),Z7289,(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨(R u7 Z341 7),Z4340,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1171 71),Z5449,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1987 7),(R Z6854 u116 116),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3211,Z7516,Z3211,Z3211⟩⟩,⟨⟨Z625,(R (R Z4667 u48 48) u112 112),Z625,Z625⟩,⟨Z1427,Z5597,Z1427,Z1427⟩,⟨Z2318,(R Z6961 u28 28),Z2318,Z2318⟩,⟨Z3498,(R (R Z7752 u28 28) u116 116),Z3498,Z3498⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z5036 u48 48) u112 112),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1604,(R (R (R Z5800 u48 48) u107 107) u112 112),Z1604,Z1604⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),(R Z7129 u28 28),(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3741,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u1 Z825 1),(R Z5094 u84 84),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1657 u128 128),(R (R Z5852 u48 48) u112 112),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R Z2664 u116 116),Z7197,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨Z261,(R Z4123 u84 84),Z261,Z261⟩,⟨(R u117 Z1064 117),Z5250,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1837,Z6788,Z1837,Z1837⟩,⟨(R u121 Z2956 121),Z7400,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4419,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 (R u26 Z1239 26) 57),Z5494,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R (R Z2055 u48 48) u56 56),(R Z6881 u116 116),(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,⟨Z3328,Z7581,Z3328,Z3328⟩⟩,⟨⟨Z663,(R Z4920 u84 84),Z663,Z663⟩,⟨(R Z1495 u125 125),(R (R (R Z5656 u48 48) u102 102) u112 112),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u126 (R u106 Z2380 106) 126),(R Z7036 u116 116),(R u126 (R u106 Z2380 106) 126),(R u126 (R u106 Z2380 106) 126)⟩,⟨Z3545,(R Z7815 u116 116),Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z35,Z3800,Z35,Z35⟩,⟨(R u26 Z882 26),(R Z5125 u84 84),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1712,Z6720,Z1712,Z1712⟩,⟨(R u117 Z2761 117),Z7222,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4170 u84 84),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1105,Z5287,Z1105,Z1105⟩,⟨(R Z1865 u116 116),Z6807,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u57 Z3034 57),Z7461,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u12 Z500 12),(R (R (R Z4526 u48 48) u102 102) u112 112),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨Z1358,Z5530,Z1358,Z1358⟩,⟨(R u106 Z2177 106),Z6898,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z3380,Z7608,Z3380,Z3380⟩⟩,⟨⟨Z691,(R (R Z4972 u48 48) u112 112),Z691,Z691⟩,⟨Z1562,(R (R Z5691 u48 48) u112 112),Z1562,Z1562⟩,⟨(R Z2451 u112 112),Z7064,(R Z2451 u112 112),(R Z2451 u112 112)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3863,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z941,(R (R Z5164 u84 84) u107 107),Z941,Z941⟩,⟨Z1787,Z6744,Z1787,Z1787⟩,⟨(R u120 (R u117 Z2852 117) 120),Z7268,(R u120 (R u117 Z2852 117) 120),(R u120 (R u117 Z2852 117) 120)⟩⟩,⟨⟨(R u71 Z329 71),Z4232,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1141 7),(R (R Z5424 u48 48) u112 112),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1925,Z6832,Z1925,Z1925⟩,⟨(R (R Z3120 u122 122) u128 128),Z7494,(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨(R u12 Z561 12),Z4627,(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1379,Z5565,Z1379,Z1379⟩,⟨Z2215,(R Z6930 u116 116),Z2215,Z2215⟩,⟨Z3443,(R Z7734 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5005 u48 48) u102 102) u112 112),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1589,(R (R (R Z5733 u48 48) u102 102) u112 112),Z1589,Z1589⟩,⟨Z2570,(R Z7093 u116 116),Z2570,Z2570⟩,Z3620⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3966,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z983,(R Z5211 u102 102),Z983,Z983⟩,⟨Z1821,(R Z6762 u116 116),Z1821,Z1821⟩,⟨(R (R u120 (R (R Z2925 u116 116) u118 118) 120) u128 128),Z7298,(R (R u120 (R (R Z2925 u116 116) u118 118) 120) u128 128),(R (R u120 (R (R Z2925 u116 116) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u71 Z361 71),Z4347,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1177,(R (R (R Z5457 u48 48) u102 102) u112 112),Z1177,Z1177⟩,⟨(R u7 Z1995 7),Z6859,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z3234 u64 64),(R Z7523 u28 28),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z631,Z4676,Z631,Z631⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z5618 u48 48) u107 107) u112 112),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2325,Z6970,Z2325,Z2325⟩,⟨Z3505,(R (R Z7761 u28 28) u116 116),Z3505,Z3505⟩⟩,⟨⟨Z761,Z5046,Z761,Z761⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5806 u107 107),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2623,(R (R Z7135 u28 28) u116 116),Z2623,Z2623⟩,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3690,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z798,(R Z5061 u84 84),Z798,Z798⟩,⟨Z1635,(R (R Z5818 u48 48) u112 112),Z1635,Z1635⟩,⟨Z2651,Z7154,Z2651,Z2651⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z4068,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1023,Z5227,Z1023,Z1023⟩,⟨Z1826,Z6771,Z1826,Z1826⟩,⟨(R u57 Z2938 57),Z7320,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z366 71),Z4375,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1203,(R (R (R Z5474 u48 48) u107 107) u112 112),Z1203,Z1203⟩,⟨(R u71 Z2012 71),Z6866,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3257,(R Z7530 u28 28),Z3257,Z3257⟩⟩,⟨⟨Z644,Z4708,Z644,Z644⟩,⟨(R Z1469 u30 30),Z5626,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2336,Z6985,Z2336,Z2336⟩,⟨Z3515,(R Z7794 u116 116),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3756,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u65 Z847 65),(R Z5102 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u1 Z1672 1),Z6219,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2674,Z7203,Z2674,Z2674⟩⟩,⟨⟨Z269,(R Z4136 u84 84),Z269,Z269⟩,⟨Z1079,(R Z5260 u102 102),Z1079,Z1079⟩,⟨Z1844,Z6794,Z1844,Z1844⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7409 u116 116),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u65 Z430 65),Z4452,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1274 121),Z5509,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u57 Z2095 57),Z6887,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3341,(R Z7589 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R Z678 u30 30),(R (R Z4930 u48 48) u112 112),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R u126 Z1530 126),(R (R (R Z5673 u48 48) u107 107) u112 112),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2413,Z7041,Z2413,Z2413⟩,⟨Z3563,Z7827,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3824,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5137 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1738 u42 42),Z6728,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),Z7235,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z317 7),Z4195,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1116,(R (R Z5296 u48 48) u112 112),Z1116,Z1116⟩,⟨(R Z1870 u116 116),Z6812,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u121 Z3057 121),(R Z7472 u116 116),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z4590 u107 107),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R Z1366 u28 28),(R Z5536 u102 102),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R (R u106 Z2187 106) u122 122),Z6906,(R (R u106 Z2187 106) u122 122),(R (R u106 Z2187 106) u122 122)⟩,⟨Z3388,(R Z7625 u116 116),Z3388,Z3388⟩⟩,⟨⟨Z700,(R (R Z4984 u48 48) u112 112),Z700,Z700⟩,⟨Z1574,Z5701,Z1574,Z1574⟩,⟨(R u121 Z2535 121),Z7073,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3606⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3874,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z966 u84 84),(R Z5171 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1794,Z6750,Z1794,Z1794⟩,⟨(R u120 Z2857 120),(R Z7276 u116 116),(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨Z334,Z4316,Z334,Z334⟩,⟨(R u7 Z1149 7),(R Z5434 u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1939,(R Z6840 u28 28),Z1939,Z1939⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7501,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z599,(R (R Z4651 u48 48) u112 112),Z599,Z599⟩,⟨Z1387,Z5572,Z1387,Z1387⟩,⟨(R u12 Z2262 12),Z6948,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3451,(R (R Z7739 u28 28) u116 116),Z3451,Z3451⟩⟩,⟨⟨(R u71 Z733 71),(R Z5023 u107 107),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1595,(R Z5742 u102 102),Z1595,Z1595⟩,⟨(R Z2584 u58 58),Z7103,(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3716,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z808 u112 112),(R Z5068 u84 84),(R Z808 u112 112),(R Z808 u112 112)⟩,⟨Z1643,Z5826,Z1643,Z1643⟩,⟨Z2657,(R Z7165 u116 116),Z2657,Z2657⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4088 u107 107),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1046 u53 53),Z5234,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1830,Z6779,Z1830,Z1830⟩,⟨(R u57 Z2942 57),Z7342,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4388 u107 107),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u120 Z1217 120),(R (R Z5481 u48 48) u112 112),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u71 Z2019 71),Z6871,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z7559 u116 116),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨Z650,(R Z4907 u84 84),Z650,Z650⟩,⟨Z1475,(R (R Z5633 u48 48) u112 112),Z1475,Z1475⟩,⟨(R Z2345 u125 125),Z7016,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3522,(R Z7801 u116 116),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3778,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z854 65),(R (R (R Z5108 u48 48) u84 84) u112 112),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1695 65),Z6713,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2681,Z7207,Z2681,Z2681⟩⟩,⟨⟨Z290,(R (R Z4154 u84 84) u107 107),Z290,Z290⟩,⟨Z1095,(R (R (R Z5278 u48 48) u107 107) u112 112),Z1095,Z1095⟩,⟨Z1849,Z6798,Z1849,Z1849⟩,⟨(R u57 Z3021 57),Z7419,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u26 (R u12 Z452 12) 26),(R (R Z4486 u48 48) u112 112),(R u26 (R u12 Z452 12) 26),(R u26 (R u12 Z452 12) 26)⟩,⟨(R u121 Z1280 121),Z5515,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2126 121),(R Z6891 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3357,(R Z7593 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z682,(R Z4957 u107 107),Z682,Z682⟩,⟨(R u126 Z1542 126),(R Z5679 u107 107),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2426 u48 48),Z7048,(R Z2426 u48 48),(R Z2426 u48 48)⟩,⟨Z3569,(R Z7832 u116 116),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3835,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z915 u90 90),(R (R Z5143 u84 84) u102 102),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u106 Z1752 106),Z6734,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u62 Z2792 62),(R Z7253 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4211 u102 102),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1127 u118 118),Z5302,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z1893,(R Z6816 u116 116),Z1893,Z1893⟩,⟨(R (R Z3092 u58 58) u64 64),Z7483,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u12 Z548 12),(R (R (R Z4596 u48 48) u107 107) u112 112),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1372,(R (R (R Z5552 u48 48) u107 107) u112 112),Z1372,Z1372⟩,⟨Z2198,Z6913,Z2198,Z2198⟩,⟨Z3425,Z7636,Z3425,Z3425⟩⟩,⟨⟨Z704,(R Z4993 u107 107),Z704,Z704⟩,⟨Z1581,(R (R Z5720 u102 102) u107 107),Z1581,Z1581⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7082,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3611⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3878,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z971,(R (R (R Z5177 u48 48) u84 84) u112 112),Z971,Z971⟩,⟨Z1814,(R Z6754 u28 28),Z1814,Z1814⟩,⟨(R u117 Z2862 117),(R Z7285 u116 116),(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4334 u107 107),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1165 71),Z5441,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1981 7),(R (R Z6846 u28 28) u116 116),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R Z7512 u28 28),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨Z620,(R (R Z4656 u48 48) u112 112),Z620,Z620⟩,⟨Z1391,(R Z5589 u107 107),Z1391,Z1391⟩,⟨Z2299,Z6956,Z2299,Z2299⟩,⟨Z3458,(R Z7749 u28 28),Z3458,Z3458⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5029 u48 48) u112 112),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1601,(R Z5795 u107 107),Z1601,Z1601⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),Z7124,(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3735,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z814 1),(R Z5089 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1654 u128 128),(R (R Z5842 u48 48) u112 112),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R Z2661 u116 116),Z7188,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4097,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1054,Z5245,Z1054,Z1054⟩,⟨Z1834,Z6784,Z1834,Z1834⟩,⟨(R u57 Z2947 57),(R Z7375 u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4400,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u120 Z1228 120),(R (R Z5489 u48 48) u112 112),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2030,(R Z6876 u116 116),Z2030,Z2030⟩,⟨Z3322,Z7565,Z3322,Z3322⟩⟩,⟨⟨Z654,(R (R Z4912 u84 84) u107 107),Z654,Z654⟩,⟨Z1485,Z5642,Z1485,Z1485⟩,⟨(R u62 Z2356 62),Z7021,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3530,Z7809,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3786,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u26 Z875 26),(R Z5114 u84 84),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R u65 Z1703 65),Z6717,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2689 u56 56),Z7216,(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨(R Z297 u102 102),(R (R (R Z4164 u48 48) u84 84) u112 112),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R Z1102 u30 30),(R Z5284 u107 107),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1857,Z6803,Z1857,Z1857⟩,⟨(R u57 Z3031 57),(R Z7449 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z493,Z4511,Z493,Z493⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),Z5524,(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R u106 Z2166 106),Z6895,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z3375,Z7598,Z3375,Z3375⟩⟩,⟨⟨Z687,(R Z4968 u102 102),Z687,Z687⟩,⟨Z1554,Z5685,Z1554,Z1554⟩,⟨(R (R Z2448 u107 107) u112 112),Z7055,(R (R Z2448 u107 107) u112 112),(R (R Z2448 u107 107) u112 112)⟩,⟨Z3575,(R Z7849 u116 116),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3860,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z926,(R (R Z5159 u84 84) u107 107),Z926,Z926⟩,⟨(R Z1761 u102 102),Z6739,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R (R Z2849 u53 53) u56 56),(R Z7263 u116 116),(R (R Z2849 u53 53) u56 56),(R (R Z2849 u53 53) u56 56)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4227 u48 48) u112 112),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1135 7),Z5419,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u117 Z1911 117),Z6826,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z3107,Z7490,Z3107,Z3107⟩⟩,⟨⟨(R u12 Z555 12),(R Z4619 u107 107),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1376,Z5560,Z1376,Z1376⟩,⟨Z2209,Z6923,Z2209,Z2209⟩,⟨Z3433,(R (R Z7695 u28 28) u116 116),Z3433,Z3433⟩⟩,⟨⟨(R u7 Z713 7),Z5000,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1585,(R Z5730 u102 102),Z1585,Z1585⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7086,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3615⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3882,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z977,(R Z5186 u84 84),Z977,Z977⟩,⟨Z1818,Z6759,Z1818,Z1818⟩,⟨Z2868,(R Z7290 u116 116),Z2868,Z2868⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4342 u48 48) u112 112),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1172 71),Z5452,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1990 7),Z6856,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3231,Z7518,Z3231,Z3231⟩⟩,⟨⟨Z626,(R (R Z4668 u48 48) u112 112),Z626,Z626⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5600 u102 102),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2320,Z6964,Z2320,Z2320⟩,⟨Z3500,(R Z7753 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z5037 u48 48) u112 112),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1605,(R (R (R Z5801 u48 48) u107 107) u112 112),Z1605,Z1605⟩,⟨Z2613,(R Z7130 u28 28),Z2613,Z2613⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3752,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u1 Z827 1),(R (R (R Z5095 u48 48) u84 84) u112 112),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1658 u128 128),Z5856,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2665,Z7198,Z2665,Z2665⟩⟩,⟨⟨Z263,(R Z4124 u84 84),Z263,Z263⟩,⟨(R u117 Z1067 117),(R (R Z5251 u48 48) u112 112),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1838,Z6789,Z1838,Z1838⟩,⟨(R u121 Z2957 121),Z7402,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4420,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 (R u26 Z1242 26) 57),Z5498,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R u120 Z2062 120),(R Z6883 u116 116),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨Z3331,Z7583,Z3331,Z3331⟩⟩,⟨⟨Z667,Z4923,Z667,Z667⟩,⟨(R Z1496 u125 125),(R Z5657 u102 102),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u126 Z2384 126),Z7037,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3546,Z7823,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3818,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u26 Z884 26),(R Z5126 u84 84),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨Z1724,Z6722,Z1724,Z1724⟩,⟨(R u117 Z2764 117),Z7223,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4172 u84 84),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1107,Z5290,Z1107,Z1107⟩,⟨Z1866,(R Z6808 u28 28),Z1866,Z1866⟩,⟨(R u121 Z3045 121),Z7463,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u12 Z503 12),(R (R (R Z4527 u48 48) u102 102) u112 112),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R Z1362 u28 28),Z5531,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u106 Z2180 106),(R Z6899 u116 116),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z3382,Z7614,Z3382,Z3382⟩⟩,⟨⟨Z692,Z4973,Z692,Z692⟩,⟨Z1563,(R (R Z5692 u48 48) u112 112),Z1563,Z1563⟩,⟨(R (R Z2452 u107 107) u112 112),Z7068,(R (R Z2452 u107 107) u112 112),(R (R Z2452 u107 107) u112 112)⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3864,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z942,(R (R (R Z5165 u48 48) u84 84) u112 112),Z942,Z942⟩,⟨Z1788,Z6745,Z1788,Z1788⟩,⟨(R u120 (R u117 Z2853 117) 120),(R Z7270 u116 116),(R u120 (R u117 Z2853 117) 120),(R u120 (R u117 Z2853 117) 120)⟩⟩,⟨⟨(R u71 Z330 71),Z4236,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1143 7),Z5425,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1928,Z6834,Z1928,Z1928⟩,⟨(R (R Z3121 u116 116) u122 122),Z7496,(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨(R u12 Z564 12),Z4644,(R u12 Z564 12),(R u12 Z564 12)⟩,⟨Z1381,(R (R Z5566 u48 48) u112 112),Z1381,Z1381⟩,⟨Z2242,Z6933,Z2242,Z2242⟩,⟨Z3445,(R Z7735 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R u7 Z720 7),(R Z5006 u102 102),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1590,(R (R (R Z5736 u48 48) u102 102) u112 112),Z1590,Z1590⟩,⟨Z2573,Z7096,Z2573,Z2573⟩,Z3633⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4052 u84 84),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z986,(R (R Z5215 u48 48) u112 112),Z986,Z986⟩,⟨Z1822,Z6764,Z1822,Z1822⟩,⟨(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128),Z7303,(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128),(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u71 Z362 71),Z4352,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1182,(R Z5458 u102 102),Z1182,Z1182⟩,⟨(R u7 Z1996 7),Z6860,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z3235 u64 64),(R Z7524 u28 28),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z632,Z4688,Z632,Z632⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5619 u107 107),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2326,(R Z6972 u28 28),Z2326,Z2326⟩,⟨Z3506,(R Z7763 u28 28),Z3506,Z3506⟩⟩,⟨⟨(R u12 Z770 12),Z5056,(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5809 u107 107),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2632,(R Z7143 u116 116),Z2632,Z2632⟩,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3691,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z805 u76 76),(R (R Z5062 u84 84) u102 102),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1637,(R (R Z5821 u48 48) u112 112),Z1637,Z1637⟩,⟨Z2652,Z7155,Z2652,Z2652⟩⟩,⟨⟨Z194,Z4072,Z194,Z194⟩,⟨Z1025,(R (R Z5228 u48 48) u112 112),Z1025,Z1025⟩,⟨Z1827,Z6774,Z1827,Z1827⟩,⟨(R u57 Z2939 57),(R Z7322 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4379 u102 102),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1205 u56 56),(R Z5475 u107 107),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u71 Z2013 71),(R Z6867 u116 116),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R Z3258 u125 125) u128 128),Z7536,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨Z646,Z4732,Z646,Z646⟩,⟨(R Z1470 u30 30),Z5627,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2339,(R Z6990 u116 116),Z2339,Z2339⟩,⟨Z3517,Z7798,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3757,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z849 65),(R Z5103 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1689 65),(R Z6311 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2675,Z7204,Z2675,Z2675⟩⟩,⟨⟨Z270,(R Z4139 u84 84),Z270,Z270⟩,⟨Z1082,(R (R (R Z5261 u48 48) u102 102) u112 112),Z1082,Z1082⟩,⟨Z1845,Z6795,Z1845,Z1845⟩,⟨Z3018,Z7412,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z431 65),Z4464,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1276 121),(R Z5510 u102 102),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6888,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨Z3351,(R Z7590 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z679,Z4931,Z679,Z679⟩,⟨(R u126 Z1535 126),(R Z5674 u107 107),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2418,Z7042,Z2418,Z2418⟩,⟨Z3564,(R Z7828 u116 116),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3825,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z5140 u84 84) u102 102),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u106 Z1740 106),Z6731,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R (R u117 Z2771 117) u125 125),Z7244,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u71 Z318 71),Z4199,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1124 u118 118),(R (R Z5297 u48 48) u112 112),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z1871,Z6813,Z1871,Z1871⟩,⟨(R u121 Z3059 121),(R Z7477 u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z4592 u107 107),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨Z1368,(R Z5540 u102 102),Z1368,Z1368⟩,⟨(R (R u106 Z2188 106) u122 122),Z6909,(R (R u106 Z2188 106) u122 122),(R (R u106 Z2188 106) u122 122)⟩,⟨Z3390,Z7627,Z3390,Z3390⟩⟩,⟨⟨Z701,Z4985,Z701,Z701⟩,⟨Z1578,Z5707,Z1578,Z1578⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7077,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3608⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3875,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z967 u84 84),(R (R (R Z5172 u48 48) u84 84) u112 112),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1797,Z6751,Z1797,Z1797⟩,⟨(R u120 Z2858 120),Z7278,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u7 Z335 7),Z4322,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1158 71),Z5435,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1945,(R Z6841 u28 28),Z1945,Z1945⟩,⟨(R u62 Z3181 62),(R Z7502 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z609,(R (R Z4652 u48 48) u112 112),Z609,Z609⟩,⟨Z1388,Z5576,Z1388,Z1388⟩,⟨(R u106 Z2282 106),(R Z6949 u28 28),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3452,(R Z7741 u28 28),Z3452,Z3452⟩⟩,⟨⟨(R u71 Z736 71),(R Z5024 u107 107),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1597,(R Z5752 u102 102),Z1597,Z1597⟩,⟨(R Z2585 u58 58),Z7104,(R Z2585 u58 58),(R Z2585 u58 58)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3718,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z809 u76 76) u112 112),(R Z5071 u84 84),(R (R Z809 u76 76) u112 112),(R (R Z809 u76 76) u112 112)⟩,⟨Z1644,Z5837,Z1644,Z1644⟩,⟨Z2658,(R Z7168 u116 116),Z2658,Z2658⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4092,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1049 u53 53),(R Z5236 u102 102),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1831,Z6780,Z1831,Z1831⟩,⟨(R u57 Z2943 57),(R Z7359 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z386,Z4391,Z386,Z386⟩,⟨Z1222,Z5482,Z1222,Z1222⟩,⟨(R u71 Z2021 71),(R Z6872 u116 116),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R Z3263 u125 125),Z7561,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z651,(R Z4908 u84 84),Z651,Z651⟩,⟨Z1479,(R (R Z5636 u48 48) u112 112),Z1479,Z1479⟩,⟨(R Z2346 u125 125),Z7018,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3524,Z7803,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3780,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z856 65),(R Z5109 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1698 65),Z6714,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2682,Z7211,Z2682,Z2682⟩⟩,⟨⟨Z294,(R (R (R Z4161 u48 48) u84 84) u112 112),Z294,Z294⟩,⟨(R Z1097 u30 30),(R Z5279 u107 107),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1851,Z6799,Z1851,Z1851⟩,⟨(R u57 Z3022 57),Z7420,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u106 Z473 106),Z4490,(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R Z1282 u90 90),Z5519,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u121 Z2128 121),Z6892,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3359,(R Z7594 u28 28),Z3359,Z3359⟩⟩,⟨⟨Z683,(R (R Z4959 u48 48) u112 112),Z683,Z683⟩,⟨(R u126 Z1546 126),(R (R Z5680 u48 48) u112 112),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2427,Z7049,Z2427,Z2427⟩,⟨Z3570,(R Z7835 u116 116),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3854,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z5146 u84 84) u102 102),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u106 Z1753 106),Z6735,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2825,(R Z7254 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z322 71),(R Z4219 u107 107),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1128 u118 118),Z5306,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R Z1894 u53 53),Z6817,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7484 u116 116),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u12 Z550 12),(R Z4602 u107 107),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1373,(R Z5554 u107 107),Z1373,Z1373⟩,⟨Z2200,Z6919,Z2200,Z2200⟩,⟨Z3427,(R Z7641 u116 116),Z3427,Z3427⟩⟩,⟨⟨Z705,(R (R Z4995 u48 48) u112 112),Z705,Z705⟩,⟨Z1582,(R (R Z5723 u102 102) u107 107),Z1582,Z1582⟩,⟨(R u121 Z2547 121),Z7083,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3612⟩⟩,⟨⟨⟨Z141,Z3879,Z141,Z141⟩,⟨Z973,(R Z5178 u84 84),Z973,Z973⟩,⟨(R Z1815 u107 107),Z6755,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u117 Z2863 117),Z7287,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4335 u107 107),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1167 71),(R (R Z5447 u48 48) u112 112),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1984 7),Z6850,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z3209 126),Z7513,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z621,(R (R Z4665 u48 48) u112 112),Z621,Z621⟩,⟨Z1392,(R (R Z5591 u48 48) u112 112),Z1392,Z1392⟩,⟨Z2310,(R Z6957 u116 116),Z2310,Z2310⟩,⟨Z3472,(R Z7750 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R u71 Z745 71),Z5030,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1602,(R (R (R Z5796 u48 48) u107 107) u112 112),Z1602,Z1602⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),(R Z7126 u116 116),(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3737,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z817 1),(R Z5090 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1655 u128 128),(R (R Z5845 u48 48) u112 112),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R Z2662 u116 116),Z7189,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4100,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u117 Z1056 117),(R Z5247 u102 102),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1835,Z6785,Z1835,Z1835⟩,⟨(R (R u57 Z2948 57) u58 58),(R Z7390 u116 116),(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R u1 Z404 1),Z4404,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R Z1229 u84 84),(R (R Z5492 u48 48) u112 112),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2052 u48 48),Z6878,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨Z3325,(R Z7568 u28 28),Z3325,Z3325⟩⟩,⟨⟨Z657,(R (R (R Z4914 u48 48) u84 84) u112 112),Z657,Z657⟩,⟨Z1487,Z5652,Z1487,Z1487⟩,⟨(R u62 Z2358 62),(R Z7025 u116 116),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3531,(R Z7810 u116 116),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3789,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z877,(R Z5119 u84 84),Z877,Z877⟩,⟨(R u65 Z1704 65),Z6718,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u117 Z2757 117),(R Z7217 u28 28),(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R Z298 u102 102),(R Z4167 u84 84),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1103,(R (R Z5285 u48 48) u112 112),Z1103,Z1103⟩,⟨Z1859,(R Z6804 u116 116),Z1859,Z1859⟩,⟨(R u57 Z3032 57),(R (R Z7451 u28 28) u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u12 Z496 12),(R Z4523 u102 102),(R u12 Z496 12),(R u12 Z496 12)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R Z5525 u48 48) u112 112),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R u106 Z2173 106),Z6896,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨Z3376,Z7602,Z3376,Z3376⟩⟩,⟨⟨Z689,(R Z4970 u107 107),Z689,Z689⟩,⟨Z1557,(R (R Z5687 u48 48) u112 112),Z1557,Z1557⟩,⟨(R (R Z2449 u107 107) u112 112),(R Z7058 u28 28),(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩,⟨Z3579,(R Z7852 u116 116),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3861,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z938,(R (R Z5160 u84 84) u107 107),Z938,Z938⟩,⟨Z1765,Z6741,Z1765,Z1765⟩,⟨(R Z2850 u56 56),Z7266,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4228 u48 48) u112 112),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1137 7),(R Z5420 u102 102),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u117 Z1914 117),(R Z6829 u28 28),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R (R (R Z3118 u116 116) u122 122) u128 128),(R Z7491 u28 28),(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R (R Z3118 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u12 Z557 12),(R (R Z4623 u48 48) u112 112),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1377,Z5561,Z1377,Z1377⟩,⟨Z2210,Z6926,Z2210,Z2210⟩,⟨Z3437,(R Z7716 u116 116),Z3437,Z3437⟩⟩,⟨⟨(R u7 Z714 7),Z5001,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1586,(R Z5731 u102 102),Z1586,Z1586⟩,⟨Z2560,Z7091,Z2560,Z2560⟩,Z3616⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3883,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z980,(R Z5192 u84 84),Z980,Z980⟩,⟨Z1819,Z6760,Z1819,Z1819⟩,⟨Z2869,Z7294,Z2869,Z2869⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4343 u48 48) u112 112),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1174 71),Z5453,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1992 7),Z6857,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z3232 u64 64),(R Z7520 u116 116),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z628,(R (R Z4671 u48 48) u112 112),Z628,Z628⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R (R Z5601 u48 48) u102 102) u112 112),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2321,Z6965,Z2321,Z2321⟩,⟨Z3501,(R Z7759 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z5040 u48 48) u112 112),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1606,(R Z5802 u107 107),Z1606,Z1606⟩,⟨Z2619,(R Z7132 u28 28),Z2619,Z2619⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3753,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z840 65),(R Z5096 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1659,(R Z6023 u116 116),Z1659,Z1659⟩,⟨Z2668,Z7199,Z2668,Z2668⟩⟩,⟨⟨Z266,(R Z4130 u84 84),Z266,Z266⟩,⟨Z1070,Z5252,Z1070,Z1070⟩,⟨Z1839,Z6790,Z1839,Z1839⟩,⟨(R u121 Z2961 121),Z7403,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4440,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 (R u26 Z1244 26) 57),Z5501,(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨(R u120 Z2075 120),Z6884,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨Z3333,Z7584,Z3333,Z3333⟩⟩,⟨⟨(R Z675 u30 30),Z4925,(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R Z1497 u125 125),(R Z5658 u102 102),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u126 (R u106 Z2393 106) 126),Z7038,(R u126 (R u106 Z2393 106) 126),(R u126 (R u106 Z2393 106) 126)⟩,⟨Z3547,Z7824,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3821,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z887,(R (R (R Z5131 u48 48) u84 84) u112 112),Z887,Z887⟩,⟨(R Z1734 u42 42),Z6723,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),Z7224,(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4184 u84 84),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1108,Z5291,Z1108,Z1108⟩,⟨(R Z1867 u116 116),Z6809,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u121 Z3046 121),(R Z7466 u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z519,(R Z4531 u102 102),Z519,Z519⟩,⟨(R Z1363 u28 28),(R (R Z5533 u102 102) u107 107),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R u106 Z2183 106) u122 122),Z6900,(R (R u106 Z2183 106) u122 122),(R (R u106 Z2183 106) u122 122)⟩,⟨Z3384,Z7615,Z3384,Z3384⟩⟩,⟨⟨Z693,Z4977,Z693,Z693⟩,⟨Z1566,Z5696,Z1566,Z1566⟩,⟨(R Z2453 u107 107),Z7069,(R Z2453 u107 107),(R Z2453 u107 107)⟩,Z3594⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3866,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z943,(R Z5166 u84 84),Z943,Z943⟩,⟨Z1789,(R Z6746 u116 116),Z1789,Z1789⟩,⟨(R u120 (R u117 Z2854 117) 120),Z7273,(R u120 (R u117 Z2854 117) 120),(R u120 (R u117 Z2854 117) 120)⟩⟩,⟨⟨(R u71 Z331 71),Z4248,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1145 7),Z5429,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1931,Z6835,Z1931,Z1931⟩,⟨(R (R (R Z3123 u116 116) u122 122) u128 128),Z7497,(R (R (R Z3123 u116 116) u122 122) u128 128),(R (R (R Z3123 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R (R u12 Z569 12) u28 28),Z4648,(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨Z1384,(R (R Z5567 u48 48) u112 112),Z1384,Z1384⟩,⟨Z2250,(R Z6936 u28 28),Z2250,Z2250⟩,⟨Z3446,(R Z7736 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u7 Z722 7),(R Z5010 u102 102),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1591,(R (R (R Z5737 u48 48) u102 102) u112 112),Z1591,Z1591⟩,⟨Z2576,(R Z7097 u28 28),Z2576,Z2576⟩,Z3635⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4055,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z989,Z5216,Z989,Z989⟩,⟨Z1823,Z6765,Z1823,Z1823⟩,⟨(R (R u120 (R Z2928 u118 118) 120) u128 128),(R Z7305 u116 116),(R (R u120 (R Z2928 u118 118) 120) u128 128),(R (R u120 (R Z2928 u118 118) 120) u128 128)⟩⟩,⟨⟨(R u71 Z363 71),Z4364,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1183,(R Z5459 u102 102),Z1183,Z1183⟩,⟨(R u7 Z1997 7),(R Z6861 u116 116),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3254,(R Z7525 u28 28),Z3254,Z3254⟩⟩,⟨⟨Z635,Z4691,Z635,Z635⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5620 u107 107),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2330,Z6975,Z2330,Z2330⟩,⟨Z3508,(R (R Z7764 u28 28) u116 116),Z3508,Z3508⟩⟩,⟨⟨Z772,(R Z5058 u84 84),Z772,Z772⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5810 u107 107),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2634,Z7146,Z2634,Z2634⟩,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3694,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z806 u76 76) u112 112),(R (R (R Z5066 u48 48) u84 84) u112 112),(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨Z1638,(R (R Z5822 u48 48) u112 112),Z1638,Z1638⟩,⟨Z2655,(R Z7156 u116 116),Z2655,Z2655⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4076,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1028,Z5229,Z1028,Z1028⟩,⟨Z1828,Z6776,Z1828,Z1828⟩,⟨(R u57 Z2940 57),Z7336,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4380 u102 102),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1207 u56 56),(R Z5476 u107 107),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u71 Z2016 71),Z6868,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R Z3259 u125 125) u128 128),Z7549,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z647,(R Z4904 u84 84),Z647,Z647⟩,⟨(R Z1471 u30 30),Z5631,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R Z2342 u125 125),(R Z6996 u28 28),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3519,Z7799,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3763,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z851 65),(R (R Z5104 u84 84) u102 102),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1692 65),Z6335,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2676,(R Z7205 u28 28),Z2676,Z2676⟩⟩,⟨⟨Z285,(R Z4140 u84 84),Z285,Z285⟩,⟨Z1088,(R Z5266 u102 102),Z1088,Z1088⟩,⟨Z1846,(R Z6796 u28 28),Z1846,Z1846⟩,⟨(R u57 Z3019 57),(R Z7413 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z436,(R Z4478 u107 107),Z436,Z436⟩,⟨(R u121 Z1277 121),Z5513,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6889,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3352,(R Z7591 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z680,Z4935,Z680,Z680⟩,⟨(R u126 Z1536 126),(R Z5675 u107 107),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R Z2423 u48 48),(R Z7043 u28 28),(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3566,(R Z7830 u116 116),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3830,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z913 u84 84),(R (R (R (R Z5141 u48 48) u84 84) u102 102) u112 112),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1741,Z6732,Z1741,Z1741⟩,⟨(R u62 Z2789 62),(R Z7248 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u71 Z319 71),Z4203,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1125 u118 118),Z5298,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z1873,Z6814,Z1873,Z1873⟩,⟨(R Z3069 u107 107),Z7479,(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨(R Z545 u107 107),(R (R (R Z4594 u48 48) u107 107) u112 112),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1369,(R Z5541 u102 102),Z1369,Z1369⟩,⟨Z2194,Z6911,Z2194,Z2194⟩,⟨Z3422,(R Z7630 u116 116),Z3422,Z3422⟩⟩,⟨⟨Z702,Z4989,Z702,Z702⟩,⟨Z1579,(R (R (R (R Z5718 u48 48) u102 102) u107 107) u112 112),Z1579,Z1579⟩,⟨(R u121 Z2541 121),Z7078,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3609⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3876,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z968 u84 84),(R (R (R Z5173 u48 48) u84 84) u112 112),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1803,Z6752,Z1803,Z1803⟩,⟨(R u120 Z2859 120),Z7283,(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4327 u102 102),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1161 71),(R (R Z5436 u48 48) u112 112),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1949,(R Z6843 u28 28),Z1949,Z1949⟩,⟨(R u62 Z3182 62),Z7505,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z615,(R (R Z4654 u48 48) u112 112),Z615,Z615⟩,⟨Z1389,Z5586,Z1389,Z1389⟩,⟨(R (R (R Z2293 u76 76) u107 107) u112 112),Z6952,(R (R (R Z2293 u76 76) u107 107) u112 112),(R (R (R Z2293 u76 76) u107 107) u112 112)⟩,⟨Z3454,(R Z7743 u28 28),Z3454,Z3454⟩⟩,⟨⟨(R u71 Z739 71),(R Z5027 u107 107),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1598,(R (R (R Z5789 u48 48) u107 107) u112 112),Z1598,Z1598⟩,⟨(R Z2586 u58 58),(R Z7105 u116 116),(R Z2586 u58 58),(R Z2586 u58 58)⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3719,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z810 u76 76) u112 112),(R Z5072 u84 84),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨Z1646,(R (R Z5838 u48 48) u112 112),Z1646,Z1646⟩,⟨Z2659,Z7179,Z2659,Z2659⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4095 u48 48) u112 112),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1051,Z5239,Z1051,Z1051⟩,⟨Z1832,Z6782,Z1832,Z1832⟩,⟨(R u57 Z2944 57),Z7367,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z387,(R (R Z4396 u48 48) u112 112),Z387,Z387⟩,⟨(R u120 Z1223 120),Z5486,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u71 Z2022 71),Z6874,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3318,(R Z7562 u116 116),Z3318,Z3318⟩⟩,⟨⟨Z652,(R Z4909 u84 84),Z652,Z652⟩,⟨Z1481,(R (R Z5637 u48 48) u112 112),Z1481,Z1481⟩,⟨(R Z2347 u125 125),Z7019,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3525,(R Z7806 u116 116),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3782,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z864,(R Z5110 u84 84),Z864,Z864⟩,⟨(R u65 Z1700 65),Z6715,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2686,Z7212,Z2686,Z2686⟩⟩,⟨⟨(R Z295 u102 102),(R (R (R Z4162 u48 48) u84 84) u112 112),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R Z1098 u30 30),(R Z5280 u107 107),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1853,Z6801,Z1853,Z1853⟩,⟨(R u57 Z3029 57),(R Z7421 u116 116),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u106 Z484 106),Z4494,(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R Z5521 u102 102),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨(R u106 Z2163 106),Z6893,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨Z3372,(R (R Z7595 u28 28) u116 116),Z3372,Z3372⟩⟩,⟨⟨Z684,Z4960,Z684,Z684⟩,⟨(R Z1547 u90 90),Z5681,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2441,(R Z7051 u116 116),Z2441,Z2441⟩,⟨Z3572,(R Z7844 u116 116),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3858,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z917,(R (R Z5147 u84 84) u102 102),Z917,Z917⟩,⟨Z1754,Z6737,Z1754,Z1754⟩,⟨(R (R Z2847 u53 53) u56 56),(R (R Z7255 u28 28) u116 116),(R (R Z2847 u53 53) u56 56),(R (R Z2847 u53 53) u56 56)⟩⟩,⟨⟨(R u71 Z324 71),Z4221,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1129,Z5312,Z1129,Z1129⟩,⟨(R Z1895 u53 53),Z6818,(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7486 u116 116),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u12 Z551 12),(R Z4604 u107 107),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1374,(R Z5557 u107 107),Z1374,Z1374⟩,⟨Z2204,Z6920,Z2204,Z2204⟩,⟨Z3428,(R Z7688 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u7 Z707 7),Z4996,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1583,(R (R (R Z5725 u48 48) u102 102) u112 112),Z1583,Z1583⟩,⟨(R u121 Z2548 121),Z7084,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3613⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3880,(R u12 Z156 12),(R u12 Z156 12)⟩,⟨Z974,(R Z5181 u84 84),Z974,Z974⟩,⟨(R Z1816 u107 107),Z6757,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u117 Z2865 117),(R Z7288 u116 116),(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R u7 Z340 7),Z4339,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1169 71),Z5448,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1986 7),Z6853,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126) u128 128),Z7515,(R (R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126) u128 128)⟩⟩,⟨⟨Z623,(R (R Z4666 u48 48) u112 112),Z623,Z623⟩,⟨Z1393,Z5596,Z1393,Z1393⟩,⟨Z2316,Z6959,Z2316,Z2316⟩,⟨Z3491,(R Z7751 u28 28),Z3491,Z3491⟩⟩,⟨⟨(R u71 Z746 71),Z5034,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1603,(R (R (R Z5797 u48 48) u107 107) u112 112),Z1603,Z1603⟩,⟨(R (R Z2611 u118 118) u122 122),(R Z7128 u28 28),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z3658⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3739,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u1 Z823 1),(R (R Z5091 u84 84) u102 102),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1656 u128 128),(R (R Z5846 u48 48) u112 112),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R Z2663 u116 116),(R Z7192 u28 28),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨Z247,Z4120,Z247,Z247⟩,⟨(R u117 Z1058 117),(R Z5249 u107 107),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1836,Z6786,Z1836,Z1836⟩,⟨(R u121 Z2955 121),Z7398,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4416,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1235,(R (R Z5493 u48 48) u112 112),Z1235,Z1235⟩,⟨(R Z2053 u56 56),(R Z6879 u116 116),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z3326,(R Z7578 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z661,(R Z4915 u84 84),Z661,Z661⟩,⟨Z1490,(R (R Z5654 u102 102) u107 107),Z1490,Z1490⟩,⟨(R u62 Z2368 62),(R Z7032 u116 116),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3534,(R Z7813 u116 116),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3799,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u26 Z879 26),(R (R (R Z5120 u48 48) u84 84) u112 112),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨Z1706,Z6719,Z1706,Z1706⟩,⟨(R u117 Z2758 117),Z7220,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4168 u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1104,Z5286,Z1104,Z1104⟩,⟨Z1862,Z6806,Z1862,Z1862⟩,⟨(R u57 Z3033 57),(R Z7459 u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u12 Z499 12),(R Z4524 u102 102),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨Z1341,Z5526,Z1341,Z1341⟩,⟨(R u106 Z2175 106),Z6897,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨Z3378,(R Z7603 u116 116),Z3378,Z3378⟩⟩,⟨⟨Z690,Z4971,Z690,Z690⟩,⟨Z1560,(R (R Z5688 u48 48) u112 112),Z1560,Z1560⟩,⟨(R (R Z2450 u107 107) u112 112),Z7059,(R (R Z2450 u107 107) u112 112),(R (R Z2450 u107 107) u112 112)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3862,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z940,(R (R Z5163 u84 84) u107 107),Z940,Z940⟩,⟨Z1773,Z6743,Z1773,Z1773⟩,⟨(R Z2851 u53 53),Z7267,(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R u71 Z328 71),Z4231,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1139 7),Z5423,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z1919 u102 102),Z6830,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R (R (R Z3119 u116 116) u122 122) u128 128),Z7492,(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R (R Z3119 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u12 Z559 12),(R (R Z4624 u48 48) u112 112),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨Z1378,Z5564,Z1378,Z1378⟩,⟨Z2212,Z6928,Z2212,Z2212⟩,⟨Z3441,(R Z7733 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5003 u102 102) u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1588,(R (R (R Z5732 u48 48) u102 102) u112 112),Z1588,Z1588⟩,⟨Z2564,Z7092,Z2564,Z2564⟩,Z3619⟩⟩,⟨⟨⟨Z164,Z3886,Z164,Z164⟩,⟨Z982,Z5210,Z982,Z982⟩,⟨Z1820,Z6761,Z1820,Z1820⟩,⟨(R u120 Z2914 120),(R Z7297 u28 28),(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4344 u48 48) u112 112),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1175 71),(R (R Z5455 u102 102) u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1993 7),Z6858,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z3233 u64 64),(R Z7522 u28 28),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z629,(R (R Z4672 u48 48) u112 112),Z629,Z629⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5606 u102 102),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2323,(R Z6969 u116 116),Z2323,Z2323⟩,⟨Z3503,(R Z7760 u28 28),Z3503,Z3503⟩⟩,⟨⟨Z758,(R (R Z5041 u48 48) u112 112),Z758,Z758⟩,⟨Z1614,(R Z5805 u107 107),Z1614,Z1614⟩,⟨Z2620,(R Z7133 u28 28),Z2620,Z2620⟩,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3754,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z843 65),(R Z5097 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u1 Z1663 1),Z6031,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2669,(R Z7200 u116 116),Z2669,Z2669⟩⟩,⟨⟨Z267,(R Z4131 u84 84),Z267,Z267⟩,⟨Z1076,Z5253,Z1076,Z1076⟩,⟨Z1842,(R Z6791 u116 116),Z1842,Z1842⟩,⟨(R u121 Z2962 121),Z7407,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4443 u48 48) u112 112),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 (R u26 Z1245 26) 57),Z5502,(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨(R (R Z2078 u102 102) u112 112),Z6885,(R (R Z2078 u102 102) u112 112),(R (R Z2078 u102 102) u112 112)⟩,⟨Z3337,(R Z7586 u116 116),Z3337,Z3337⟩⟩,⟨⟨(R Z676 u30 30),(R Z4926 u102 102),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R Z1498 u125 125),(R Z5662 u102 102),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2401,Z7039,Z2401,Z2401⟩,⟨Z3548,(R Z7825 u116 116),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3822,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z897,(R Z5132 u84 84),Z897,Z897⟩,⟨Z1735,Z6725,Z1735,Z1735⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),(R Z7225 u116 116),(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4187 u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1113,(R (R Z5292 u48 48) u112 112),Z1113,Z1113⟩,⟨(R Z1868 u116 116),Z6810,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u121 Z3048 121),Z7469,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z540 u76 76),(R Z4532 u102 102),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R Z1364 u28 28),(R Z5534 u102 102),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R u106 Z2185 106) u122 122),Z6903,(R (R u106 Z2185 106) u122 122),(R (R u106 Z2185 106) u122 122)⟩,⟨Z3385,(R Z7616 u116 116),Z3385,Z3385⟩⟩,⟨⟨Z695,Z4979,Z695,Z695⟩,⟨Z1569,Z5697,Z1569,Z1569⟩,⟨Z2507,Z7071,Z2507,Z2507⟩,Z3595⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3868,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z958,(R Z5167 u84 84),Z958,Z958⟩,⟨Z1790,Z6748,Z1790,Z1790⟩,⟨(R u120 (R u117 Z2855 117) 120),Z7274,(R u120 (R u117 Z2855 117) 120),(R u120 (R u117 Z2855 117) 120)⟩⟩,⟨⟨(R u71 Z332 71),Z4251,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1146 7),Z5431,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1936,(R Z6837 u116 116),Z1936,Z1936⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7498,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R (R u12 Z570 12) u28 28),(R (R Z4649 u48 48) u112 112),(R (R u12 Z570 12) u28 28),(R (R u12 Z570 12) u28 28)⟩,⟨Z1385,(R (R Z5570 u48 48) u112 112),Z1385,Z1385⟩,⟨(R u12 Z2251 12),Z6937,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3447,(R Z7737 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R u7 Z723 7),(R Z5011 u102 102),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1592,(R Z5738 u102 102),Z1592,Z1592⟩,⟨(R Z2581 u58 58),Z7099,(R Z2581 u58 58),(R Z2581 u58 58)⟩,Z3641⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z4064,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R Z994 u28 28),Z5223,(R Z994 u28 28),(R Z994 u28 28)⟩,⟨Z1824,Z6766,Z1824,Z1824⟩,⟨(R (R u120 (R Z2929 u116 116) 120) u128 128),Z7309,(R (R u120 (R Z2929 u116 116) 120) u128 128),(R (R u120 (R Z2929 u116 116) 120) u128 128)⟩⟩,⟨⟨(R u71 Z364 71),Z4371,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1193,(R Z5462 u102 102),Z1193,Z1193⟩,⟨(R u71 Z2007 71),Z6864,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3255,(R Z7526 u28 28),Z3255,Z3255⟩⟩,⟨⟨Z638,Z4692,Z638,Z638⟩,⟨Z1447,(R Z5624 u107 107),Z1447,Z1447⟩,⟨Z2332,Z6976,Z2332,Z2332⟩,⟨Z3509,(R (R Z7766 u28 28) u116 116),Z3509,Z3509⟩⟩,⟨⟨(R Z782 u48 48),(R Z5059 u84 84),(R Z782 u48 48),(R Z782 u48 48)⟩,⟨Z1633,(R Z5816 u107 107),Z1633,Z1633⟩,⟨Z2635,Z7147,Z2635,Z2635⟩,Z3677⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32524 ok32524)
