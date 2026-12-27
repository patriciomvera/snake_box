import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1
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
private def s31822 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 14227767303) (lf 155653) (lf 155653)) (node (lf 90068884478223274941366282) (lf 8265096213702441074752) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5839167571) (lf 1130514568553513002) (lf 5839167571) (lf 5839167571)) (node (lf 16645021926) (lf 8781695123058330501190) (lf 16645021926) (lf 16645021926))) (node (node (lf 1433739) (lf 123155772080156) (lf 1433739) (lf 1433739)) (node (lf 97318457409680) (lf 8412724220483030745172) (lf 97318457409680) (lf 97318457409680)) (node (lf 9224371956933029609626) (lf 101166075904008) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3416479)) (node (node (lf 972878685320429716) (lf 9150566939844758159404) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 106115691323553) (lf 1035953267077333092) (lf 106115691323553) (lf 106115691323553)) (node (lf 13134604255219359170596) (lf 7969885229540465754124) (lf 13134604255219359170596) (lf 13134604255219359170596)) (lf 3522881)) (node (node (lf 12819095707) (lf 119855223881780) (lf 12819095707) (lf 12819095707)) (node (lf 15638012103) (lf 1130493676355878932) (lf 15638012103) (lf 15638012103)) (node (lf 15906726117) (lf 8781541981979301953572) (lf 15906726117) (lf 15906726117)) (lf 3506553))) (node (node (node (lf 1597603) (lf 123153758814219) (lf 1597603) (lf 1597603)) (node (lf 1417261) (lf 1026926276613275712) (lf 1417261) (lf 1417261)) (node (lf 12544308438262509879316) (lf 1103512762401538096) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 9445854497302812229816)) (node (node (lf 10805715085) (lf 1008900880973856812) (lf 10805715085) (lf 10805715085)) (node (lf 170432221659186) (lf 1117009264277127252) (lf 170432221659186) (lf 170432221659186)) (node (lf 1810645) (lf 118759604551688) (lf 1810645) (lf 1810645)) (lf 3293455)) (node (node (lf 120407194837147) (lf 1053936879261270060) (lf 120407194837147) (lf 120407194837147)) (node (lf 1663171) (lf 138002668888144) (lf 1663171) (lf 1663171)) (node (lf 15638257863) (lf 7305649325995941199894) (lf 15638257863) (lf 15638257863)) (lf 3539285)) (node (node (lf 15100813471) (lf 16643981364) (lf 15100813471) (lf 15100813471)) (node (lf 15772278987) (lf 1130514567211335702) (lf 15772278987) (lf 15772278987)) (node (lf 1076488969238724782) (lf 7305766433879904206896) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 3506559))) (node (node (node (lf 4899020805) (lf 94568469331996) (lf 4899020805) (lf 4899020805)) (node (lf 103915460010125) (lf 13422477384) (lf 103915460010125) (lf 103915460010125)) (node (lf 53332287348809) (lf 138003609010238) (lf 53332287348809) (lf 53332287348809)) (lf 1711434936395595868)) (node (node (lf 12013723795) (lf 8265006130714777223212) (lf 12013723795) (lf 12013723795)) (node (lf 9224218816401005428890) (lf 126452293746774) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 123710025179345) (lf 1044953867785797640) (lf 123710025179345) (lf 123710025179345)) (lf 3211553)) (node (node (lf 51129237069845) (lf 1008911876090232884) (lf 51129237069845) (lf 51129237069845)) (node (lf 1646725) (lf 138002265882632) (lf 1646725) (lf 1646725)) (node (lf 136904835915977) (lf 7305649331493499338784) (lf 136904835915977) (lf 136904835915977)) (lf 3391845)) (node (node (lf 1400995) (lf 954865381355978810) (lf 1400995) (lf 1400995)) (node (lf 1062970472298791052) (lf 1103472079396962336) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 2007219) (lf 1044939579503476798) (lf 2007219) (lf 2007219)) (lf 11543085067))) (node (node (node (lf 9887652997285959254020) (lf 864776898818342940) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1450159) (lf 1053952272424058952) (lf 1450159) (lf 1450159)) (node (lf 1117015867454554312) (lf 1103509466014089296) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 1720444884832141422)) (node (node (lf 1237015) (lf 8634031084182186917932) (lf 1237015) (lf 1237015)) (node (lf 106115691405487) (lf 9150639022727563657306) (lf 106115691405487) (lf 106115691405487)) (node (lf 7181475939) (lf 828747003226963980) (lf 7181475939) (lf 7181475939)) (lf 3522869)) (node (node (lf 8117414157133615939732) (lf 1053958868151468084) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 126457260597442) (lf 1103475376589717516) (lf 126457260597442) (lf 126457260597442)) (node (lf 109412288176133265261609002) (lf 855785095276511268) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3285391)) (node (node (lf 125355869642884) (lf 125356808634426) (lf 125355869642884) (lf 125355869642884)) (node (lf 16040714439) (lf 1130507971080994852) (lf 16040714439) (lf 16040714439)) (node (lf 958517) (lf 7674737351848366751806) (lf 958517) (lf 958517)) (lf 102260353220619)))) (node (node (node (node (lf 548883) (lf 128649974693899) (lf 548883) (lf 548883)) (node (lf 129204361732267) (lf 9150539929242110165056) (lf 129204361732267) (lf 129204361732267)) (node (lf 6107586627) (lf 1130531061228175402) (lf 6107586627) (lf 6107586627)) (lf 1693419988264583256)) (node (node (lf 1695919) (lf 1026906485403975708) (lf 1695919) (lf 1695919)) (node (lf 434227) (lf 1008922873220038740) (lf 434227) (lf 434227)) (node (lf 6241869909) (lf 972867685371379720) (lf 6241869909) (lf 6241869909)) (lf 3383707)) (node (node (lf 1269787) (lf 8634085127377715462188) (lf 1269787) (lf 1269787)) (node (lf 106115288670369) (lf 136354743648356) (lf 106115288670369) (lf 106115288670369)) (node (lf 15638241445) (lf 8560262104693537964044) (lf 15638241445) (lf 15638241445)) (lf 3227975)) (node (node (lf 14966841503) (lf 1117015860944044084) (lf 14966841503) (lf 14966841503)) (node (lf 15638077641) (lf 1130512368053829652) (lf 15638077641) (lf 15638077641)) (node (lf 15906676909) (lf 8560262117887677497380) (lf 15906676909) (lf 15906676909)) (lf 3375485))) (node (node (node (lf 2483101701) (lf 15704342539) (lf 2483101701) (lf 2483101701)) (node (lf 26941055082509) (lf 1053947874377547840) (lf 26941055082509) (lf 26941055082509)) (node (lf 14295916693) (lf 138001998348358) (lf 14295916693) (lf 14295916693)) (lf 1040507)) (node (node (lf 14027071633) (lf 94566456131628) (lf 14027071633) (lf 14027071633)) (node (lf 16644571321) (lf 14630469718) (lf 16644571321) (lf 16644571321)) (node (lf 123710025195679) (lf 936853181466918920) (lf 123710025195679) (lf 123710025195679)) (lf 3162391)) (node (node (lf 120407194820755) (lf 864793387331960884) (lf 120407194820755) (lf 120407194820755)) (node (lf 14161600707) (lf 137998775795720) (lf 14161600707) (lf 14161600707)) (node (lf 66527500755045) (lf 999895884366217238) (lf 66527500755045) (lf 66527500755045)) (lf 3490135)) (node (node (lf 106113677893777) (lf 7822284280641524072506) (lf 106113677893777) (lf 106113677893777)) (node (lf 129207314800843) (lf 1103472078994309146) (lf 129207314800843) (lf 129207314800843)) (node (lf 974899) (lf 7969885249331675054128) (lf 974899) (lf 974899)) (lf 864776894657298443))) (node (node (node (lf 106507) (lf 981870486713958428) (lf 106507) (lf 106507)) (node (lf 8707655931444491223180) (lf 981894678385999944) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 66526963769429) (lf 1130514570432561222) (lf 66526963769429) (lf 66526963769429)) (lf 2056381)) (node (node (lf 7748434236364146507923) (lf 864785694911365164) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12685107357) (lf 1032278) (lf 12685107357) (lf 12685107357)) (node (lf 123709890961617) (lf 6051198665889813790732) (lf 123709890961617) (lf 123709890961617)) (lf 3195179)) (node (node (lf 10478164982626875768844) (lf 105561572507700) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 1876181) (lf 16443490312) (lf 1876181) (lf 1876181)) (node (lf 128108541542600) (lf 1044936279357980704) (lf 128108541542600) (lf 128108541542600)) (lf 3539301)) (node (node (lf 15235113123) (lf 116560715481146) (lf 15235113123) (lf 15235113123)) (node (lf 7449747535) (lf 138001058627616) (lf 7449747535) (lf 7449747535)) (node (lf 2023603) (lf 122059079745606) (lf 2023603) (lf 2023603)) (lf 109955995041803))) (node (node (node (lf 10537246853) (lf 8634031075386093895708) (lf 10537246853) (lf 10537246853)) (node (lf 12819226795) (lf 981901273039814740) (lf 12819226795) (lf 12819226795)) (node (lf 12765696388745191374922) (lf 134705745477736) (lf 12765696388745191374922) (lf 12765696388745191374922)) (lf 14093884496544902529086)) (node (node (lf 10805764245) (lf 981879282807259180) (lf 10805764245) (lf 10805764245)) (node (lf 864796144299262110) (lf 8486529217773582450784) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 15772459235) (lf 828752500785184780) (lf 15772459235) (lf 15772459235)) (lf 3522871)) (node (node (lf 1302559) (lf 119852807929908) (lf 1302559) (lf 1302559)) (node (lf 48933703852103) (lf 1130507969470382092) (lf 48933703852103) (lf 48933703852103)) (node (lf 131407411765419) (lf 122058140057636) (lf 131407411765419) (lf 131407411765419)) (lf 3359091)) (node (node (lf 1884322) (lf 128655343566906) (lf 1884322) (lf 1884322)) (node (lf 53331750363153) (lf 1103496268921569316) (lf 53331750363153) (lf 53331750363153)) (node (lf 2023543) (lf 7969930293024530235454) (lf 2023543) (lf 2023543)) (lf 1053944576715079738)))) (node (node (node (node (lf 1204357) (lf 1053962166686400523) (lf 1204357) (lf 1204357)) (node (lf 102816082649251) (lf 12885606464) (lf 102816082649251) (lf 102816082649251)) (node (lf 14698569923) (lf 1130512369932877872) (lf 14698569923) (lf 14698569923)) (lf 141303956299961)) (node (node (lf 2214731789) (lf 136349911810076) (lf 2214731789) (lf 2214731789)) (node (lf 12550824083) (lf 9150611997831264501844) (lf 12550824083) (lf 12550824083)) (node (lf 6241820701) (lf 855780690384781320) (lf 6241820701) (lf 6241820701)) (lf 3260681)) (node (node (lf 50031738740763) (lf 8486529189186280128556) (lf 50031738740763) (lf 50031738740763)) (node (lf 9445602264933595545776) (lf 15436071014) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 108203214782563847118798918) (lf 999892585697067028) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3293515)) (node (node (lf 53330676293661) (lf 15301640244) (lf 53330676293661) (lf 53330676293661)) (node (lf 1663051) (lf 1130534358286712852) (lf 1663051) (lf 1663051)) (node (lf 69826438324303) (lf 1071957877793341482) (lf 69826438324303) (lf 69826438324303)) (lf 3473789))) (node (node (node (lf 11074117765) (lf 1138814) (lf 11074117765) (lf 11074117765)) (node (lf 11068532859376786243596) (lf 954873077937373256) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 47834326425623) (lf 118759604838488) (lf 47834326425623) (lf 47834326425623)) (lf 2056427)) (node (node (lf 1543675923) (lf 8264979109117012951084) (lf 1543675923) (lf 1543675923)) (node (lf 11585104751532957909018) (lf 15033172054) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 123160269275294) (lf 936857579513495560) (lf 123160269275294) (lf 123160269275294)) (lf 3195163)) (node (node (lf 8043492070650799079562) (lf 1026922976333217844) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1646787) (lf 137999715434504) (lf 1646787) (lf 1646787)) (node (lf 8121032807) (lf 1071957876451164182) (lf 8121032807) (lf 8121032807)) (lf 3490139)) (node (node (lf 15101075617) (lf 8486367067296275890234) (lf 15101075617) (lf 15101075617)) (node (lf 14027415693) (lf 138001058578458) (lf 14027415693) (lf 14027415693)) (node (lf 811091) (lf 999913478297354288) (lf 811091) (lf 811091)) (lf 85770362912779))) (node (node (node (lf 1155211) (lf 85770363109404) (lf 1155211) (lf 1155211)) (node (lf 1433647) (lf 9150593976835685220424) (lf 1433647) (lf 1433647)) (node (lf 15101272277) (lf 1103509465343000646) (lf 15101272277) (lf 15101272277)) (lf 2105533)) (node (node (lf 10182981046450943836164) (lf 8633977040986658373676) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 864795044787617948) (lf 123159932829786) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 9445746397716005191888) (lf 7010429357724455305228) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3457325)) (node (node (lf 103914386186389) (lf 1053952271081603124) (lf 103914386186389) (lf 103914386186389)) (node (lf 1630279) (lf 138004682096648) (lf 1630279) (lf 1630279)) (node (lf 61030211084331) (lf 8560262115688654241824) (lf 61030211084331) (lf 61030211084331)) (lf 3539303)) (node (node (lf 6778429477) (lf 1053944574500323386) (lf 6778429477) (lf 6778429477)) (node (lf 14027448523) (lf 1130517866417356832) (lf 14027448523) (lf 14027448523)) (node (lf 1859795) (lf 972891881070067792) (lf 1859795) (lf 1859795)) (lf 125351036878859))) (node (node (node (lf 385041) (lf 1026906483659030556) (lf 385041) (lf 385041)) (node (lf 16040583343) (lf 14227783764) (lf 16040583343) (lf 16040583343)) (node (lf 12765696388194831515674) (lf 1130534363923857512) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 141303889002688)) (node (node (lf 14563942551) (lf 11543429164) (lf 14563942551) (lf 14563942551)) (node (lf 35738356162593) (lf 126458870415456) (lf 35738356162593) (lf 35738356162593)) (node (lf 15772442819) (lf 7453250294686092181516) (lf 15772442819) (lf 15772442819)) (lf 3473723)) (node (node (lf 2080595991) (lf 704564) (lf 2080595991) (lf 2080595991)) (node (lf 48933166964745) (lf 1103500665357533196) (lf 48933166964745) (lf 48933166964745)) (node (lf 9224444023324234301610) (lf 7969849213937586257956) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3506547)) (node (node (lf 7046832165) (lf 12483280954) (lf 7046832165) (lf 7046832165)) (node (lf 14027448521) (lf 138003608797220) (lf 14027448521) (lf 14027448521)) (node (lf 991351) (lf 1044957172092174398) (lf 991351) (lf 991351)) (lf 1008911876090232843)))) (node (node (node (node (lf 1335435) (lf 119855223881739) (lf 1335435) (lf 1335435)) (node (lf 8633859947400709554314) (lf 8412724209487914467392) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 51133264076821) (lf 1130517867491098672) (lf 51133264076821) (lf 51133264076821)) (lf 141303956054201)) (node (node (lf 5435957257) (lf 900814488306352172) (lf 5435957257) (lf 5435957257)) (node (lf 11363716796102272647188) (lf 9150639019429028773972) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 14832853149) (lf 1044931877552914440) (lf 14832853149) (lf 14832853149)) (lf 3162383)) (node (node (lf 85232590957989897477251082) (lf 1026915281496997932) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 9445602263833815416992) (lf 16644030584) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 15638257891) (lf 999903580813508628) (lf 15638257891) (lf 15638257891)) (lf 3375445)) (node (node (lf 10805829789) (lf 126452293746740) (lf 10805829789) (lf 10805829789)) (node (lf 12175328519692063694858) (lf 1130500273559961622) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 131407344877774) (lf 972878686393663536) (lf 131407344877774) (lf 131407344877774)) (lf 3383707))) (node (node (node (lf 1351813) (lf 7822194192156302082076) (lf 1351813) (lf 1351813)) (node (lf 103915728511141) (lf 116561655005256) (lf 103915728511141) (lf 103915728511141)) (node (lf 1777753) (lf 1130512370872401982) (lf 1777753) (lf 1777753)) (lf 1007709)) (node (node (lf 10403094675) (lf 837764097147093036) (lf 10403094675) (lf 10403094675)) (node (lf 102816351084699) (lf 15301640278) (lf 102816351084699) (lf 102816351084699)) (node (lf 1585320401323098192) (lf 972891874627551240) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3473693)) (node (node (lf 1286173) (lf 102263037575220) (lf 1286173) (lf 1286173)) (node (lf 1876163) (lf 16443179016) (lf 1876163) (lf 1876163)) (node (lf 7047258185) (lf 7969885237237047148570) (lf 7047258185) (lf 7047258185)) (lf 3440993)) (node (node (lf 1351843) (lf 864793391492759610) (lf 1351843) (lf 1351843)) (node (lf 1941713) (lf 1130517866014703642) (lf 1941713) (lf 1941713)) (node (lf 2023669) (lf 8781623053369664536624) (lf 2023669) (lf 2023669)) (lf 954857684640038923))) (node (node (node (lf 1155085) (lf 8633913981795782049820) (lf 1155085) (lf 1155085)) (node (lf 4228243499) (lf 9150611991234194735176) (lf 4228243499) (lf 4228243499)) (node (lf 136904298930377) (lf 1130522267282505802) (lf 136904298930377) (lf 136904298930377)) (lf 1941725)) (node (node (lf 14295474325) (lf 954857684774584364) (lf 14295474325) (lf 14295474325)) (node (lf 8523358271) (lf 125358956118106) (lf 8523358271) (lf 8523358271)) (node (lf 9445746397715736690848) (lf 999880490532110348) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3391797)) (node (node (lf 121506840682637) (lf 116554004594740) (lf 121506840682637) (lf 121506840682637)) (node (lf 98531217821735768226848774) (lf 1130488178260787212) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 61030076801067) (lf 7010555471708161441828) (lf 61030076801067) (lf 61030076801067)) (lf 3457387)) (node (node (lf 94569074278532) (lf 981886981804605498) (lf 94569074278532) (lf 94569074278532)) (node (lf 13893198023) (lf 1130496975964553252) (lf 13893198023) (lf 13893198023)) (node (lf 2007157) (lf 122060287705176) (lf 2007157) (lf 2007157)) (lf 8456142859))) (node (node (node (lf 1302673) (lf 8265123215508996046876) (lf 1302673) (lf 1302673)) (node (lf 106114751783085) (lf 8634058127770183745620) (lf 106114751783085) (lf 106114751783085)) (node (lf 122610245001371) (lf 101165136265224) (lf 122610245001371) (lf 122610245001371)) (lf 3227907)) (node (node (lf 14564139157) (lf 8412697176895033917484) (lf 14564139157) (lf 14564139157)) (node (lf 106115691421873) (lf 136354475212896) (lf 106115691421873) (lf 106115691421873)) (node (lf 57731139264549) (lf 972878683977744396) (lf 57731139264549) (lf 57731139264549)) (lf 3375425)) (node (node (lf 10805829783) (lf 1026940568519524404) (lf 10805829783) (lf 10805829783)) (node (lf 57729796874249) (lf 1130485979774369812) (lf 57729796874249) (lf 57729796874249)) (node (lf 7315742821) (lf 7674737337554715590692) (lf 7315742821) (lf 7315742821)) (lf 3408249)) (node (node (lf 162734700527624) (lf 109964048269376) (lf 162734700527624) (lf 162734700527624)) (node (lf 15101206673) (lf 1130500274902138922) (lf 15101206673) (lf 15101206673)) (node (lf 7986798679) (lf 8560226107782356140102) (lf 7986798679) (lf 7986798679)) (lf 116554004594699))))) (node (node (node (node (node (lf 286725) (lf 14227767307) (lf 286725) (lf 286725)) (node (lf 90068884532267570048622602) (lf 8412670166292385923136) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 6107603027) (lf 1130517867088445482) (lf 6107603027) (lf 6107603027)) (node (lf 2039929) (lf 999917878491414608) (lf 2039929) (lf 2039929))) (node (node (lf 1695883) (lf 1008892086894460956) (lf 1695883) (lf 1695883)) (node (lf 105564995960976) (lf 8634085149367948017748) (lf 105564995960976) (lf 105564995960976)) (node (lf 9224362949183415074970) (lf 855774093314916360) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3449251)) (node (node (lf 118759605059732) (lf 981879285223211052) (lf 118759605059732) (lf 118759605059732)) (node (lf 141300197744817) (lf 128658162139236) (lf 141300197744817) (lf 141300197744817)) (node (lf 13134604257418382426148) (lf 8560181039900245147660) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3547567)) (node (node (lf 14966579355) (lf 1026943867054456884) (lf 14966579355) (lf 14966579355)) (node (lf 119311039013063) (lf 1130496974890811412) (lf 119311039013063) (lf 119311039013063)) (node (lf 1941739) (lf 8560199067492894195748) (lf 1941739) (lf 1941739)) (lf 3539321))) (node (node (node (lf 873787397950750852) (lf 15301640199) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 26941055131685) (lf 126456722931776) (lf 26941055131685) (lf 26941055131685)) (node (lf 12544308438262711230484) (lf 1130534360165761072) (lf 12544308438262711230484) (lf 12544308438262711230484)) (lf 9187586568371679461560)) (node (node (lf 11879456909) (lf 1053936877918650412) (lf 11879456909) (lf 11879456909)) (node (lf 1396180759832051734) (lf 1008926169741606998) (lf 1396180759832051734) (lf 1396180759832051734)) (node (lf 14832803997) (lf 14899675144) (lf 14832803997) (lf 14832803997)) (lf 3326223)) (node (node (lf 102814874558611) (lf 136350985551916) (lf 102814874558611) (lf 102814874558611)) (node (lf 1728707) (lf 138004682154094) (lf 1728707) (lf 1728707)) (node (lf 16040911047) (lf 8560027923010472411158) (lf 16040911047) (lf 16040911047)) (lf 3359063)) (node (node (lf 10805813393) (lf 1032244) (lf 10805813393) (lf 10805813393)) (node (lf 14698504387) (lf 138003608682518) (lf 14698504387) (lf 14698504387)) (node (lf 1007735) (lf 7969849220534656024624) (lf 1007735) (lf 1007735)) (lf 3539327))) (node (node (node (lf 4899086345) (lf 864776894657495068) (lf 4899086345) (lf 4899086345)) (node (lf 130303739076749) (lf 1117002666804428872) (lf 130303739076749) (lf 130303739076749)) (node (lf 66526963769431) (lf 1103509464806129726) (lf 66526963769431) (lf 66526963769431)) (lf 2105595)) (node (node (lf 14161207443) (lf 8412580083304722071596) (lf 14161207443) (lf 14161207443)) (node (lf 9224227823600260169882) (lf 1117021358502264918) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 141302345490641) (lf 5534689831825006821388) (lf 141302345490641) (lf 141302345490641)) (lf 3277089)) (node (node (lf 18143888187405) (lf 1026926274868150324) (lf 18143888187405) (lf 18143888187405)) (node (lf 15369674953) (lf 138002668584968) (lf 15369674953) (lf 15369674953)) (node (lf 136904835899593) (lf 7969732118148251156512) (lf 136904835899593) (lf 136904835899593)) (lf 3424613)) (node (node (lf 1466531) (lf 8265096210403906191418) (lf 1466531) (lf 1466531)) (node (lf 1695823) (lf 1130493677161185312) (lf 1695823) (lf 1695823)) (node (lf 2056439) (lf 1071961177267748926) (lf 2056439) (lf 2056439)) (lf 94566456066059))) (node (node (node (lf 95118293082253) (lf 109961632350236) (lf 95118293082253) (lf 95118293082253)) (node (lf 12819243183) (lf 136352864600136) (lf 12819243183) (lf 12819243183)) (node (lf 1794139) (lf 1130534362313244752) (lf 1794139) (lf 1794139)) (lf 14093884496544902529086)) (node (node (lf 47830836371475) (lf 116559775957036) (lf 47830836371475) (lf 47830836371475)) (node (lf 106115691405471) (lf 1053962168028708954) (lf 106115691405471) (lf 106115691405471)) (node (lf 6778806307) (lf 7010456379322219577356) (lf 6778806307) (lf 6778806307)) (lf 3359031)) (node (node (lf 8117414157133615939724) (lf 14227767348) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 126457663258823) (lf 1130496974353940492) (lf 126457663258823) (lf 126457663258823)) (node (lf 109412288167125515646877738) (lf 891813892295540772) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3309935)) (node (node (lf 15503581347) (lf 9150611983537613340730) (lf 15503581347) (lf 15503581347)) (node (lf 16040845519) (lf 1103490771363348516) (lf 16040845519) (lf 16040845519)) (node (lf 2040053) (lf 7969885257028256448574) (lf 2040053) (lf 2040053)) (lf 981886979388424203)))) (node (node (node (node (lf 548899) (lf 704523) (lf 548899) (lf 548899)) (node (lf 102815948431523) (lf 954868682575216704) (lf 102815948431523) (lf 102815948431523)) (node (lf 14698586323) (lf 1130534359763107882) (lf 14698586323) (lf 14698586323)) (lf 1693419988130267224)) (node (node (lf 927837191354318986) (lf 126454307012636) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 3959857203) (lf 8486529211176512684116) (lf 3959857203) (lf 3959857203)) (node (lf 6241869853) (lf 122056796831752) (lf 6241869853) (lf 6241869853)) (lf 3178761)) (node (node (lf 32437539397651) (lf 123156845821996) (lf 32437539397651) (lf 32437539397651)) (node (lf 141300197695665) (lf 15301853284) (lf 141300197695665) (lf 141300197695665)) (node (lf 9003074085041039229092) (lf 999881590580625428) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3260743)) (node (node (lf 8191210140627843104918) (lf 123153758814260) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 15638143177) (lf 1130514567077117972) (lf 15638143177) (lf 15638143177)) (node (lf 1941677) (lf 1044957170347343908) (lf 1941677) (lf 1941677)) (lf 3391869))) (node (node (node (lf 1409392645) (lf 16643981323) (lf 1409392645) (lf 1409392645)) (node (lf 11068262641749675245580) (lf 136352327729216) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 9003002018649834406036) (lf 138002266783818) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 1007723)) (node (node (lf 14027202705) (lf 7084387488397454164012) (lf 14027202705) (lf 14027202705)) (node (lf 1531963) (lf 1117012562409111638) (lf 1531963) (lf 1531963)) (node (lf 123160269373646) (lf 972881979022753800) (lf 123160269373646) (lf 123160269373646)) (lf 3211543)) (node (node (lf 120409073901723) (lf 954865381221548084) (lf 120409073901723) (lf 120409073901723)) (node (lf 15235342531) (lf 137999044263944) (lf 15235342531) (lf 15235342531)) (node (lf 57731273498697) (lf 936849887629803542) (lf 57731273498697) (lf 57731273498697)) (lf 3359067)) (node (node (lf 123705863938193) (lf 8043645209526441345082) (lf 123705863938193) (lf 123705863938193)) (node (lf 129207314768067) (lf 1130493676758532122) (lf 129207314768067) (lf 129207314768067)) (node (lf 1007715) (lf 999907980739133488) (lf 1007715) (lf 1007715)) (lf 85767678558219))) (node (node (node (lf 221195) (lf 1008892084880834588) (lf 221195) (lf 221195)) (node (lf 8707709976289488486540) (lf 8412724213885960978504) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 66526426865737) (lf 1103496271203270726) (lf 66526426865737) (lf 66526426865737)) (lf 2105589)) (node (node (lf 1220629) (lf 7822320301741961707564) (lf 1220629) (lf 1220629)) (node (lf 12953559213) (lf 136347898544214) (lf 12953559213) (lf 12953559213)) (node (lf 123709890896033) (lf 6272559594774731063308) (lf 123709890896033) (lf 123709890896033)) (lf 3244331)) (node (node (lf 88521223397525) (lf 954873077803057204) (lf 88521223397525) (lf 88521223397525)) (node (lf 1745029) (lf 16846143496) (lf 1745029) (lf 1745029)) (node (lf 136355080093896) (lf 999903581618815008) (lf 136355080093896) (lf 136355080093896)) (lf 3359079)) (node (node (lf 1351717) (lf 954865384040333370) (lf 1351717) (lf 1351717)) (node (lf 5302214727) (lf 1130507970812559392) (lf 5302214727) (lf 5302214727)) (node (lf 2056419) (lf 1044943977549987910) (lf 2056419) (lf 2056419)) (lf 116553870114827))) (node (node (node (lf 11610988677) (lf 116558702215196) (lf 11610988677) (lf 11610988677)) (node (lf 16040452267) (lf 1008922871206690900) (lf 16040452267) (lf 16040452267)) (node (lf 12765696388745191374874) (lf 138004280361064) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 17249018081)) (node (node (lf 12416376981) (lf 1008900880974135340) (lf 12416376981) (lf 12416376981)) (node (lf 105565935485086) (lf 125359358771296) (lf 105565935485086) (lf 105565935485086)) (node (lf 15369789603) (lf 7305649320498383061004) (lf 15369789603) (lf 15369789603)) (lf 3359035)) (node (node (lf 2214846491) (lf 123151745466420) (lf 2214846491) (lf 2214846491)) (node (lf 57729796874311) (lf 1130512367516958732) (lf 57729796874311) (lf 57729796874311)) (node (lf 129207851638955) (lf 1044936279626416164) (lf 129207851638955) (lf 129207851638955)) (lf 3391859)) (node (node (lf 1884334) (lf 9150639005135377612858) (lf 1884334) (lf 1884334)) (node (lf 12396644407632502259728) (lf 1130517866685792292) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 8523817079) (lf 999913479236878398) (lf 8523817079) (lf 8523817079)) (lf 12482723851)))) (node (node (node (node (lf 1335429) (lf 1053962168901124186) (lf 1335429) (lf 1335429)) (node (lf 129205167055019) (lf 105561572687936) (lf 129205167055019) (lf 129205167055019)) (node (lf 14698569875) (lf 1103492971191943216) (lf 14698569875) (lf 14698569875)) (lf 136905775456441)) (node (node (lf 3288473613) (lf 10470015004) (lf 3288473613) (lf 3288473613)) (node (lf 102266595197074) (lf 1026937271729553492) (lf 102266595197074) (lf 102266595197074)) (node (lf 15101305051) (lf 936845484885409800) (lf 15101305051) (lf 15101305051)) (lf 3178765)) (node (node (lf 50031738707987) (lf 8634103141776224976940) (lf 50031738707987) (lf 50031738707987)) (node (lf 9445602264933595545760) (lf 136355146301546) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 13208400242012188368994) (lf 828759098391920660) (lf 13208400242012188368994) (lf 13208400242012188368994)) (lf 3342667)) (node (node (lf 10625612834976808796176) (lf 1117018059967332404) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 58829979607107) (lf 1130488178931875862) (lf 58829979607107) (lf 58829979607107)) (node (lf 13503516619794991923246) (lf 855785096081817648) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3506557))) (node (node (node (lf 1155205) (lf 774704901304713244) (lf 1155205) (lf 1155205)) (node (lf 97318390292645) (lf 8265096218100487585864) (lf 97318390292645) (lf 97318390292645)) (node (lf 65426780905495) (lf 16846143672) (lf 65426780905495) (lf 65426780905495)) (lf 2056411)) (node (node (lf 1812111379) (lf 8412553061706957799468) (lf 1812111379) (lf 1812111379)) (node (lf 11585104751532957843482) (lf 1117015860944044118) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 122610177917086) (lf 972886377069330440) (lf 122610177917086) (lf 122610177917086)) (lf 3277083)) (node (node (lf 8043618172539944263818) (lf 1053944574500094004) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 14295834819) (lf 138000118136840) (lf 14295834819) (lf 14295834819)) (node (lf 7047274569) (lf 999903580947726358) (lf 7047274569) (lf 7047274569)) (lf 3539291)) (node (node (lf 8265006124671624773776) (lf 8633941019886220738618) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1663117) (lf 1130507970409906202) (lf 1663117) (lf 1663117)) (node (lf 811059) (lf 8560226095687728234544) (lf 811059) (lf 811059)) (lf 94561490010123))) (node (node (node (lf 1269899) (lf 7084387479601361141788) (lf 1269899) (lf 1269899)) (node (lf 3288719403) (lf 1008916276150272072) (lf 3288719403) (lf 3288719403)) (node (lf 136903762026697) (lf 1130531063107223622) (lf 136903762026697) (lf 136903762026697)) (lf 2007277)) (node (node (lf 10537312403) (lf 109962706092076) (lf 10537312403) (lf 10537312403)) (node (lf 1564735) (lf 9150593986731289870426) (lf 1564735) (lf 1564735)) (node (lf 8302034753247350751392) (lf 7305577262904345001996) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3522861)) (node (node (lf 103914386186381) (lf 13422362676) (lf 103914386186381) (lf 103914386186381)) (node (lf 56630687899719) (lf 1103463281961631756) (lf 56630687899719) (lf 56630687899719)) (node (lf 59930565173291) (lf 828755800930730020) (lf 59930565173291) (lf 59930565173291)) (lf 3359083)) (node (node (lf 55528894341157) (lf 12482953274) (lf 55528894341157) (lf 55528894341157)) (node (lf 14027448519) (lf 138003608764448) (lf 14027448519) (lf 14027448519)) (node (lf 1859763) (lf 122059750834256) (lf 1859763) (lf 1859763)) (lf 425991))) (node (node (node (lf 647215) (lf 10469687324) (lf 647215) (lf 647215)) (node (lf 1450033) (lf 1117009263874195540) (lf 1450033) (lf 1450033)) (node (lf 122610379350171) (lf 666609712007053320) (lf 122610379350171) (lf 122610379350171)) (lf 3187075)) (node (node (lf 14564139159) (lf 1116987273641639980) (lf 14564139159) (lf 14564139159)) (node (lf 175926223028272) (lf 128657893703776) (lf 175926223028272) (lf 175926223028272)) (node (lf 15772442787) (lf 999892585160196108) (lf 15772442787) (lf 15772442787)) (lf 3506491)) (node (node (lf 4228112411) (lf 136347495612468) (lf 4228112411) (lf 4228112411)) (node (lf 57729259986953) (lf 138003608600588) (lf 57729259986953) (lf 57729259986953)) (node (lf 9224435015574619766954) (lf 999903581887250468) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 3539315)) (node (node (lf 7046733833) (lf 1116994970625966138) (lf 7046733833) (lf 7046733833)) (node (lf 15101206735) (lf 1103509463061299236) (lf 15101206735) (lf 15101206735)) (node (lf 8523800679) (lf 8781695118660283990078) (lf 8523800679) (lf 8523800679)) (lf 12885426187)))) (node (node (node (node (lf 1597579) (lf 119856096591962) (lf 1597579) (lf 1597579)) (node (lf 8633913991695816810634) (lf 123158187999296) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 12544308438262711230546) (lf 1103500667773452336) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 136904835801273)) (node (node (lf 3288604689) (lf 954857684640104492) (lf 3288604689) (lf 3288604689)) (node (lf 1387172460461588500) (lf 1053958869493825620) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 15101305045) (lf 104465953177608) (lf 15101305045) (lf 15101305045)) (lf 3211535)) (node (node (lf 85232590957989897410068490) (lf 126455380754476) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1597507) (lf 137998776573974) (lf 1597507) (lf 1597507)) (node (lf 16040927463) (lf 999907978860085268) (lf 16040927463) (lf 16040927463)) (lf 3391829)) (node (node (lf 106113677910173) (lf 15704342580) (lf 106113677910173) (lf 106113677910173)) (node (lf 99740291233317385788735498) (lf 138001058545686) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131407344877742) (lf 122058140155952) (lf 131407344877742) (lf 131407344877742)) (lf 3408255))) (node (node (node (lf 73735) (lf 8043555121041219354652) (lf 73735) (lf 73735)) (node (lf 97318390243469) (lf 9150539933640156676168) (lf 97318390243469) (lf 97318390243469)) (node (lf 53332287348821) (lf 1130514569895690302) (lf 53332287348821) (lf 53332287348821)) (lf 958573)) (node (node (lf 12013707411) (lf 7822284272944942678060) (lf 12013707411) (lf 12013707411)) (node (lf 9224227824150620029098) (lf 1117018059967332438) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1585320401323098144) (lf 122059749982216) (lf 1585320401323098144) (lf 1585320401323098144)) (lf 3490077)) (node (node (lf 18143888236565) (lf 954868679756480564) (lf 18143888236565) (lf 18143888236565)) (node (lf 15369674947) (lf 16845832200) (lf 15369674947) (lf 15369674947)) (node (lf 8121032777) (lf 8560181047596826542106) (lf 8121032777) (lf 8121032777)) (lf 3490145)) (node (node (lf 11476967587) (lf 8633977048683239768122) (lf 11476967587) (lf 11476967587)) (node (lf 1712269) (lf 138003608715290) (lf 1712269) (lf 1712269)) (node (lf 2056437) (lf 936853188446388286) (lf 2056437) (lf 2056437)) (lf 94563771711499))) (node (node (node (lf 80999653353768227677749252) (lf 102265050841116) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7449468971) (lf 126457259802696) (lf 7449468971) (lf 7449468971)) (node (lf 15101272265) (lf 138003609108554) (lf 15101272265) (lf 15101272265)) (lf 1941693)) (node (node (lf 14295408773) (lf 8043735273822407524396) (lf 14295408773) (lf 14295408773)) (node (lf 8523341883) (lf 1026940570264436826) (lf 8523341883) (lf 8523341883)) (node (lf 9445746396616225063072) (lf 8559955859918876213260) (lf 9445746396616225063072) (lf 9445746396616225063072)) (lf 3424565)) (node (node (lf 103914386137229) (lf 981901273039798324) (lf 103914386137229) (lf 103914386137229)) (node (lf 127007486189767) (lf 1130491476795719692) (lf 127007486189767) (lf 127007486189767)) (node (lf 61030076604459) (lf 7305703376888051138596) (lf 61030076604459) (lf 61030076604459)) (lf 3506539)) (node (node (lf 125355869642914) (lf 8634085135074296856634) (lf 125355869642914) (lf 125355869642914)) (node (lf 14966972619) (lf 1103478676735262756) (lf 14966972619) (lf 14966972619)) (node (lf 991349) (lf 1044953873154637912) (lf 991349) (lf 991349)) (lf 864793387331960843))) (node (node (node (lf 1433745) (lf 8412697168098940895260) (lf 1433745) (lf 1433745)) (node (lf 106114751766673) (lf 119860995244116) (lf 106114751766673) (lf 106114751766673)) (node (lf 120410684874907) (lf 891795194289242120) (lf 120410684874907) (lf 120410684874907)) (lf 3293443)) (node (node (lf 14564139169) (lf 8486484153190006341676) (lf 14564139169) (lf 14564139169)) (node (lf 106115691389105) (lf 15033417824) (lf 106115691389105) (lf 106115691389105)) (node (lf 59930162520101) (lf 1044936278015803404) (lf 59930162520101) (lf 59930162520101)) (lf 3408193)) (node (node (lf 12819112095) (lf 1053962166686400564) (lf 12819112095) (lf 12819112095)) (node (lf 57730333745161) (lf 1130488178797658132) (lf 57730333745161) (lf 57730333745161)) (node (lf 7315742765) (lf 7969885242734605287460) (lf 7315742765) (lf 7315742765)) (lf 3424633)) (node (node (lf 1400875) (lf 900825487046672448) (lf 1400875) (lf 1400875)) (node (lf 123709085524113) (lf 138001058709546) (lf 123709085524113) (lf 123709085524113)) (node (lf 974951) (lf 999917877820325958) (lf 974951) (lf 974951)) (lf 981901273039798283))))) (node (node (node (node (node (lf 548869) (lf 116556688949259) (lf 548869) (lf 548869)) (node (lf 90068884532267569981440010) (lf 8486457142587358347328) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 6107619411) (lf 138003608846378) (lf 6107619411) (lf 6107619411)) (node (lf 13872496543863466164312) (lf 8560262142076933308496) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1433759) (lf 8486529180390187106332) (lf 1433759) (lf 1433759)) (node (lf 105564995944592) (lf 123159530176596) (lf 105564995944592) (lf 105564995944592)) (node (lf 1810525) (lf 891802890870751240) (lf 1810525) (lf 1810525)) (lf 3514795)) (node (node (lf 118759605141654) (lf 8412724198492798189612) (lf 118759605141654) (lf 118759605141654)) (node (lf 106115557171377) (lf 9150639028225121796196) (lf 106115557171377) (lf 106115557171377)) (node (lf 13134604257418583777316) (lf 999910177346502668) (lf 13134604257418583777316) (lf 13134604257418583777316)) (lf 3162439)) (node (node (lf 12819095703) (lf 1053965465221333044) (lf 12819095703) (lf 12819095703)) (node (lf 128107132035271) (lf 1130500273425743892) (lf 128107132035271) (lf 128107132035271)) (node (lf 15906726061) (lf 7969930278730879074340) (lf 15906726061) (lf 15906726061)) (lf 3187075))) (node (node (node (lf 872488965) (lf 15301640203) (lf 872488965) (lf 872488965)) (node (lf 26941055131661) (lf 1035933475868033088) (lf 26941055131661) (lf 26941055131661)) (node (lf 14564368595) (lf 134702926594110) (lf 14564368595) (lf 14564368595)) (lf 9445854496202495295672)) (node (node (lf 14026940557) (lf 11543150636) (lf 14026940557) (lf 14026940557)) (node (lf 170432221560854) (lf 1026940568519524438) (lf 170432221560854) (lf 170432221560854)) (node (lf 1810589) (lf 127555697704968) (lf 1810589) (lf 1810589)) (lf 3195157)) (node (node (lf 120407060603027) (lf 11543756844) (lf 120407060603027) (lf 120407060603027)) (node (lf 1859779) (lf 137998104625160) (lf 1859779) (lf 1859779)) (node (lf 9076870068535266394310) (lf 828759098526138390) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3408215)) (node (node (lf 12953329821) (lf 136347898544180) (lf 12953329821) (lf 12953329821)) (node (lf 15772246211) (lf 1130534358420930582) (lf 15772246211) (lf 15772246211)) (node (lf 974947) (lf 999903582692556848) (lf 974947) (lf 974947)) (lf 774704900767711243))) (node (node (node (lf 9740205138888510980100) (lf 954848888547082268) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 6936768500368374268044) (lf 109959619199048) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 66526426882121) (lf 1130531062570352702) (lf 66526426882121) (lf 66526426882121)) (lf 2056429)) (node (node (lf 12013756563) (lf 8633941012189639344172) (lf 12013756563) (lf 12013756563)) (node (lf 12953559227) (lf 128651317035094) (lf 12953559227) (lf 12953559227)) (node (lf 123710025113761) (lf 5682263784414951669772) (lf 123710025113761) (lf 123710025113761)) (lf 3408169)) (node (node (lf 10478164982626875817996) (lf 1035933474257109044) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 14295834757) (lf 134704670638088) (lf 14295834757) (lf 14295834757)) (node (lf 1117020816129425608) (lf 8560027928508030550048) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3457381)) (node (node (lf 1859747) (lf 8412670162993851039802) (lf 1859747) (lf 1859747)) (node (lf 5436465227) (lf 1130496975696117792) (lf 5436465227) (lf 5436465227)) (node (lf 2023651) (lf 936857586492899398) (lf 2023651) (lf 2023651)) (lf 102258474123275))) (node (node (node (lf 10537279629) (lf 954848888681562140) (lf 10537279629) (lf 10537279629)) (node (lf 16040468655) (lf 13422805064) (lf 16040468655) (lf 16040468655)) (node (lf 51133398212635) (lf 138003609223256) (lf 51133398212635) (lf 51133398212635)) (lf 1720444884832141374)) (node (node (lf 10256777031044682629126) (lf 9150539918246993887276) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 105565935583406) (lf 136354072559706) (lf 105565935583406) (lf 105565935583406)) (node (lf 7181492323) (lf 7453178237092054122508) (lf 7181492323) (lf 7181492323)) (lf 3408183)) (node (node (lf 8117414155484147122316) (lf 1117009263874179124) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 126457663250626) (lf 1103478675124649996) (lf 126457663250626) (lf 126457663250626)) (node (lf 109412288176132714901618730) (lf 936849888569327652) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (lf 3342703)) (node (node (lf 1425570) (lf 1026922978078392378) (lf 1425570) (lf 1425570)) (node (lf 1712209) (lf 1130512369127571492) (lf 1712209) (lf 1712209)) (node (lf 2007269) (lf 999907981678657598) (lf 2007269) (lf 2007269)) (lf 981886982677020730)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8456421387) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 129204227498147) (lf 1008911876090413120) (lf 129204227498147) (lf 129204227498147)) (node (lf 14295916739) (lf 1130507971886301232) (lf 14295916739) (lf 14295916739)) (lf 141303956300009)) (node (node (lf 1187857) (lf 128653330300956) (lf 1187857) (lf 1187857)) (node (lf 483379) (lf 8634103163766457532500) (lf 483379) (lf 483379)) (node (lf 6510321749) (lf 1044925280483049480) (lf 6510321749) (lf 6510321749)) (lf 3211529)) (node (node (lf 50029725442067) (lf 9150593961442522431532) (lf 50029725442067) (lf 50029725442067)) (node (lf 141300197630113) (lf 128658296356966) (lf 141300197630113) (lf 141300197630113)) (node (lf 1892455) (lf 828752501322055700) (lf 1892455) (lf 1892455)) (lf 3342663)) (node (node (lf 1318945) (lf 1035953265466703924) (lf 1318945) (lf 1318945)) (node (lf 128107668971721) (lf 1130517865612050452) (lf 128107668971721) (lf 128107668971721)) (node (lf 1957999) (lf 828759099868315690) (lf 1957999) (lf 1957999)) (lf 3416479))) (node (node (node (lf 2483200005) (lf 16644137080) (lf 2483200005) (lf 2483200005)) (node (lf 11068532859376786292772) (lf 12885934144) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 48934106587207) (lf 138002669437008) (lf 48934106587207) (lf 48934106587207)) (lf 1007707)) (node (node (lf 936845490254913676) (lf 7822257251347178405932) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 34638576050203) (lf 119855223881814) (lf 34638576050203) (lf 34638576050203)) (node (lf 123160269373598) (lf 122058541875208) (lf 123160269373598) (lf 123160269373598)) (lf 3227927)) (node (node (lf 120409073868947) (lf 981886979388424244) (lf 120409073868947) (lf 120409073868947)) (node (lf 14161633475) (lf 137999446966280) (lf 14161633475) (lf 14161633475)) (node (lf 7047274597) (lf 122058139942934) (lf 7047274597) (lf 7047274597)) (lf 3391835)) (node (node (lf 123708011454621) (lf 8265006138411358617658) (lf 123708011454621) (lf 123708011454621)) (node (lf 8634058124478159274122) (lf 1130496975293464602) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1007699) (lf 8560181059691454447664) (lf 1007699) (lf 1007699)) (lf 981870486713761803))) (node (node (node (lf 352267) (lf 1026906483658752028) (lf 352267) (lf 352267)) (node (lf 8707709974640019669132) (lf 8634085142770878251080) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 66526963769417) (lf 1130517868967493702) (lf 66526963769417) (lf 66526963769417)) (lf 2105581)) (node (node (lf 46732801122323) (lf 900814489246040108) (lf 46732801122323) (lf 46732801122323)) (node (lf 12953559197) (lf 8412724223781565628506) (lf 12953559197) (lf 12953559197)) (node (lf 141302345441489) (lf 6493920523659648335884) (lf 141302345441489) (lf 141302345441489)) (lf 3309867)) (node (node (lf 88521223397517) (lf 109956934729780) (lf 88521223397517) (lf 88521223397517)) (node (lf 1876101) (lf 134705744510984) (lf 1876101) (lf 1876101)) (node (lf 136355080077512) (lf 8560181050895361425440) (lf 136355080077512) (lf 136355080077512)) (lf 3424615)) (node (node (lf 3557138469) (lf 1008908577555529786) (lf 3557138469) (lf 3557138469)) (node (lf 7449731147) (lf 1130512368859136032) (lf 7449731147) (lf 7449731147)) (node (lf 2056403) (lf 1071965575314260038) (lf 2056403) (lf 2056403)) (lf 5771788299))) (node (node (node (lf 11611119757) (lf 954848891365916700) (lf 11611119757) (lf 11611119757)) (node (lf 1564847) (lf 1026937269984608340) (lf 1564847) (lf 1564847)) (node (lf 12765696388745191309338) (lf 138004683014254) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 17249018049)) (node (node (lf 14563860629) (lf 1026915279752052780) (lf 14563860629) (lf 14563860629)) (node (lf 105015844126878) (lf 9150612004428334268512) (lf 105015844126878) (lf 105015844126878)) (node (lf 15772475619) (lf 8560027917512914272268) (lf 15772475619) (lf 15772475619)) (lf 3391803)) (node (node (lf 2214846487) (lf 125351037157428) (lf 2214846487) (lf 2214846487)) (node (lf 44535120453641) (lf 1130514566540247052) (lf 44535120453641) (lf 44535120453641)) (node (lf 9224444023324234498250) (lf 1071957877390688292) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 3424627)) (node (node (lf 15436464290) (lf 1053944575842664506) (lf 15436464290) (lf 15436464290)) (node (lf 1513254010252492816) (lf 1103500666968145956) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 8121147495) (lf 999917877283455038) (lf 8121147495) (lf 8121147495)) (lf 954868679756480523)))) (node (node (node (node (lf 1597573) (lf 14630469643) (lf 1597573) (lf 1597573)) (node (lf 129205167022243) (lf 119859653066816) (lf 129205167022243) (lf 129205167022243)) (node (lf 981901281160872082) (lf 1130514568956166192) (lf 981901281160872082) (lf 981901281160872082)) (lf 141303956185305)) (node (node (lf 2214731785) (lf 1116978477951549468) (lf 2214731785) (lf 2214731785)) (node (lf 1387172460461703204) (lf 126458065109076) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 14832853205) (lf 972874282441244680) (lf 14832853205) (lf 14832853205)) (lf 3195149)) (node (node (lf 85231410240267290920763402) (lf 125355869110316) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 9445602264933595480224) (lf 15704506474) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 13208400238713586335814) (lf 999895884231999508) (lf 13208400238713586335814) (lf 13208400238713586335814)) (lf 3178833)) (node (node (lf 10625756950164884652048) (lf 125352782102580) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 12175256455500754599946) (lf 1130493676490096662) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 131407411994831) (lf 891813893100847152) (lf 131407411994831) (lf 131407411994831)) (lf 3539325))) (node (node (node (lf 11074183301) (lf 6862963500321660567580) (lf 11074183301) (lf 11074183301)) (node (lf 97318390292621) (lf 8412670170690432434248) (lf 97318390292621) (lf 97318390292621)) (node (lf 12618104419557713788998) (lf 134705745166440) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 2056379)) (node (node (lf 1812127763) (lf 8633913990591875072044) (lf 1812127763) (lf 1812127763)) (node (lf 11585104749883086422042) (lf 123153758814294) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1843297) (lf 122059078811656) (lf 1843297) (lf 1843297)) (lf 3375389)) (node (node (lf 8043618171440365453450) (lf 12482723892) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 15369576643) (lf 134701985955848) (lf 15369576643) (lf 15369576643)) (node (lf 66527500738633) (lf 8560145016600784257046) (lf 66527500738633) (lf 66527500738633)) (lf 3318163)) (node (node (lf 1335331) (lf 105565599039546) (lf 1335331) (lf 1335331)) (node (lf 15906463885) (lf 1130512368456482842) (lf 15906463885) (lf 15906463885)) (node (lf 679987) (lf 999917876343930928) (lf 679987) (lf 679987)) (lf 837764092583575563))) (node (node (node (lf 1400971) (lf 837755298369716252) (lf 1400971) (lf 1400971)) (node (lf 4228259887) (lf 8486529204579442917448) (lf 4228259887) (lf 4228259887)) (node (lf 14564368585) (lf 1130534361642156102) (lf 14564368585) (lf 14564368585)) (lf 2007261)) (node (node (lf 14295408787) (lf 9150485875051465343020) (lf 14295408787) (lf 14295408787)) (node (lf 4362592315) (lf 1008926171754922074) (lf 4362592315) (lf 4362592315)) (node (lf 9445746397716005191840) (lf 7453151215494289850380) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3309873)) (node (node (lf 88521223348365) (lf 1117002666804314164) (lf 88521223348365) (lf 88521223348365)) (node (lf 98530627489893313900199942) (lf 1130484879725854732) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 59930564976683) (lf 7305676355290286866468) (lf 59930564976683) (lf 59930564976683)) (lf 3391851)) (node (node (lf 125905692565667) (lf 8634058113476532584506) (lf 125905692565667) (lf 125905692565667)) (node (lf 14966989007) (lf 1130534359092019232) (lf 14966989007) (lf 14966989007)) (node (lf 1728691) (lf 1044949475108126800) (lf 1728691) (lf 1728691)) (lf 425995))) (node (node (node (lf 81605370723245044590002182) (lf 1116978477548617756) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 4362477613) (lf 116556688965716) (lf 4362477613) (lf 4362477613)) (node (lf 121510733373595) (lf 972854491231649800) (lf 121510733373595) (lf 121510733373595)) (lf 3195139)) (node (node (lf 12416458901) (lf 94566456410156) (lf 12416458901) (lf 12416458901)) (node (lf 175926223028256) (lf 9150639026026098540640) (lf 175926223028256) (lf 175926223028256)) (node (lf 1876069) (lf 828759097855049740) (lf 1876069) (lf 1876069)) (lf 3522875)) (node (node (lf 4228112407) (lf 8456421428) (lf 4228112407) (lf 4228112407)) (node (lf 57730333810761) (lf 1103509461450686476) (lf 57730333810761) (lf 57730333810761)) (node (lf 9224444022773874507946) (lf 8560145024297365651492) (lf 9224444022773874507946) (lf 9224444022773874507946)) (lf 3252619)) (node (node (lf 7046832137) (lf 7822320312737077985344) (lf 7046832137) (lf 7046832137)) (node (lf 15101206729) (lf 1044925281758674980) (lf 15101206729) (lf 15101206729)) (node (lf 8523800663) (lf 7969930297422576746566) (lf 8523800663) (lf 8523800663)) (lf 981894675969933323)))) (node (node (node (node (lf 1335443) (lf 1053965467436007520) (lf 1335443) (lf 1335443)) (node (lf 8633913990596238000266) (lf 1008911878103760960) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 102762974726248130400632852) (lf 138003608895536) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 9445854497302812360920)) (node (node (lf 5436088337) (lf 94563771777068) (lf 5436088337) (lf 5436088337)) (node (lf 4228276247) (lf 136353669906516) (lf 4228276247) (lf 4228276247)) (node (lf 1843421) (lf 108863999754248) (lf 1843421) (lf 1843421)) (lf 3244303)) (node (node (lf 87421711769747) (lf 128654404042796) (lf 87421711769747) (lf 87421711769747)) (node (lf 5033746499) (lf 134701181263908) (lf 5033746499) (lf 5033746499)) (node (lf 135805324288199) (lf 999917874464882708) (lf 135805324288199) (lf 135805324288199)) (lf 3424597)) (node (node (lf 123705863954589) (lf 1117021358502264884) (lf 123705863954589) (lf 123705863954589)) (node (lf 13893198019) (lf 1130507970141470742) (lf 13893198019) (lf 13893198019)) (node (lf 131407344681134) (lf 1044936280431722544) (lf 131407344681134) (lf 131407344681134)) (lf 3441023))) (node (node (node (lf 188423) (lf 8412490002516081475612) (lf 188423) (lf 188423)) (node (lf 130304007577765) (lf 954873080621727816) (lf 130304007577765) (lf 130304007577765)) (node (lf 48934106603593) (lf 1130517868430622782) (lf 48934106603593) (lf 48934106603593)) (lf 958557)) (node (node (lf 14161191059) (lf 864785692227010604) (lf 14161191059) (lf 14161191059)) (node (lf 9224227824150620029082) (lf 125352782102614) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 12986944727638820388896) (lf 1044949469739221000) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3522845)) (node (node (lf 18143888236557) (lf 105558888153140) (lf 18143888236557) (lf 18143888236557)) (node (lf 1745097) (lf 138001460477960) (lf 1745097) (lf 1745097)) (node (lf 136904835916005) (lf 999917874867535898) (lf 136904835916005) (lf 136904835916005)) (lf 3514795)) (node (node (lf 12013838499) (lf 109963645616186) (lf 12013838499) (lf 12013838499)) (node (lf 15906513037) (lf 1103509462390210586) (lf 15906513037) (lf 15906513037)) (node (lf 2007267) (lf 972881985465417790) (lf 2007267) (lf 2007267)) (lf 981879282806915083))) (node (node (node (lf 9887580933094851559428) (lf 837755301054070812) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 7449600047) (lf 1035937873914544200) (lf 7449600047) (lf 7449600047)) (node (lf 16711950553) (lf 1130534361910591562) (lf 16711950553) (lf 16711950553)) (lf 1810621)) (node (node (lf 117108525670533) (lf 8265096202707324796972) (lf 117108525670533) (lf 117108525670533)) (node (lf 8523341871) (lf 126458467762266) (lf 8523341871) (lf 8523341871)) (node (lf 1859683) (lf 8781316788803793485836) (lf 1859683) (lf 1859683)) (lf 3473717)) (node (node (lf 6936696433977169445004) (lf 1008922871206674484) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 113263121064130) (lf 1103472078054785036) (lf 113263121064130) (lf 113263121064130)) (node (lf 58830516477995) (lf 7674638258362913259556) (lf 58830516477995) (lf 58830516477995)) (lf 3539307)) (node (node (lf 1026915284114751620) (lf 123157785346106) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 16040714443) (lf 792723702625468452) (lf 16040714443) (lf 16040714443)) (node (lf 958565) (lf 1071975470918910040) (lf 958565) (lf 958565)) (lf 900822184887795723))) (node (node (node (lf 1695889) (lf 119857237147676) (lf 1695889) (lf 1695889)) (node (lf 864788446912544912) (lf 9150566961834990714964) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 9224371956933029675210) (lf 738678302235164680) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3318163)) (node (node (lf 101165808402580) (lf 8634058105779951190060) (lf 101165808402580) (lf 101165808402580)) (node (lf 106115691389089) (lf 1117015861346893920) (lf 106115691389089) (lf 106115691389089)) (node (lf 13134604257418583777378) (lf 1071957875780075532) (lf 13134604257418583777378) (lf 13134604257418583777378)) (lf 3440961)) (node (node (lf 14966595743) (lf 14630469684) (lf 14966595743) (lf 14966595743)) (node (lf 14027399367) (lf 1130491477332590612) (lf 14027399367) (lf 14027399367)) (node (lf 7315693613) (lf 999907979933827108) (lf 7315693613) (lf 7315693613)) (lf 3449251)) (node (node (lf 58827831877675) (lf 954868679890862144) (lf 58827831877675) (lf 58827831877675)) (node (lf 1008921229322158224) (lf 1130507971483648042) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 974935) (lf 8560262136579375169606) (lf 974935) (lf 974935)) (lf 1026937269984591883))))) (node (node (node (node (node (lf 286739) (lf 119852807929867) (lf 286739) (lf 286739)) (node (lf 102816082665643) (lf 116561118134336) (lf 102816082665643) (lf 102816082665643)) (node (lf 5839151171) (lf 1103509463463952426) (lf 5839151171) (lf 5839151171)) (lf 1693419988264583272)) (node (node (lf 1695903) (lf 125354795368476) (lf 1695903) (lf 1695903)) (node (lf 1466419) (lf 9150593983432754987092) (lf 1466419) (lf 1466419)) (node (lf 6510321755) (lf 936838887815544840) (lf 6510321755) (lf 6510321755)) (lf 3547567)) (node (node (lf 118759605141652) (lf 8486511174787770613804) (lf 118759605141652) (lf 118759605141652)) (node (lf 106115557105825) (lf 1053967665586847844) (lf 106115557105825) (lf 106115557105825)) (node (lf 15369789605) (lf 7969930265536739541004) (lf 15369789605) (lf 15369789605)) (lf 3211591)) (node (node (lf 14966579351) (lf 15033172020) (lf 14966579351) (lf 14966579351)) (node (lf 14564335817) (lf 1130507970007253012) (lf 14564335817) (lf 14564335817)) (node (lf 1941733) (lf 999917875538624548) (lf 1941733) (lf 1941733)) (lf 3219847))) (node (node (node (lf 1409359877) (lf 15435874315) (lf 1409359877) (lf 1409359877)) (node (lf 24741897609229) (lf 128655746220096) (lf 24741897609229) (lf 24741897609229)) (node (lf 14832804051) (lf 138001461477438) (lf 14832804051) (lf 14832804051)) (lf 2056315)) (node (node (lf 11879587985) (lf 1116987273641361452) (lf 11879587985) (lf 11879587985)) (node (lf 16711688377) (lf 1053962166686400598) (lf 16711688377) (lf 16711688377)) (node (lf 123710025195727) (lf 891817184522125320) (lf 123710025195727) (lf 123710025195727)) (lf 3227925)) (node (node (lf 120409073885339) (lf 1116987274044571692) (lf 120409073885339) (lf 120409073885339)) (node (lf 13624729795) (lf 137998641561608) (lf 13624729795) (lf 13624729795)) (node (lf 1908841) (lf 7010555464011580047382) (lf 1908841) (lf 1908841)) (lf 3424599)) (node (node (lf 15100813469) (lf 7379562422871689527354) (lf 15100813469) (lf 15100813469)) (node (lf 15772377291) (lf 1130491477735243802) (lf 15772377291) (lf 15772377291)) (node (lf 974931) (lf 8560145030894435418160) (lf 974931) (lf 974931)) (lf 837755296490422283))) (node (node (node (lf 1138699) (lf 85767678754844) (lf 1138699) (lf 1138699)) (node (lf 8707709976289488486564) (lf 119860189937736) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 53332287332425) (lf 1130534361105285182) (lf 53332287332425) (lf 53332287332425)) (lf 2056413)) (node (node (lf 14161240211) (lf 105564659515436) (lf 14161240211) (lf 14161240211)) (node (lf 12685107373) (lf 16643981398) (lf 12685107373) (lf 12685107373)) (node (lf 141302345490593) (lf 5903624713299868942348) (lf 141302345490593) (lf 141302345490593)) (lf 3457321)) (node (node (lf 10478164980977407000588) (lf 12885426228) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 15369576581) (lf 138003205521416) (lf 15369576581) (lf 15369576581)) (node (lf 136355080093924) (lf 972878685319921696) (lf 136355080093924) (lf 136355080093924)) (lf 3506533)) (node (node (lf 12013887651) (lf 8634031091878768312378) (lf 12013887651) (lf 12013887651)) (node (lf 5436465223) (lf 1130500274231050272) (lf 5436465223) (lf 5436465223)) (node (lf 2023635) (lf 972886383511928902) (lf 2023635) (lf 2023635)) (lf 105557411659787))) (node (node (node (lf 11611021453) (lf 8412670146501176623132) (lf 11611021453) (lf 11611021453)) (node (lf 1433771) (lf 1117002667207360584) (lf 1433771) (lf 1433771)) (node (lf 50033349713947) (lf 1103509466550960216) (lf 50033349713947) (lf 50033349713947)) (lf 1720444884832075838)) (node (node (lf 10604437650) (lf 954857687458938924) (lf 10604437650) (lf 10604437650)) (node (lf 105565935583390) (lf 14630764634) (lf 105565935583390) (lf 105565935583390)) (node (lf 15504023779) (lf 999883789067042828) (lf 15504023779) (lf 15504023779)) (lf 3424567)) (node (node (lf 8117414157133615890572) (lf 116556688949300) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1646665) (lf 1130500272888872972) (lf 1646665) (lf 1646665)) (node (lf 131407411962027) (lf 972878685588357156) (lf 131407411962027) (lf 131407411962027)) (lf 3482023)) (node (node (lf 15436464290) (lf 1035930177333149754) (lf 15436464290) (lf 15436464290)) (node (lf 53331750412361) (lf 1130514568150859812) (lf 53331750412361) (lf 53331750412361)) (node (lf 2007253) (lf 8560181067388035842110) (lf 2007253) (lf 2007253)) (lf 1026922976333217803)))) (node (node (node (node (lf 1138821) (lf 1026940568519524363) (lf 1138821) (lf 1138821)) (node (lf 129205167038635) (lf 1026926274868330560) (lf 129205167038635) (lf 129205167038635)) (node (lf 14295916691) (lf 1103490772168654896) (lf 14295916691) (lf 14295916691)) (lf 141303956299993)) (node (node (lf 1140957193) (lf 1053928083168247836) (lf 1140957193) (lf 1140957193)) (node (lf 12550824099) (lf 125358553464916) (lf 12550824099) (lf 12550824099)) (node (lf 6510321693) (lf 101166881308680) (lf 6510321693) (lf 6510321693)) (lf 3227913)) (node (node (lf 50031738724379) (lf 1008900882987483180) (lf 50031738724379) (lf 50031738724379)) (node (lf 7121298999747529801888) (lf 136354877866086) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 61029942616135) (lf 8560027921910960783380) (lf 61029942616135) (lf 61029942616135)) (lf 3195211)) (node (node (lf 53328528777233) (lf 1053967664244621364) (lf 53328528777233) (lf 53328528777233)) (node (lf 1044953874766045382) (lf 138003608666132) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 69826438324327) (lf 972878685991010346) (lf 69826438324327) (lf 69826438324327)) (lf 3441021))) (node (node (node (lf 10000375941) (lf 1032203) (lf 10000375941) (lf 10000375941)) (node (lf 11068532857727317475340) (lf 1116998269160849472) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 48934106488855) (lf 134704671424600) (lf 48934106488855) (lf 48934106488855)) (lf 1007675)) (node (node (lf 1204243) (lf 8043618180232095678508) (lf 1204243) (lf 1204243)) (node (lf 11585104751532957909034) (lf 1026943867054456918) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1008928926708908190) (lf 1044939574134423560) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3277079)) (node (node (lf 6862900449933387776138) (lf 1008908577555300404) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 15235375299) (lf 134701180551176) (lf 15235375299) (lf 15235375299)) (node (lf 66527500755017) (lf 1044936278686892054) (lf 66527500755017) (lf 66527500755017)) (lf 3440987)) (node (node (lf 15100813457) (lf 8412580091001303466042) (lf 15100813457) (lf 15100813457)) (node (lf 1712331) (lf 1130500273828397082) (lf 1712331) (lf 1712331)) (node (lf 1007667) (lf 7969930285327948841008) (lf 1007667) (lf 1007667)) (lf 10469212171))) (node (node (node (lf 614411) (lf 10469408796) (lf 614411) (lf 614411)) (node (lf 8707709976289488437388) (lf 123158724870216) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 136904298930389) (lf 138003609075782) (lf 136904298930389) (lf 136904298930389)) (lf 2105565)) (node (node (lf 46732801187861) (lf 8265042159511796252716) (lf 46732801187861) (lf 46732801187861)) (node (lf 12684992669) (lf 8634085152666482901082) (lf 12684992669) (lf 12684992669)) (node (lf 141302345375905) (lf 828743704692031500) (lf 141302345375905) (lf 141302345375905)) (lf 3391789)) (node (node (lf 86322065875085) (lf 1008916274136809524) (lf 86322065875085) (lf 86322065875085)) (node (lf 1026937276696379524) (lf 138004279394312) (lf 1026937276696379524) (lf 1026937276696379524)) (node (lf 61030211084363) (lf 999917875270189088) (lf 61030211084363) (lf 61030211084363)) (lf 3457383)) (node (node (lf 6778363941) (lf 1026922976333447226) (lf 6778363941) (lf 6778363941)) (node (lf 7449731143) (lf 1130514567882424352) (lf 7449731143) (lf 7449731143)) (node (lf 2056371) (lf 972888582535184458) (lf 2056371) (lf 2056371)) (lf 119852807651339))) (node (node (node (lf 6346382602072256233604) (lf 981870486714236956) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1958063) (lf 1053958868151484500) (lf 1958063) (lf 1958063)) (node (lf 104576584816600607743361050) (lf 1103512766159634536) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 17248821441)) (node (node (lf 12416458903) (lf 1053936877918928940) (lf 12416458903) (lf 12416458903)) (node (lf 1581121) (lf 1026943868799320160) (lf 1581121) (lf 1581121)) (node (lf 15504007331) (lf 828755799320117260) (lf 15504007331) (lf 15504007331)) (lf 3440955)) (node (node (lf 4228128799) (lf 128649974693940) (lf 4228128799) (lf 4228128799)) (node (lf 57730333745223) (lf 1130517865075179532) (lf 57730333745223) (lf 57730333745223)) (node (lf 9224444023324234498218) (lf 7305766427282834440228) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 3473779)) (node (node (lf 3288637449) (lf 136351925076026) (lf 3288637449) (lf 3288637449)) (node (lf 12396644407632502259728) (lf 134705073913892) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 8121147479) (lf 8560262132181328658494) (lf 8121147479) (lf 8121147479)) (lf 981890277923356683)))) (node (node (node (node (lf 1204363) (lf 1117012563684425818) (lf 1204363) (lf 1204363)) (node (lf 6862972516324592599178) (lf 981890280339488832) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1744981) (lf 1103496269726875696) (lf 1744981) (lf 1744981)) (lf 141303956185273)) (node (node (lf 3288473609) (lf 864785690750517292) (lf 3288473609) (lf 3288473609)) (node (lf 1387172460461703188) (lf 128657088397396) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1810651) (lf 122057602236424) (lf 1810651) (lf 1810651)) (lf 3244301)) (node (node (lf 85232590831888008332066826) (lf 9150611975841031946284) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 9445602264933327044768) (lf 1117021358905032810) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 128108608643271) (lf 1044936278552674324) (lf 128108608643271) (lf 128108608643271)) (lf 3211601)) (node (node (lf 10625756967207516225552) (lf 15435874356) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 12175328513094792527882) (lf 1130496975025029142) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 131407411994799) (lf 936849889374634032) (lf 131407411994799) (lf 131407411994799)) (lf 3359103))) (node (node (node (lf 1220741) (lf 7084324429206577840156) (lf 1220741) (lf 1220741)) (node (lf 130304007577771) (lf 8634031099575349706824) (lf 130304007577771) (lf 130304007577771)) (node (lf 12618104419557713788950) (lf 127555697860712) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 1007725)) (node (node (lf 10134659219) (lf 102266124582956) (lf 10134659219) (lf 10134659219)) (node (lf 105015911211163) (lf 1053967664244621398) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332287299617) (lf 1044943972181000200) (lf 53332287299617) (lf 53332287299617)) (lf 3391773)) (node (node (lf 8043618172539877081226) (lf 1116994970222805044) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1745091) (lf 138000520839176) (lf 1745091) (lf 1745091)) (node (lf 8121032805) (lf 999903581216161818) (lf 8121032805) (lf 8121032805)) (lf 3408225)) (node (node (lf 2885984291) (lf 9150449853951027707962) (lf 2885984291) (lf 2885984291)) (node (lf 1810641) (lf 1130514567479771162) (lf 1810641) (lf 1810641)) (node (lf 111830139851395718072385586) (lf 8560262124484747264048) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 864785690750451723))) (node (node (node (lf 1663115) (lf 8412553052910864777244) (lf 1663115) (lf 1663115)) (node (lf 7449485359) (lf 125357748158536) (lf 7449485359) (lf 7449485359)) (node (lf 16711885013) (lf 1130517869235929162) (lf 16711885013) (lf 16711885013)) (lf 2007229)) (node (node (lf 10537312389) (lf 900814491930394668) (lf 10537312389) (lf 10537312389)) (node (lf 69823350956091) (lf 8634103167064992415834) (lf 69823350956091) (lf 69823350956091)) (node (lf 9445746397716005126304) (lf 7674512144379207122956) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3375413)) (node (node (lf 103914654638221) (lf 109959619084340) (lf 103914654638221) (lf 103914654638221)) (node (lf 98531217785703672605851654) (lf 1130485979237498892) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 61030076801099) (lf 828759099465662500) (lf 61030076801099) (lf 61030076801099)) (lf 3441003)) (node (node (lf 125905692565637) (lf 119859250413626) (lf 125905692565637) (lf 125905692565637)) (node (lf 16040730831) (lf 1103475378200330276) (lf 16040730831) (lf 16040730831)) (node (lf 9224480056518695862450) (lf 1071971072872398928) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 1138740))) (node (node (node (lf 1187979) (lf 85770363387932) (lf 1187979) (lf 1187979)) (node (lf 11215908654132681342992) (lf 8412697198885266473044) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 122610245066907) (lf 101165002031112) (lf 122610245066907) (lf 122610245066907)) (lf 3219847)) (node (node (lf 14563942549) (lf 8265123224305089069100) (lf 14563942549) (lf 14563942549)) (node (lf 175926222913568) (lf 1053965466563592288) (lf 175926222913568) (lf 175926222913568)) (node (lf 59930430972003) (lf 855785093665898508) (lf 59930430972003) (lf 59930430972003)) (lf 3350935)) (node (node (lf 10805829787) (lf 1008926169741606964) (lf 10805829787) (lf 10805829787)) (node (lf 48933703852041) (lf 1130534357749841932) (lf 48933703852041) (lf 48933703852041)) (node (lf 1941613) (lf 7453376408669798318116) (lf 1941613) (lf 1941613)) (lf 3375481)) (node (node (lf 162734700625956) (lf 900825484362317888) (lf 162734700625956) (lf 162734700625956)) (node (lf 14027399313) (lf 1103478677137915946) (lf 14027399313) (lf 14027399313)) (node (lf 1040503) (lf 999913479773749318) (lf 1040503) (lf 1040503)) (lf 13422911560)))) (node (node (node (node (lf 1597587) (lf 15033171979) (lf 1597587) (lf 1597587)) (node (lf 8633913991695749628042) (lf 125357211287616) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12544308436063486623764) (lf 1103509463866605616) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 9445854497302812360888)) (node (node (lf 5436219409) (lf 981879282806980652) (lf 5436219409) (lf 5436219409)) (node (lf 7986470935) (lf 14228111444) (lf 7986470935) (lf 7986470935)) (node (lf 15101304989) (lf 114361557975048) (lf 15101304989) (lf 15101304989)) (lf 3260687)) (node (node (lf 102815008792731) (lf 9150638997438796218412) (lf 102815008792731) (lf 102815008792731)) (node (lf 1630403) (lf 138002266234954) (lf 1630403) (lf 1630403)) (node (lf 16577798375) (lf 828752501456273430) (lf 16577798375) (lf 16577798375)) (lf 3490133)) (node (node (lf 12953329823) (lf 128651317035060) (lf 12953329823) (lf 12953329823)) (node (lf 14698537163) (lf 1130512368188047382) (lf 14698537163) (lf 14698537163)) (node (lf 131407076245678) (lf 1071957878195994672) (lf 131407076245678) (lf 131407076245678)) (lf 3473791))) (node (node (node (lf 581639) (lf 8633850931400998748188) (lf 581639) (lf 581639)) (node (lf 103915728511117) (lf 1026930672914841672) (lf 103915728511117) (lf 103915728511117)) (node (lf 66526426882133) (lf 1130522266477199422) (lf 66526426882133) (lf 66526426882133)) (lf 893021)) (node (node (lf 10403111059) (lf 8043645201829859950636) (lf 10403111059) (lf 10403111059)) (node (lf 9224227824150619963546) (lf 15435874390) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 123710025212113) (lf 122060286918664) (lf 123710025212113) (lf 123710025212113)) (lf 3178785)) (node (node (lf 15944730714125) (lf 981890277923356724) (lf 15944730714125) (lf 15944730714125)) (node (lf 1876169) (lf 138001997414408) (lf 1876169) (lf 1876169)) (node (lf 128108608659657) (lf 828752502127362080) (lf 128108608659657) (lf 128108608659657)) (lf 3375461)) (node (node (lf 15235063971) (lf 900822188511789114) (lf 15235063971) (lf 15235063971)) (node (lf 1941645) (lf 1130534358689366042) (lf 1941645) (lf 1941645)) (node (lf 2007251) (lf 122058542874686) (lf 2007251) (lf 2007251)) (lf 1008900880973791243))) (node (node (node (lf 9887652990688889487364) (lf 105563585773596) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11879702699) (lf 128656283091016) (lf 11879702699) (lf 11879702699)) (node (lf 16711885001) (lf 138003609157712) (lf 16711885001) (lf 16711885001)) (lf 9445858999802391134396)) (node (node (lf 954848892909928580) (lf 8412670155297269645356) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 8523341855) (lf 128657491050586) (lf 8523341855) (lf 8523341855)) (node (lf 6913040483) (lf 6272586616372495335436) (lf 6913040483) (lf 6913040483)) (lf 3506485)) (node (node (lf 8117288054694580748428) (lf 1026937269984591924) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1035941177416278210) (lf 1130493675819008012) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 109412288176133265261609034) (lf 7969786163542802956324) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3178861)) (node (node (lf 125355399856260) (lf 1008908579568877626) (lf 125355399856260) (lf 125355399856260)) (node (lf 14966972615) (lf 134702523777060) (lf 14966972615) (lf 14966972615)) (node (lf 958549) (lf 127558248497256) (lf 958549) (lf 958549)) (lf 954865381221548043))) (node (node (node (lf 1302667) (lf 8412724189696705167388) (lf 1302667) (lf 1302667)) (node (lf 105564995961004) (lf 981901275455766612) (lf 105564995961004) (lf 105564995961004)) (node (lf 9224371956933029675162) (lf 792723697592205320) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3350935)) (node (node (lf 118757994446996) (lf 119858310889516) (lf 118757994446996) (lf 118757994446996)) (node (lf 141300197744825) (lf 126459138850916) (lf 141300197744825) (lf 141300197744825)) (node (lf 107598678076773038304280612) (lf 999903580276637708) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3473729)) (node (node (lf 10671579287) (lf 1117012562409111604) (lf 10671579287) (lf 10671579287)) (node (lf 14564270279) (lf 1103472078591655956) (lf 14564270279) (lf 14564270279)) (node (lf 1639370194860933164) (lf 8560181053094384680996) (lf 1639370194860933164) (lf 1639370194860933164)) (lf 3473785)) (node (node (lf 90067113590792198824411146) (lf 8043735284817523802176) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1728595) (lf 1130512369530224682) (lf 1728595) (lf 1728595)) (node (lf 16712130791) (lf 1044957172629045318) (lf 16712130791) (lf 16712130791)) (lf 1053958870366240852))))))
set_option maxRecDepth 524288 in
private def p31822 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3b0c5ce4f4389562eea5cdcb9b1d862ec2394c7290e7a1e8238dc78d0e353d062f0828b052d3cfe1d68c3a8df30bbc37c82d91c913cf6318863513661be631882d505b628a2375c2f30df21baa332c5f50cc93cee14582949e7330ec1e68c469e6b014c31886351e693cde0c082ec9e6b087410d801d010a3ab2799c177017204da706ce0d0c813cc60bb814c9e5f14a47164ec382fe3b0a796c28d05b60ac20aac0a102a93cae1eb859c8f2f1e643cb8ea28d4b1a943c3868c9e532eb42ad8bb69e4f100c7184f1b9e360bb2792c6310b393c8e05c8ece9e4309cc78ecf1d03c13c7e0dc81d89d7f01e403f8ebe96fb2df478f8b5502762d6278fc143027a2dea5becb7d174e04fc5ad4f0d8bc23c3278ec2710c6a0bb413886311e37021c2ce4f1987861672786c28b1e193c5e3198631180232c45ff4f15804a0172049c09701262c92789c7750d1d3c463198631168232c459f4f0f813e01d2786c2951d160ac2785c7990dd53c26319863119622dac1d88c4c9e0f026c04b8b2c9e0b178414a8ea10c0d3c0e3c386949c6316dc3208e310ed13c0634486649dff176c3448ea29d9716dc765873e9dfb00c40374efb8f0e1b2277cc3df1dcd3bde34c87850d251c361e683cf189119fe38680750cfe1a8a77ac69d00e93bce03a83570d3a1dd43844ee78c6612ca772c01d043d3b760a68bc69da718cc31883cd079e30546588c109d87014c76146d59962313a0f0cebb1dca078436a46778c6a05ec17641e19dba078413686350c6618c476982ed03ca01fc0438169031200840da81b9075a3b9c60e803d180a316c33b8223044a2d7a772c26d1d6e3b9236ac6490c8618d4775817b06320b9233ec6ad0eea1a7213bc0750d4209dc33e86d49de3156c5d04eef809601345d6415580a2055475f4eed83a22292772cee51dd309b40f24ee584da01447728ebb0c6618c40108eeb010e05a40c4817b075a30140da8ee9007a2fc47768c1c8d671d843594eed83de088c5a0867784b601341e6855b04021b2433b869b00ea026c5e94eeb84da3b42774c26d0c6a0bb4773c189030a2e8a772c6350c62070410f4ee18c6a0bec1724ebb9d763b82771c2ef05c905360a68ed89dc33b4404486331d893b7e3c386b09dbb192432286350c62092c127805504d206ec10f4edb87b612ca382c7850e090c060bd863504c60c041744ed98c6a18cc76bc05302653b06760813d00a22dda76ac2ed04c60c62769c63502f60bf41744ed18c6a0bb2767c1811d593b3636087870d493b2e3cc876883c318d4318805503c1395e02b8e569d931e6c3aac78d0ea93b0e31a86331d850786134821a83b7076c00981e09d8f014c7614ec5896631b2761c0bf026d3b0609c813b027a2e445bb8ebf805e01ba75ecc551962317275dc18918d93ae61368eb783720792331c5eb0cc63ad670f86049d670c7c1b04eb1802a00840ec4eaf8be6198c344c7970d121e263c486409d5b18d43198eab80a604da754c3df09653a9e22288f49c4317ac71042e787be1342172c2e7010a0b92374c08705d11a1e34386e88d030ac437686810dca0a82745ce8b0dd53a960e181c50bad39be16684a51cdd114e2f184530a821872342c6850f013a8e2f58e8e9cfb39f43754ea18ef23a7e3c686d88d071dec34186fd05e53a7613982f28ce719cc38a83ec9d3702242584e99837e008a37cc6890df13a5e2fb86649d2b1e643714e93831a3a4606c81609d1f18a433246db8db60bd434186fc9d1b1e5c745c7990dad3a2614b8e5b8c82396c36d4e878bb61822742c28905411db63b685b68e3b1df438e472b8e561e6435a4e838e621cf43794e818e3239fe3cc872a9cfb1e643bb4e7b835a136a73cc5b70e5e1df43b64e77886a1c64391c7990e4539d631a82bd057e0a3c10c4e738efa1b6a738c4a500ca06ac0b14e6f835239b603281629c73172c2de8e389cd70b3432f4e6984ce0862733c4b90ef61df439c4e658bee0b641504e638bbe10f4200841a996706f40dd8e609963015c1ec832707590dbe1b78cb906d632ca312c66b0c490dbe3578cbd06de32c2160c635058e0b02730c635058132de165865e8d5f0dd41b48cb68a3b1d84357451787b20d7c28b851d0bad397e2ee85051cbb19043a18e5b8efa1e3a0dfc1bd037e175a72cc3d906b9395e1ed83ac9cab0f8c0454d1b893a0f02685cd1d1a1610bc68d4e538bfe188a728c5e30c49393e26283d507f939361418e4b810a06ca724c6310c6a27b2723c54d0a9217fc31086430bad133e05383090505132e26784cb0cbd130e26184bf0cbd39161ea83fd00f212ba256c3d306fa0c7c1af44ab895a021c2554e4382fa13141ea84ae9c831904179878b0f1a1bea706c78f0d061b6c3c586810ef2383271fc58b0b9a16fc71ec4a5059e197a71dc5cd0b7e38e61668e37894a197a71ac4691c6719043958e318f321e22717c1c1042d38b62ed860709fe38ae3bc87418f1a1d02714c5cd0b7e162c713c49d0cbd38963168471079a1982711c48708d5388630386631c3f1ddc70ec7990f2d386e06381309c3309bc0f24e179c2e2a1421f8ab09c2f110c2248a709c2b176c29d844d0c15384e2ed85f10c113846206840f0045383e2ed8e0d8c1216a414a4e0b8c5e0a3416a82ae83db070413381ec9c13121c703c62d080a11a2302c5db0c09) (ReplayFast.packedGroup 6 0x3d945d6816916c604f46028c0d830e2e5c61f82d503252e9e12c8f6c9367021c03f86330c620eb4010808503c90fbe78a83511ea23d940b483cf078e1c345df8c0b1d7631b463183b1188e05f40c38b77055a2f545d2813d187d04ce09983ee84ef09dc4d98c0d031230725ccc55b072d2e163188f728727096415680090016046c1c9820493673d9413b8baf1ea22fe415681690c9219144d98bc7183a061c5cc8c3f027204ec09e8b8516ce3dac1238ebe936705f460e4277810e0214318859d04ee078479f8f8d1ea2078413b8f650c92190c31886351f223e645d38bc5062a0ab47b189b2853f0f3414f4f9982fa3dac0f78bf09f1b09dc7c68f9197aa05f46364f8d84ee07847a88f3f0df23e647b1c55b010e01fc31986311ec605f47b38bce9ec7021c03f86330c623e3214fc6330c623e447b1429d853e0a747184f99978a3e5e0be8c049f230f3c0be86d49ebb32c462d4f3f9f0e310262ecf5117fa3d94777808700fe00ec3198631005206dc00682010636156c79f42778c8619240c680870c6202142ce81e1062a3d4431a827704ea28b44da8a2703fa0b6c5fe42779ea2021c31880850b3a07847c786430c92063418a8f6502d200ec62e8eef0c6218d413b8a2d136a289c2c88f5d188d317617881ef1f211c363868c55079631727cacc41030e2e727c9c69900e93e467b58be09f1f3ddc12a8bfc8dab1b5462d4f8d9ece316a1f5c36d07d50e662ad83989ec718cc31883cd079e3d8a33bc0850ced3e2e042859c9f13156c5fe46778cee3e1e0be818917951dae3c6876b0b6d19de620867717a53e1611081fe9f0718cc31a82d505b227627c0c6330c6a285c16d89aa9eff088475f4c339dc230ca78ac087010a3c9261fc0b500963df408a46a986ce3e0461e8f65176602d4025818d01c2062c04a8169007630fc07286a90f0a1a4c7bf83bb1e2a2da27bfc13d07762da261fc0870c6612ac2608c3f085e3dfa7c0c367010e0db47bfc9db18713df631986b10f0e1b047bdc13303293de61dd84da9eef09641298c0c9eeb021c042863107960f346278c6d1ee7148c2d04f6583063dac5f88f51180a04240748087010a01fc319863103e6079463580211eca0eb47b8cc6d1edf156c62d4f6d84ba302a7b5c0851d6d314e2918f6517ca07cc6294f698c6618c47b3c32107593d9604380850c62146c2d04f63979e32c45e64f618df226ca366c7350d993d767ae8bbe9e9f06ec7a74f5f81120ff27aec2ad18153d6e0dd824a9eb301443188635046a086a7abcef700e93d560dd81d89ea71a6c03a4f5180aa1b627a7c6310c6a0154119821c9e9b0ab408a4f498076023c7a44b81804a009c5c08b5513a22e127a4c05b008a3d1678986969e870ab40ff4f3d890e10142354f3384c60ba25bdc08516f53bf62ed8f509c933ab405c8166984f09d417b4bb180a6192432386330c6a004401a8031026a04dc0bb816697370b5c17946d98c6218d436c4b938f361bb63c686ec96f701e41414933814624ca58dc0a7050527ae1e989db863e0d7213ec0a3047609f24e8c051014608ec77e49bb8362136a36cc1c104ce087a099c4b5095503a609986d901d119ee366800d0e6a19ea499c23b05011fa613081e48e5b181c371c6410ef21e343c546d985b618c458a46c78dba1a163b386c68c1301b40b340e982661be479e82d30d0a18245c986d90c92190c07580e906251b6630481330df23cf43198b7b177612ac31a86310c8e16ec2e686d9138e114421546d98c92191c31886350362058442c80cf1265182676186850c1202e47568183174518263428ec3163618c431a8e490bee191c2dd85cd0c1210ac36c89d113d51b66319844f09562e8a304c6350c62271c76189330d0a2c6c31886351c9217dc09986f91e7a0a241528b9b0dc60a9c3cc89eb0eee26ec30446858c6218d472485f70fd218cc4ea81330df23cf416986270d0a1b64153893313d617844e889c7080612244dd86090ef21e34396846a93a318cc318863513aa191c2dd86270b9a10ac21c845113a218244ed84050ef23d1c71146d98c9218cc321863517623d3418946858c6218d409987e90df23cf416986490c66190c34289eb054e2ec479983128d0b04cc3188635053a39242fb87e90df23cf416986490c66190c2ed86d91376271c06c80d50d0a04d43708bb10e0603d43c18b2b062a3d4417e81f3175526ee31a8631087e274236cc5db0c121de43c686d90d0b032c3188635052e24ca340c6850e3d0bf61308eb682671a0417e8f45176618cc31a86310fd203847a48f4f0266191c2dd85cd137630fc21589c7184e276c0d380fe984f18c431a843b13a126ee3198c27137612ac62049bb8c6218d449985e108ba116c15489eb137614ec7a14f4981723d3c75642fd8c621a0431a893305ca3d547a482fc9e8718c431a8e49054e3d4c4f542fd8c6618c431a86490c8e16ec2e68bb116f60bf40b08859019e271c21584511e853d567918bb11dc23c845d74f539ea21e5e3cb87769ea317ac3034f4f830631027a6c177034a04ca7a5c79b1e8f1e3439646818d02189c74b879b0f1a1bb47964681851a189c3188f47162e17c43404f478c623d1c5148635054e309c5d88f49830209b41764f478c622c54313828d05621bbc3be86e71cc91dee3be877a8d431a8403a4f459766)) (q (ReplayFast.packedGroup 6 0x15641e483cd1e122e2c5b68c4913a23afc5f38221005206dc0ff86cb0eea19e4347800d008a0c6c1b3835c8ab304f40aa8b77078a0eec63143eb9e2e0f346054003840606247a883eb000615565d38bc28007080c0c483eb021e04e408582771eca3d447778169007618cc31880750d321a6c34e87850f0e1dd434586bf0d621b2438786ad0cee26cc658800317aa3e1c5e7829d87262e62001c10d0916043c09c81870312042c13b8f651ea23bbc0b486330c4e04ec09e8b571f3a101425584b5032e155400185510ab2156c61d8b1f0539000e7b28f511dde00ec10286f900061aa402245558c4e2c8c62381550df215742aa829c96af2de45ab89d11f3d26ce09c8bcd027604f45c48b6b13a23afc7c28be48cef3d947a88eef02d200ec03a86990f0a1afc0858277010a2ff45ff8f3f13a22f640f981eb0a4230221f5c139021609dc04380850c6216845c28bcd027a2dac4e88c528407042c7b28f511dde05a401d8635180a0fbc1f5818b0cee3aec12d80750d321e1435f820317022f4a101cf651ea23bbc08583ef02d200ec60283eb031619dc75d825b00ea1a6c3c386c90c6618c409c810f0406313a33bc2771eca062c770810b010e02145c28c2887d7042c1f78f51180a3d947778169007618cc318818518820ab412c807507d61a6c3c386b10d923c5408a8007040a313c636843199623dba1f7c6330c62313c7ba8f5c87d704e47a8810b180a06146208259055a3d947778169007618cc31880750d361e1c3648f15189e31b4101cbd3196204ec09e8c5b171e2dcc2ad8ebf0442080a0aac6330c623af2085c4310c6619dc085863513ae19dc08589b302aa05a41f583ef03123e1c61f8b9c87df19dc4d983ef1e2a3d947a88eef02d200ec5c38b5f00e92e1e1f58677170d0fae33b810d07d519de0aa86768217042c4d9815507de3c547b28f511dde05a401d8b9500ea2d7c0c48bc397fa096c6234b5f9ea23d940c58b5f1d752e560aa81690c661a643c286bf170e3dec7c34b878d321e1435f89b304ee3d940b4863503163b845e48b819dc6064a4d9c15501c206147ca410b82aa042c1f58677831a19da1f5c3eb031226ca5afc25b180926ce1f58c3304ed0fae09c815507de3c5413b8f651ea23bbc0b4803b17fa311c5e5825b027604f403a8b8716d21a6c4e88ebf0f0e2f8411086750d9231720aac3ef1e2a09dc7b28f511dde05a401d8ba700ea1a6c3c386b10d9210c41f5817902fa2df44d98b5f022a301400380b3016a07fc5bc822105fa05545ca822716ad2d7e0be8f5116bd2df67778b5f023602d45d14b5f855a30124d9c1391eca3d4477783ef02d200ec78a8ba700ea10c41f5817d02f21a6c3c386c90d6209dc0878c0513660bf47b98b7d04422d7a5bec07900fe2e024d9c1691eca3d44777827707de3c545d3803b00ea10c41f5817d180a26cc34d87870d92021c03f86470c66191431882fd16be088475f8f6707812d7e7b28f511dde07fc0db8bf088633c54043807f0c6618c47b38f6c87d710c41f58f651ea23bbc1f7816900763c545d380750d361e1c36486b104ee01e404282ad022a001c0ff8221050110c61f58f651ea23bbc1f7816900763c545d380750d321e1435f8f9b17890fae7b28f511dde0fbc0b4803b1e2a2e9c03a869b0f0e1b24358807900fe04e41f5843116fa2d7c156811b000e07fc1108b81806601ba5afcbc502762e0a218c3eb027226cc7b28f511dde0fbc0b4803b1e2a2e9c03a869b0f0e1b24358807900fe10c41568f6b02362f0c0048007006e07fc110806f1f220db45b74431827226cc7b28f511dde0fbc0b4803b1e2a2e9c03a86990f0a1a2c13b8c03178a0db409e8b6313a22f64014804487d704e47b28f511dde0fbc0b4803b1e2a2e9c03a869b0f0e1b2413b8273021e3dac5e183eb000600a45c08bd916be3dfc0ff43eb93663d947a88eef07de05a401d8f15174e01d434c87850d16191c3218f97096a135c0c383eb08622f44590c36d008910c6245810d1eca3d4477783ef02d200ec78a8ba700ea1a743ba86ad02763e8c5bc840516410fae4d986430c8e3e5c26b8187096a3d447b28eef1e2a2e9c1f78169007601d434d87870d92043c34e87751ed62f0c245810d02721ab434c87850e2a3e7c7d0843116420fac5e84b2193663d947a88eef07de05a401d8f15174e01d434c87850d7e1a2c3138045032e0db437c8c6318062c842a8855905393e5e31984ab1f2d3e8e09d8f9d16f13e867b28f511dde05a47ce8f9f972e2d5c5ca8ebf1f0b06dc7c24f9d807603925e1c13d178a2f0c0db822703fd3e5e78a83ef1eca3d44777816900762e9c03a89b3021e043409c869b0f0e1b2433a82d3010e01fc32386330c8a18c40c58bd302762e3c05b80371f2e0cdc1d68023078206d475f800d04420c740ff8c009f2f02dc06f49b39eca3d4477783ef02d200ec78a8ba700ea1a643c286bf13663e5c1dd8f3e9f37303460249b39e2a26cc7b68f651ea23bbc1f7816900762e9c03a869b0f0e1b241568f9d03fe08847cd4f9d810a06d40f24f9b84ee3e6603c808505013e467b28f511dde0fbc0b4803b1e2a2e9c03a869d0eea1c2404283571f1b14340f54f7397462e3c5b980b5027e04527b6cf511eca3d8e0748f29177d0e6e2ad839a981b3d947a88bad02d2303279fcf51178a) (ReplayFast.packedGroup 6 0xc76d829c963f015c7b4429d80e6000c319829d078612ca1f6c26f17090a761f6825902e601cc0258003007618cc03a869b0f0e1ac4364870f163e2e5414e8b56972b2c7c03980030c662e242594b738c622dca5c7c2611e492e261ef83e318a92c7e03980030c662c7c2594b8786e20db462c84c118ad2c7e1f68259009605cc01d80750d361e1c35886c90e1e2c7c14e86990f0a1c5403983d50d52315a5c0c07d16f30224140429d82e6012c14e4b7384de167258fc3ed04b2012c0b9803b00ea1a643c2871500e604cc001863309661b661ea83e318c504ce319813287db01cc1f6863300063b6a1f6c073000607741f686d904ba05cc039804b000600ec31980750d321e1438a8f51163e2d9e7a8863316ce2dae0018ee696cf0f54601813386da04ca5abcea918912c7e7548bfe93a30f5425946d980e6077413e43ed9df21c3213ecf5118150776319800307c612ca039c27d13a21b6458f800b80e6012c0b982ad001501ce047809900e5002e636825b16ae18c43198cb1189e0f3c1f68c1d001618c431a89f10b1e27a2005c03b00ea1a743ba87090d361e1c364835703ea07bc0058c6b17e207fc0dc8509007208840ee43ed8c6218cc6588b5718da313c1e7825b007601d434c87850e2a000c130867b07da317a5afcf8d07311b664e88c0500ae1b625abc6310c6632c4627836d075e317a4e8c27d18da316c4e88095012e023c5e98c1d16e60c046208b23180a156c15686310c6a27a2591c25f1eb1274613e8c5b13a22c7e6208c3303c1274613e8c6d079a012c01d817304ba01d434d87870d621b243878f51053a30124d9c5571c611be62fe8e308d9700ec356c0750d321e1438a86a986da0fb2351c2250ab11a3e61c82e905f630a233dc05707a202ac04546779d76311a339c0750ce61a622acc02500bd0fbe03e828284fb09f41f5c26f07ba3c9213ec26f040609bc318827d0b390c6e1e2803b063a0c6a1ccc03b06370db41ab427d98b6317c13e8c41053f000c768427d87c2313c1b6831d01060f1404c804b007618c40b986d9180a096403a869d0eea1c241ab82778a1a166a102c097011e2d9a101c3d71e49067e13882ec822f09c42ce410b9ea23002038c63104d61672001c631010a021c7b28003011e02640388b5917720ec42ce8f6c80e3000c047809900e23c24085817d18b6042c0be8085010e3c946368f51180a05ec62082ad0c6218d42ad819f1ec101c6085817d00060264047809700e6316c0388c1c80e72dcc1d88c5e80e33d44001808f021605f4602817b18820ab40bc8ba3016a3c540388f651dde021418e8c6d16e6156c0398bf113a2066c13e410b800602540478b5b01320eec5e84073807600a40db867b0409000e7b28087010a18cc318810b00062ed46588b851ed9000e0858f651ea23bbc0b48087010a00ec001807302f205ec0be868f07de01d434d87870d621b243878203170a18c431982031962301408b86ad016a046c1568398822f2e9408b8c4684072e7c5ff8c39022f02d4156811a80e7000c0858f651ea23bbc0b48087010a00ec31986310c6a0c6c0c481870d1e3c541018073196209dc08b86b10f0e1a6c03a86cb1e720ab44ec89d5187e16445ea4117822e046405a82ad173909de0428087021606243478f651ea23bbc0b4803b07d60a7c03a42039e2a0c6c0c48003021618cc3188635027219dc101827719623ce415689d913aa16442ac8bd484ef31545e6870d079204f47844203827219dc78a8085010e042c18d81890d1e061c00182771eca3d44777816900f200ec319863100ea1a6434d87850f0e1a2c35886c90e1e080c3518cb10d5a02d408d82ad179630ec354839b000a0112356cb9d17420e4c1cd46a398720ab44d946779e2a0214043810b063606243478f5107d619da18dcf5106363c54042808702161a3c75d825b04ee10c67708bfa86373c5413b810b07de000c7b28f511dde05a401d807508623b8475d86ad0d4618c43198cb11eca3d447778169007601d434d87870e1e1a643c2868b00060c6c1cd8c2a8637021c01d831b000a0d741b380448d5b042c61446a39ea22fea218c69b0f0e1c3c36486b11dde05a431986310862046408b80090d460ab461c8c4719620e6c61d46a38d361e1c38783951e2d10c60b480790c6618c46028203086230e4313ccb107330e6461d44318c6618c431a82ad136610c44ea420397aa311c76082ad0442046c00381fe821b1a8c03a400382163d947a88eef02d2021c042803b0c6618c4001817b02fa31043478c0507de01d434d87870d621b243878f15189e32c4636829d18b5000e0858169010e02143198631040606240c380030d1e189c356807319622e1479c82ad0d9630fc08646cb974a0f345d04073830e06240858f651ea23bbc0b48bcd1efa01ca356cf5117fe2e141f5468f8d1e096412d8c39170a311a347cf5117fa2ffc5c28ba68c4f000c10181870312042c7b28f511dde05a40438085007618cc31880750d361e1c35886c900e632c45c2829f0c4e045400380b5040a3bc45d246278406000c14f86990f0a1afc0c481690c660ab47bd8bca853f1a643c286bf03123d445fe8c0d178901ce5cf8bff187202d47a6400380063c54039810d853e2f52039cf5102160fac039810d021e04e413b8f651dde021c01d813b027a))) (q (q (ReplayFast.packedGroup 6 0x3c62038c0070216000c038827d079e0f3434e81738c6618c436a4155800e042c319863118c60f3c1e68bd31962315a08cced3184501c6003807103ba3012038c3c300e1001e005800702320782099c08905d904660038271053d001e099810b001601cc025803b0c6618c40aa8f511f1e01d434d87870e1e001c08c819f02e6189a0cfc119000e042c0aa804b007604cc0058f511f1e01d434d87870e1e1a643c2869300e6067c61e8677073230ec1d886a316d1067e1cd811882e70ab418041199ea22fec7a8810b18062ff40aa804b007604cc0058f8f00ea1a6c3c386b100e6042432486330c863e0c7c083151c8603bc5be400782160554025803b0266002c7a88f8f00ea1a6c3c386c90d6218c41378173000e30f41eb85a10a3607d4622400784de042c039804b0c6618d415687e50236046400380b3027207fc11082250446080c5c68b6f17d62dcc01a807d00dd05ce1378f510c62300c1eb85a10a3607d4604415582e605ac5e58be48267002c0858c19183a0f545b5410b82160f1c1e483c5026607740aa410b8016067c0f0819f021601cc001863307263d445af85548727067c08580731ea20e4c2aac6330c6219dc61c8bfd1962204a1c9cf51033e042c039839307be2d6a1c9c6330c6a1c245ff419f800618d40cf810b001601cc025803b0aaa3d445b98f8f07c60f741f08be5189230e41c98bfe8aab002c60883ed87c20fb2085c00b0d96078408580030c662fc43658f510aa90e6e156839a8d972dcc085c00b00e618cc3188f5102160784365817317ca19dc5fe83db102730ec2ad8ade8d97002c7a8810b03c215562aa86ca873701cc180c6330c6a275a085c089000618d41f1839b0112000c31a82ed07ba0224005804b007618c418083dd1ea20224005804b007618c45fe8bf904aa042a365c04b0d950e6e1768be486033ddc085c10b00e9002e03980030c6618c47a8826100160f0c180839b1e4a2c7c33b83cd072a02ac045881b0b22204a58fc07300062d6c34ecef917a50e6e18083c304c20d441e583950cf62e3c3864395963e315a180c3c3078e0f241e2815507da2c7c624400b84c2000c1ca800b02e62f341808bc517c9002e13080030c6a0bb4005839504c23d44039800307363c945ce8c3d0cee02ac33d8bd901150e6e5ca839b16b630f41e98c3887370f5c1f08c4c80170984001863505da0e541308f5100e6012c001803b00163c942aa80750d361e1c387839b0d39002e1ca8f51009600ec14e855500ea002c61e83d51881002e34d87870e1e0e5414e8f5100e6012c5b3800b07aa0f6c36c839918ad0a761f1829c8d3b2ff461e86770cf60e6461d439584c2000c31983950d3a05cc5e6830117e312cc5f2469d8d3a000c1308ed08d3b0e54001869d16e62e746208ef918712f665ec8c3a973b3d4403980030c662d7e2598b5b8c6618c431a8c4f180a31b46588b5a8d3b0e547a88073009600ec5c7855500ea1a6c3c3870f07362ff433b8399163e30ea1cdc69b0f0e1c3c7a880030c6612cc005c073009631b4602800b0732316a1cac261000618d4176839487330c741cd4395872a0e640b98be507be30e21ccc3951ea20e642aa8073009600ec319863100ea1a6c3c3870f0d3a2ff4313cc390c4e19da34ecf51072a01cc31986350d3a1c2615689d68d3b30141ef8bfe872b000c1ca817302e22fc45ce43959ea20e642aa8073009600ec03a869b0f0e1c3c34e8c4107b630ec18e83948d3b3d441cc8555009600ec03a869d0eea1c2434d87870d6209840398b67055a046c0048b5e96cf3d4460286990f0a1c545b34bf18fd22f9e00e80e687333d44039804b00760f8c1ee83e117ca0e6461c8bff189209641c9c0750d361e1c35886c90e1e0e4a5f2c17318810e661ee83e31ea2012c01d839900ea31045f0c25918090e661308631021709dc34e87750e121a6c3c386b106360e640858c3a9793000c131863505d20bec1808bc897b318cc31880551f12204a5e9c70d075e31325adc2ad1ede27521c9c39307290a761eb8c5e826718cc31883c50da9001601d8004821705cc039804b00120c7408d82ad021501ce0018073053a04cc0468095012e023c04c8bcb173e2d6c131830100a22f445e7c3d5011519f603a867d01c904ce0398633000604cc2594005808a00141aa4bcb8c6630f47218bca979b18d40b582ed17952f1e0518bc2978b18cc721830118792d5e31986310d1f015c1d64133853a01cc1ef83e3026630e40f08003011218d414e807307be1a3c099c29d00e60f8c1ea8133187a078400180890c6a0a7403983d5026630f417482fb185904ce14e807307c619dc1ed83c3009600ec318863506da2f1412d813303c230ec2ad89e9022219ca099c29d00e60f6c0998c3b1dc230aa099c133053a01cc1f18677178a18c431a8b5682670f0c025829d00e60f8c33b8bc504b600ec08880750d321e1438a8132978b01cc1f1829d08623d440f08bfc88630a747a8843117f91c5e012805d0d2a1e1c38b8132972b0f541ef8c4c853b01cc14e8095011e02645ad8051012e2e7c0468003172a2f0e130808a972b01cc1ed8b9496b718cc5b78e4316b52e7e3198bc71c8630625cccb6f1646300a5cac29d0132023c04b80730c6218d41ea86d918ae30645b78b2318062e161568b578ab627a214ec63300e6) (ReplayFast.packedGroup 6 0x3b0c0018b371e0e2ca4596817505e204dc0018ec3165200f402786331db204e40c986c30ec21a7c03a83c309662d2a09bc183169503a603980530c6618d40748177040503a60398137187604247a88bfd01d21fa42ad801d0cee3c5475643ed849a05ce0518282826f01cc08480e91ea201cc0018b41166604dc2ad8b5082ab014c0c1829e826f000c596816f009e09847a880530c6618c431a83ed02aa19ec0b9850d0b42079c043801d026d10c60018b3a872b074471640738aaa0e547a88431000601cc5a5443180062d042188b508cf70984318851b0b35189e0dc81de8b2301e403e84b282e7000c599817316862cfc5a78259078a00fc18e836b1de515560018b2a88cf26d416d8a2c88cb119c2328e308863000c3188635170a2cca1f5c00316810f860438f8a87a3000c59b43ad8d3e01d21cdc3c51e1d0e6622d84da872b000c59e430180062d4214fc0ab179d017e7ab805e840b0b64429417380062cb404e8b428233000c599410b84ca0a0a003cb4b0007001c0018eea80e3098c1764007800e000c31986310c6a01c45d98053026e007c14f800700e22ecc319863500a6000c09b801d01d23d445fe855b1c3219da039c3e316e501c60858007000618cc0388f5104ee0fac03986310c6632c402b8391000e000c31a8119176a04dc00f83ad07b605ca08cc6310c66015c001803b0c6a046409b8205003e0eb41e183d107b60c0403a804d18090c0634c87850e2a1aa462f4119800e000c01d8633175e3bbc5df8097079e01d434c87850e2a04642598bba8233001c5df83cf175e025c1e886a9177101ce76d807280e3001c07480711ea20e6c761839900e23d441cd86330c6a014c00181370172007c00e810b040a2e9c08c803b060231245c58c01004e01341ca8075078612cc62d439580761a643c2868b07c10c060388f51073618cc31a8053000604dc05c801f003a042c102800701d20c045d381190076013c1ca807507860f347624395800e03a47a8803b0d321e1434583950ab62ffc5c1802707c301141b381e501120d721cac6990f0a1a2c01d8b9118aa009c02281f506ce31c41c9c52106c10466038810b000e03a47a8839b1d8608141808399073618cc31a8053000604dc05c8ba706a21c3401d83e1023230045c5804d004e01d434c87850d1601141b68b87072612ba08cc633000612cc5d3803b009e01d434c87850d7e1a2c00380e90c6618d40298003026e02e476c813907aa0e4c08c87170ab60e54178819287c3001c21880e8860330545fc855b184501c60388b72840b000c04a80971dba0812038c10b000618cc31a8083011201c409b827d803a079213bcf771f1e2fe208cc27d00762e0c6018027164101c600383e300e60f5c13e83e1078602245d78bb717722ed412a80708217001c07480030c6618c431a827702322ecc33b8053026e007c085855b053f30ec1d683db1881042e08c810b04be2ff208cc119000618cc2598119000e000c3198631053e015c1d6801f1d5a2eea14fc2770232001c074800306020a7c12f84319ee2301214fc6490c8e18cc31a829e8737001c7b141198232022413b8f510736001c074800317722efc33d8f2887270224041800701d2000c31986310c6a0f5436c83db1772315c09b855b003a087c6014119810609dc00380030c6618d41c9811900e63d445d38203086104660448083000e03a40018b891df20f6c08c855b189110c604c83c30112020c00380e9007618cc3188635176a2efc6588f29176e3d3c591821b009e2eac5ac822100ea00a477b805e872709dc1c9839b8c6618d4041800304050e660ba8ba51742156c5cb439597aa05345bb439381320f0c00380e900762efc12e8f511dde3ca41ed80730d590c060038bba84ef001c00186490c8e18cc31a8265060218c413282770b390a760288057078109de13b8393053909de1f0808304ed0e4e1f183dd18b63d4400383e300e60f0c041815504fa099400186330c6a0e4c09b801d03ce14345f0800a87273d4400383e300e60f0c0aa827d04ca2eb412c807086032ecc0298ed9026e02e40ee83e318810a7e0298ed9026e02e40eec1dd011509f60038003012a023c04c8bd116de05345dc4277800e000c3198635176a080e09b81ff803a1fa20eec0a3014e059a0cfc7050d1505561eb8b8e8217001c00186330c6218d45d98bfd00a6042a08cc007000618cc3188635176a2ffc085cee5026d01ce0ba8ba31d862eea038c63104ee002e01d804f0cfe0c6a003c003000e023404b8099001601c41028c1900a2078413883d7011501c60058007012a2f22005c0070132025c04a8071000e002c04c809517963102005c00300e6001c04b808f0132002c08582610cf6046404686330c6218d415689d50fca2f0c1ea8f6f000601cc0038097011e0264005810b011a18d431987e517860f546364119800e025c04c8095086201c2085c6330c6218d460c8c3d18c62e6415689d518be156c62b83db0729002e00583d7171e001c04b8095013201c65cf8c1c8017001c04c808f012e02340018c1916de0994028829d0115001e0058007033e0782003c007001601cc32486330c8618c431a8071033e04640aa810b055a27544ec859118da390c18a8bd505e226aa085c007033e042c31986311e7219dc65883cf17a5067e003826f0c62)) (q (ReplayFast.packedGroup 6 0x3a3a304c4a50c1130ee4d0853713210a7e14f8318987338743304c3388ba18925b7c2d316dd2ff60d8849b17f90a7e14f84da985b063425d4c2b89be13fa614c4010876107260cc4011831308e25d8c1d8e261e8260cc43b0cca107438e879c982b117424f84d4982319b432f4c0d817204ba605c26905d530262278bd8980b0f8c2cf4c038cda2ffe153862097fb136c26a8319053e0c4a5fdc61d0b8a142a5fcc28917e31b8414a4beb8e1a1b0a5f2c2891cc92f8624384ba97b31254205842a97ab15e45c24bd38e361d0427e85b108352f4616b82b2979f17ac27483a70ada163433042a385120b641514bcd8d5a1c242b14bcb8dde39cc7a04bc9841e0b025e2c43f175e10725dfc4e90ad92eee0d6831297730b4c15e4bb7892e0e9c23e4bb58932049c23f4bb389d6008a5d7c70d0f023a1a5d5c71d08392e9e2f58e86974b09a41744ba38ef23a1a5bec48f16f92e86224841a973f0b1c32f4b6789122d9a0d5c1ab033a022a5cec0d908552e660678146972f1b4c1174b95841e15ba5c8c0f902c12e3e32085a31d0d2e363c4828b1e160ad25c5c6e30c092e2610782ba970f0a2c15a4b85809e01345b44b838dc63a1a5bec04b009206440a24b778d362dce5b5872e96df06341894b6b8ef63a1a5b4c4e10ac52d9e201846e96bf09a415b8f3696b70144050808a96b300440ec4b51894a39bc166808b00a2058a409c4970905064e18f837f06b9016e0c9881300b52d3e190868e969700d40ef4b4782fa02a45e74b438bca077a5a0c4ed0ad92cfe24f8166833f067c0224b3d88ee19ea26cc45b09a7136432784d28f2716043c94b3b825e3b5c063847c966f01e4140427789e609da599c3d509612cc6251865e86570cac19485d6860f0c34183865e965b100c2344b2b81560a0a594c3050cbd2c9e2c18572964b0f243394b2389be140a590c4a10cbd1b0676f86c103252c7e131828293af0b8c045429f84c6062414f479983121e624d5c59f0b3a214e2768572903702dc07348139e061b023f2c3e30ee91e661388e548f2b0f7c1b1479389d215ca353c6a70d2d1e4618f878f87be0d723c6c68d1e0601723c5c28b055d1e1e250842a8f0b00840ef477d87a60d72121c2951d3e1bec1794195896e0652120c2430482197a3bac2710b3d1dce18f83648ee319e436b42498b0a091a122c2490cb609123b7c15700dd1db62c1865e8ed339742814767863e0d3a3b2c58504951d8e320870105e90c9619283230bad1d8613882ea8ebf0a8474a86d680bf012402f47598c523c02005c3cb0015145e19385168ea701347a1474f8c523bfa3a6c0491e911d2e3148e2086df149c1b74745814e39323a1c16d1f39156602485588e7b18bc786473b8c5e3cb2331c6290cc51cd63148e968d5f0ddc3574045807601122b2c62b0ac9158e31585628ac318ac2b0455f8c56157a238c62d08e111b6316846c88d318b423445018bba1402281c5dd0a050186024806084030134100411b8096046a1abc03f06ad016e024805a872f013c1cb4355807e0d521acc03f06b1039601e80e480bb012402e42998bc20a6214bc5e1052d0a6e2f0829a883f177c20f44238bbe108a210c5df084110762ef841c852b178414a46078bb6181a330c6290cc10abe31782ae88df18b4237446b8c5a11aa398c62d1c450ad631782b4856718bc15942b18c5e0ac2305c5db0c15106e2ef841a8cd318a433446678c52199a282c5dd0a0913f62ee84fc89ff177427f47278efa1db238fc77d0e991c5e3be87268dcf1df437347158efa1d0a358c78d0d611b3e3c686ce8d6f1e3435b400d8eea0032353c7750d4d1c0e3c28f928e031c0c38046f58e061bd2370c7030dc11b4e38186d28d7b1c0c35e47138e7a1cea387c73d0e611c3639e871e8d771cf435d47098ece1d6237bc7670e9d1b663b387448cf31e6433c46d58f321d4a368c7990e951b2e37b87648d931cd43b146758f0e19d2320c7950c811b0e3c986408d631e2c32046ad8f221902354c78f0c8116de3b985b68d471dc42db469f8ede16da33cc7690b6d15fe3af857e801b19e400646758cea0032059c16b01651a762f08f3a8d3718b479e46658c521992229c5ff08a51a6602a8e688c4b178c31246958bc6394a349c0a91c9d142e2f2850a8adf18c42b7421f80aa087a10bc055042d086602a82188437015410d467f80aa38ba10ec05504390af631a82bc8c3b178c30e442b8bce10aa23fc63308fd15ce3188572890318cc24044838c66120a23ec63308f901be028806e8ae318c42b845758c6215d22b6c6310ad9187e2f1861e8c47178c31146218bc61882161c63505850afe31a82be857718d415d467b80a6386a098c053026104be029812e826b014c09a400380063c4233bc3271cb116860018b468aab000c5a1439b80062cfa18bc00316610c3e0018b4e822b161c32f40b3809602cc09d811484ef13c401142558dba057e3b386d082bb057c32e815c8407162c123414d82fa12ca0a5c17d096104de327865d062103a618b8651061d024e0398ee1086101d637b871280e703a4039800300ea2d0459e804f02ee3b640a58139029a3b0c0018633166e2ca40498b25164e095401e8175005604dc02d86950f0e1a6c1cd8b431c862d2a09bc0030442089479a8b3280eb000c59e8003168203a47a8827700e6) (q (ReplayFast.packedGroup 6 0x1ac43bc8f6ca037097c14150198bba2f3280bc5e11799290e22384490876290a80ac88d0af2221a809c2db0e762e4c33450118af22a3a5e6c62b0af22f32807c9970b1e268a806c41d201716d414b4b8d8c5e2e325e6c4e117994026371860aa00f112421d8972985f0aa46175005888e11244aa50038c5218ac4cf4f83932215e44cd46c9879a1b227bec49f1ef930fe31a8f82979f17dc61f472b8b062f3a294c5290e551a463298690800b0264002400b8132002a7ebc5851fad40062bc8f72982b069c60a4e218a523882238c40508e111b6243846c8ea709643a9474d804a1d327fcc4991ff12e5e24a8b969fb7070c0f44fd984c23f6a264c1831fb101760c184c8805700ac02e4f2d893a3cb2631c57918c53d5e1538f569fff0b6439a4ffd83121d82614c48d18512eb6025804d1ea22eb27fdc6330c6a04d400f86311dae021c347818100e52efe2c08bbe88ef060c23b4b3d83062cf233fc2670cfd2e165c287d49ff3049c2404ff7824e11fc2ea8e609feb012c0268b869fe70f8c135808a9fe30adc18a4fef84e60c527f6c1ad1ee12e5e0938fe4970b161c4128577009201342c5858310521f045c281d3172e1d727f5c5f50cc13fa629681cf0afa30aa7f3c26103d51dbe00e801103bd0286050876e9f8706e40f44df589d216042854cbd9036041a636c49b08550dbe636836e8d5f31b465e86af198131b67e18df494b3033c60c4a5594b231b452a4477818e11da7f2c40b08fd3f8e0c18c0c9fc3175c19284ef00453ad62f58eb50cc13f7e17682eb058a398234cc1c10d313f76063847b1d553f6e28d81ea9fb30f6c23c84ae909b160c27883a50ad920f6426883303a220f2426c1cd039e21322cdc18505d516662cc80890b353f5e107824680df00cc037472b8bda137c39586069fab0a247184fd3894a059a7e8c3b90cbd316e244840308351c2e3bc867d8912100c38544cd8cc2387c74344bd98b612f2264c479026102462648090813705b404d867c8123133432f405b8122016a0abc1570cbd050e26080fe80bb050c048805c9f4700ac0488fa296530c2c5944fcf83fa382a340c6810c153f3616481309f971b8414d4fc98bde3a1a7e3c6071f8b3a8414b4fc386e20db41b98e049f833c642824fbf8f2e3bf2182c30516553ef674b8f169df3122477c4df98ef23a7c78b4df59bea0ddc1bc8dfc9beb37d41bd8df89f771a043024fb989c215e427f4fb789ce142a7dace9f05353e8e0a18fa29f6717ac3304fb1874e15b27d7c2d71d453eb63bc8fab9d3e0a527d4c1d10d393e9e3a08fa583a615f42824fa380ba1a9e35380d09f43123425d4f8d85923e327a2c57d1e893e7e24387589f3b162432f4f9b8802106a121c28904853e5e3b882949f2b3c6414a4f9385b21cd47c8c2f31f1f1c043d14609859e18227c6c499024e05827c5c4990cbd3e267788f409dcf12e420087370e171c6c20d46918cae3b9a002c6910e160db40024f87858e0af27c2c59509da149223bc4771d551c4675281e48d930e5c2c986c90e213e0e0378e37859238da197c32f0bad3e0603b8321006e008a7bfc0c301cd3df61678163167e02e47554f7b836203fa395c7790e8213f20a2c72b02893dde31a82c50cbd32de3378cb69eeb16cc14c4f7389c213f277bc5a70b523bda7b8c49f09ad3dbe0bd8c589edb17ac3024c19891a30627b5c64f0c9a0e841e04469890e11a21a3c2cf0b1601b41254335866a0d1c0114f698afa073c13a82309ecf0b6417a4f6588a22f62429c05700aa214a787c5e11e1d3d8e2ff8f618cda187a7aec0cb05313d663548e7305293d5e3368f4f88ae18827a6c45d0c413d262fd84e51c6139a624685df051a0b6c7344cef845233ba7a2c1cf0a093d0e62d84ba9e7f0fd426d4f2d80ae01543c980510036003c2c18f2c9e7b1a8c79dc70d08353ce625283c09e6f167c2ba4f2d87820fd41a74f29852e1b843c18e869e4b13fc78cc6d90db93c5e14482969dff0b3402880531dfd3c5606581648e97176c16d874a9e2300640f24f0f9cb61a72786c9ab0ae13c263bc8e9f0d393c1e27084fe9e03006404081e49dff127c0d681629df3100c20e4eef80ae014c24a8eee9def1074779c2971de31b843904eef8816120a775c00f00320762773cb4304993b96125808100ee0a0a771c00f0032077a770c62f0d6139a63178e689dbb1bb43724e978dc23a5a76dc6870f053b661fe83c09da70a2c7444559804a01147a285589da306941894ec580a2014c24f8ec1834e058a75fc7270f393af6040807705012eae5d586a89d5f2fac20d45ab8e821ac42d584fe9d2f1e0c3034e6f8c5215ec2c78eae9cd315ec0fe87891e160aba0e3c1c70392175a72cc1b903cd39562f986689ca70c2413f4e4f82fa022a726c25f050138be0dd82169c4733ec0158d169c1f0bd437d86fd1d3e1dec7074e218a6a296a70dc57d1cbd31b6297852914ad31ae715860698c7138428143558dc6384a0cfc19f06a9317e7a5846a98bb02a40508cd698b71c4c3614c5980aa09a40454c578b0615ba05ac0b1016a331262ac0c51d5519f601e867c98a700e428481de989f00e40114c4d80fa01ec2ce4c4984f60b2c2c580670495311e0bf80bf01cd31162b082d303f60aea142c5a50cc109fe142807b04fd310673986fc987f0b6c61ece131c3e) (ReplayFast.packedGroup 6 0x12ac252863514e62ca48a94a3380a64572518ca33148628c451d5033891a40ca740c4891d0145b66238104a0af41848ac4a51a2ae0aea519ca3320ae2942535c48714f928ce5358a87088a28ca8b5c6710b4d2ace0298019043129ce2558dd894a3294421e8ab2947729cc2208a3aa2d317ac5604973a2d211342208972a2d325544bfc443129925a64bf844312d1459e316862b12f545961ed84b0a2c725c433289a2a2c305ec0b0515f8a76254a804c5db2011457615e82bf00aa455a8adc05300aa0afa8acc2c922ae008c0918218896f37ac25b8d4aa2af0a3c1488022a2ab014c0288164a2a7361c65f81ef1b693a262f08e88a2a318b43158ae0971f1e0c5c740a5814a0ff28a7c457054e39428a6cb150af624928a5cadf0af623fa8a4cb130af6248a8a3c53d0c4545160d48314a1e70364879514382120af2212c5c7084a18727c8cf910cd145060e68294a27f15ec4855111810a062473a45a78bca161c71b4563890e18ac3c48e7f0d5a1c242368469021216c42d385630eb207ec8884eb588863ad289ec6290c5a2b8a78ac5e10d521ab4739815f053208bc02c8f14a277032c0c68160a273117c34a5137839a3fda89ac5f1214d44ce31690ea94f312342438a78a26318d4011828f1fc144be581853514bd425e2f59096a25b2c0c2be891ca25717bc85346e39c2615f437151299dfa38b671687790b663eaa893c5a91f294496490857d160d448e78c8c2aa243074c3b4511f85b2199288ed0bf12013dd67398f74a237074c88051199302121c4c542199cc20af4134821890974464425848b12ed4466243848f1091445e2ed8354a22b176c5c14ac18bda17bc5604b8b8bb62e2a889c10922230b4c15f510f8ba60aea38ac7150a0544367158604a21714d47165109888a2aba86ad0d518c5441e792829aa20b387439a510383223d9a5dccea302122ee2880c5e117f1390616c8e409d9309d4720455f8b1e157c7648e54a1ff178454990df11cd43f646d848711b9428e24390a28d071a0c30350fb9cce3db287cc2d904853dce2bc8c6b1ee5431613990c4a1ef10145394f3b8afa1ac23a3cf731e761d1a87ac4011555397672e8f72a1e706940b34e0d959e177c571899f12422c5c57b862d0afa074c2248e0ca1c71b848714acf8912123456750f1888e106a71bc6351c6d1bf638a86fca1df1e84876c58f0be61982875c4031d5d43a61448ba38ed62e8a873c1cf1c59439622490d2a1c716a414a50e1891212344bb4ad58912123456a4ab5887e2ad286fc1d3213942e624890b8a1bb16e42de8524a1b704c417582be9de73bcc21150b1819e12448588c62a0a710f420090529e5f137c2f68f2ea1b30a242fd86788a2313942c785109767142c1a68bb29d3b0b4c74e50d7a0f22a0286acf190535434e31485eb214d431e3868f9a9edf0b2424b839f024e0cbc23f85d5057a0ecc0b190c71edd40968128c28a1a310048298f169d5f177c75750cf8db2318a866c1d3213342647094fad83a60a247d68e86a1973a1c3bc90c98e82318a863c0650346058a862c18d05ed430e29a9000a18306c426a50bf83a63fde1448294865f12641648ff6865b0cb41974fcb9f96190285ec2c5182142ee21f8449155d42e685b8aee8abf13942c7855e97f32fe432050b7889242d60679054a1673c6414c50b18e8e1d24370870d21620a6282acef720a942c62da84209d433c5c7508604a15f17b42988fbca15b104c096847ea15710fc43850a98dbe1b8438686410b5a1082805c0cf20161082853c5e1170541de83b8aeca14b14dc4c750a38512101471850a182ee05ec15f509f855203f284ec62b09c215e484dce5d09fd42661448faca02f1f5480b8824973f18d45cf50978bde2b12553cacf08862a9a84ad03d1d0d424e29a8952a1231c54631508f8bea1d62846c08705d5422e00f868e96d717ac5b5508985963042843c25f043d421600e801f043e0224347505f810a021c82f508382122e1a840c4491742182a83fc4010e4d41f61fb808aa0f7178c335865ea0f3110c5364b698af22da283bc43b157541d60658608a0e717dc16c8668a0e30664045506f819604240b2506d823e058a5d0c7790e362e82835c401155141a6745878aa0cf18bc769c5e11da541967a08ea11df9418e1ee826b20bd41860e481bb0a15417e10f80210d1d2dce2f5844916e640ea811d0230f3941762028a70a0b711242258a4ca0b310fc2258a40a0af112c5274673887e25c20c7c18f0ce54156743900d8ef23a7c38d900ca0a73bc420e505181520ff280fc629203d413e29e84e720954136067888a97d72fac210504b8bfe1492824c88d019e2a5a823c6d7052941162c78a5aa087163c57850418b1e2a5281fc58f132d28c6221844d146140f67da8778a077100c23446af819e40ea1b7c36f0d5d3a062018b671d02106a81dc1911e2e310417b503989c20e5629b8394978b10045e250379ce61cba00ac01503bd40d60bb8314a06711242115031997a0412817c27b049d30462f18c10a05b0a247a4502b970e3a2c34e451186a614422b2c4e50b1e1592814c2d713a53e863328c1d1f41409e1fa845909a12f1606785ef178937e66fc8e12a04b1c843708f169f8b0a240678fc51c25408e3bd8efca04322440678a9ca03f1ac43bc8efc8e7b0b5c39e501d8c52))))) (q (q (q (ReplayFast.packedGroup 6 0xb4c2b04b5185922d4288cc5dd0d120b248018975133e15e4896898122321e243548e7f0e3a1a6c25281a52352465e0848160a25b25d44cf85792006463c1ff840b12ce123421d8eae9847308c74751139eae171c514511183a222a22b0c2a71da10a16142856088cb121c3c48e7f0d621e6c2fa86650d3611941698109050e0af2719c69b22261992344c2ff0d12284e896857b0af22452344c6890212444489e82ff142638cc50f8ad915721a6c84ec70f0f423ffa719cabd15b61a6c243870f0d8617844ca4a138d1204242529111227a177484e8a13232e121c71984870d3640143988a7107fe28a28cbc8ff1faa25f2509c5dd1422284c50a509d8d1217740849111234644f43c48e7f142f2b9c34d8ac89427121c8b9468985fe1a248cf82ff22221a245858991143e17842fb91a105b21d62344c2ff232e444450986890592129489e8a1705a60af415f85d5050e07ec51482d9213946760e98f14a13b231c0e991851e29285e8888a130d1217742528a171faa44442f1909d0baa28a48ce84870bee1d628cec8e9233a236a84ec2c90daa06640b080d9213a17a43ac9163891a43f27eac1d31f3f3ffc7468ff6942f17747cf4689a2c61a22509c2c9094a444489e89a314260b4c15e82bf0baa0a1c0fd8a1703a63c54246848714fe28a606c84570855285e2ee913d11ea240c20285fd090e3f54270892094270b24252913d14260a2451486fb05ea06340b080cb142e469a514c5dd1d3e1ac414a848703a6240a118c23100b2058a50bd0d503a6240c14491a49427177489e8a17142628a414485fd090e10142708e30a353032c06c8c2912cd469e8d28ade9f3f284450a85f51f3d458e16c89468d13177489e897d0d12458a8d2c4871d11468e2438ae6a343121c56c4689890e1a228c1c1d12305467e896857b12294676246908ea337123454751998baa46328cbc579225944461648127231e175488886d4a32b12344714e5d8c5639728c9c1d31f4a08bc3698748a223049c164918f0baa2acc24c81992222058c1d98480a323035c0348164a31b126409382c915661b540cc91112319463e09382c910262ed41cf8a7309614636240918b876a058a8c2c48d23094626246848714ed461e246848712b5460e7fb8f191e0d4606316862b11f945fe144917d83a645ee7ca8f06a2e738cc34d507d81d603bc0b0432d87ba0cb434743f187e241f28b8c1d31eb145660e988fe8df30a2420286f8917f073c45f509d8c6a0864730801d004210540e34db98bba4272659c26f0e21166e01c81d885ff0bfc2cd917085ff166c4c3859b133636e4093859b05fe169c65986170a7a18542a1859912a6111c4d1903f1bb940b67438e1f0cd12dde2f78b769b730cfc17f917d205a14f42cd83490b4e18544c389631346266c13f8599207e254c2238db9114a09d44a3502d8b36261c2cd834912c644f42cd897d091a100c816844708361c6473f9005021232ca816c48d0bbe166c44c8951196615ec08491729edf39fc2354c458e5e1c7462d459b85fe45f42cd4c0b888e10ec5204a5da26e234a502d13711fd166e2cd8a05024e32ca502c59b1ede302c2cd917b067e0d2489e8cb3021231140298a050672048c8ac913d0b0e2ecc0e59100940b178424386b10d861e6c3878a05153e100c8998447205a2972502c487200a43b48209073140945661a4848d14f5302e2cd8c0b22f543be20e913b1e853dbe2738587094a0d3419f850b14760ce40dc9158981717841a48cb30212302c53c916b229a452c8028f4b2305302e53c913d0d861c3c54b900515bd290e8b284828b370bfc2a182c90b0e129451d859b024e290c539834d0672455c36ace6118160af22cdc2ff0b4e185c30a84a50a86161c51d91810a7a45ec1a482c9069a166c08486d50672455a2cdc34d05fe169c30b8615094a150c2c38a3b06723dbc8ab82c91cc209a4175859b02f6041236ac6d5188b18fc8b5914d229615ec802891b0e1e43ba36ac62b0bc2461c24686c30e1e1b54246900511fd1b562f0827f0daa28b48bf8a648dab18ac24687890daa1b0c3878c45200a2b728c3c5e1230a238c54f862b0f121b546228a94a30b121c53d51839ffe289a8c0d17b06920bfc2d38617152e18542a1827f123a289c52f917f84ea111c6cc4b9181f62e428bdc2ff22f645f633685a6a2f745ec57d4cb3894a161c19f834d147632ca8bdca1b121645e613a8f92a2ef01f425851758d621e6c3304fbb85d639d258bc6290c562c5a731c5ef1f76398a737c2891d113116737858f09ca3112733ce671d0d45ce719916ea2e30d244b1516f88061cc289ec62b227945b65c786e1052a16bc2d48b82a00b100c2354cb3859240142c3850b067232cc8ac516b952e15ec47151539512113451e5057851217c415050058ba613ac10c4ad3891a12245694f6f85920af4519828f22b13b6613a82f292ab3b644aa8989088e259276cced9200a11344a54ed9929e112c4ae42ff85920bfc5a8c127148629cc258839f1026175434c8e6094e701fc8884a439ede3fe251dc05100ae01dc0418ed885ff0d2419f84610b4e28ec8b58a7305fe290a539c34d0672161c1648a3320ae2942521c1a51486014c03f808101062d42521c34d0672161c164905722ae45b47304a3b86920cfc51884610b4e161c2f285090ce2) (ReplayFast.packedGroup 6 0x15e41ca874e94df29bc2bc862b0bba243c56a90ce933f17ac1ca474f8df2261437c88a10e9e267c2f58bcc933f1be44c5474f8df205ac4c447298e5210da37cc99f0df23a4c2218f610e9e121c316912d11dd267e37c8e931ec21d3c24382c9133e44ac8d5c44d0886233446c512b8bd615e431685dd03a61d6435486c305a639cc38782bd052a04242da846a933f1be4749844d08863d843a784870c5a267c89588cd867a2332895c5790bba433e0e990ce9d273a4c7b0874f0df20bfc243862d235623bc509912aa35717742be9112a3532ee474350e98c5a44d281cc97323212ee63bc87771e8e38745dc846a96ef128c06c81a502c204245bb89709c5715e40e78e2a979b13842bc8bcc9ec33d840b5903912e70cf44b950398df23d840b591909ec31d3c37c85dd1d26228c2be84870c5a0d5261ec5eb18793a4e3a78aa70df12ab62518487113a384c5bb878102121c4c74984ba954f15e4243862d1ec11d3e37c82ff0e9e439c509897d155a17ac84a9039154d42562f591a9212943962709124a12b3eb447e474f8df2267c3a7897d212a18a45378a7921d223f2537c57923511d3e37c899f0bd618a42ee82c9024e463c15e83ff0e9e4394221844911b229bc0e984e11c65439616990e5235623bc5b5c66516d61e728d5c2ff142646a62f59038a1cb0b4c2f590e5091a2a5c17f8a1320711d3e17f8a1322761d3a8c8c443200e256289dc48d12c51d3e169874ea12b110c2248a6891b3110c22488d89c1f383c89d9094a1cb15f42f585dd0eb127fe4ff88fd11b615e424690e493ff18a40e9912d091a3e7c4ff512d8afa446a892c57d0a0543fe4b490fe8a07074c14482950dba1b642814aad955a267c37c90e722964466877863911fe17c40e9912509c244642da8f959f2a318a892c5f1154e3eb288cc5dd1c6543be2f890ef230223a422190a6a1df43fc553907f8c56446a556c99f21ce25f23b8c1d305121dc237cd0ef02d6467437c810915591be6243862d08c6467c2ee907f0df2446283fd19f0b62138483f8ac2a233121c3169118955b05ac877919d090e18b42d484a3233e17741648e6103f62ab427091250df3074c37c88f2955b467c556891ea24b4674243862d02d644668cf8bf98bba2fe2877c5a902d62b94873c40b231d2dde2218b769c1b176c86a88a8979b14dc873499f8b52176c0b5899f227a29fc5e68e0d0af21ab436c9119120644b44c050df8bb615e41aa4bcd94fe176c4738a9b12ce14dc86f499f8b52176c17f8a9f091a11245e68921224a444c4cf4bcd8b522a7c224848d0592049c73081fb0932176c31585790d522f3438e839109060ffc87745a982d60bfc584816b15f205ac2d48922934b0a242fb87268b5346442d48287091a05ac8cf85dd162e45c48ce45a9a32212340b5919f0bba2c5c16485a9134a46a457086b10f121e6c73f900502120af41698734a35305ac8cf8b17233a074c2ee848d219f433c356519d82d626824d2c48d0bba2c5c4d281d317f116a6246919f162e0b2409384991cc207ec8d482c9024e39840fd82bd05a61264246919f0bba2684358919d0f3616a474751a9955a26928d3d0bf134946962ea918ea33f15f42bc891ea32305ac54e517385fe2baa8b6d13512d945160b58b08a25b074c63151198892123489950ff8afa177487f911383a645b287fd16706a93c9e14484891e4d43a62be91349c5714dc71550d58be243a283fd1510bba41fc270917315c141fe83f86a8a197432c20c90d4a087266c7cbc62b1ec317741aa4f5788ca120a783c57d0af22382715c6051c563c1a7a1cef108413c567b786d695c745140454ad795ae242a0b5c16b05fe2bac0b58ae315e538ce1448f9695ab2b545444b518bea101462f8e8e95c705ac5a88ae312152b46568848915092b8e270862b15af177456889871562074c14484050ee317f47cb46898bfa0a243b8456380d23f4a2b0c5d51451119624c812705920e8c8c891568557410c57d423183a644420b5c6890cda178c17f82c902720aac1188b5102d626442f0846515ae2adc2438e3315c5119617f868904622d44155813902d626442fb913d0d82178c3368e330bc20b248c485610592158c358879b0cc2155c2328ab88ac3178433688f90af644b20b5d13d05de2af456d8b071232265420284870af6178414487891e9239fc580869b0bfe05ac7ab8a9284631a24360868904622d448c285609ceb42fc47f45618cda178c2b08e338aee38da2b0c6290bba19b416486b10f36158439a4ae38c521ac43cd873505a61e2473f866d0d3638cc08480551cea097c1538310955b074c1448f148463446434482ff1ec208c4360c4a3222508c616482ab14fe44f42ee82ef0272284c3c48e7f04622b8c5628a9b02d61a6a118c5dd14fe1ab40af87891cfe1aa433682ef0272138455682a7034a0c6413990ff22de04240b588f503a61294118416b8d521c743588737087630a47a184b9016605ac04e86c0a1ff29d4202907f851217f43934a7f891a121c53f4aad955a29fc14485fd20fd3d8688c868905fe463c1ff85c70816049c24c8b150bba3d842468a9e9ec318ac2f1866d1eee15dc16486a90e3a0a9c0d286211ec2058421c85270196107487f51198d120bfc88c8b51233e468e243897ca33f17dc2ee866d0592284c896c7590ac3)) (q (ReplayFast.packedGroup 6 0x107c1da85568d13127c32f83bd1ee1155e8cf85c1050e17540b5849f059218d434481ad0cde197c4d08a9d162e1be4351891f15862b840e984010912155a351cb1702d606b42ee849f0592138458c85f715ca0d5424486790d461c643878503883a032c28181608df30b24093918b09051a268cf8287162e268437c87570d12138458946898bba1a241aa84890d5238c473985f7234e249a3abc5d502d6127c232c1270906015c23246f991ca28247ea8aa08d132aac2008688876b0ed40b582c9093e18d483d8577152e1d5c89e8adf091243aa1dac16b0592127c31a907b0aee0a1c37c83b50ee225f447f81d31f291dc624491328df31d5c4718a7b09c218ac4b18a71080a1be23abc16b076b0b2424f863520f617540938483076a3b023a7d17f12cd1ca649181d31341140e084846a883f140c20f470b8592047c53946c39ede1e22330c5f50e52198220fcb1316322c5c8cf85dd05922a7420f8ae509121b0c563441f953a05ac24f82c9024e0af473081fb04d21c2c254819d176a3fe40b083ff0722032c5b487570e3a107a281c16b0a0606b43aa87708a07140c47c8489152e122454f8a0711c63ffc0e7874e9203127c0d3881691f305ac164849f0c6a41ec8c6850315be05ac164849f0c6a41ec8c6863909c229ec5548401155223fc37c897c919b17fc46647718ee2047c47ac66b093e305422e84b311e70fcc26d477182d606b433582c9093e18d483d8163077a117426d45039426140c8998770919b19ac22c881d8a8218723b8c62d0592177454f86c314e116a62fa840518be1982281c16b093e284c28181ad0eaa1dc42ff881715be29ec5548add148e10042d448178cd6116479f477182d619ac22e8bfe8eab0b2409382bd05c20b8c3854503942605ac31a82c9093e41ec8c6913d0bba140c4be470b85922acc0b581271ce2022c1cf84a71ff11be62ee87708d131774344911c8b5314ac3a3455da18e1b7a2abc5dd0d5a1b647578c6315310e661fa83988a0719043708e7486ab100c87b42ff87f20fcc0454285955e1114142416b86aa05ac8b94285867a292a0b5c35502d60bfc1428b050a06110c55b450385fe05ac1aa8285160a244c4c78395839a4262142c5a905fe23cc50982870baa0e541aa918f0a06128c37c85db0c56205c385916d0bd63a1c202862b0ef21ddc7a387550ed638741428e088a070d5417f88f30baa463c1ca881d0a06205c143862b119a45b420085eb0bb618ac7438b730ef21ddc3aa876b1c3a0a162ae8557050923ce47985a986aa0bfc2d490e7234123ce17f85a91426439c1ca835511e6110c226833d147d23ce31582c9102e45b42f7840523521c2a2d4c35505fe466c2d448cda26a257a40bc62b11f215ec40b481d952611243854817a26a25e2385c62b123215ec88b45a985fe0d541ca85030c56284c88b4503a17641e21cac2ff228a0d560b583950baa0a1c147829106aa140c4c28af51212074c14a86e10f0616a425185f1103a426430384390a6a10ac4668a4c8b530d541ca8503130a24242be8a8315ee18a488d91a5159d140e1ca85d50b52128c37c88f3102e1c2c2d484e10af20d542ee850311ee2b5c47548f3872a0d5440b870b050e17c44bb84e10c56177474387790ed610144b54817872a0b2409385a90baa23ca385c16b06aa2be22d4c70b0b520d544808a6e8e1716a41aa88a10be22f321aac3950baa1c2c25183550df310e45ce43558e16205c1ca835511ea1be44b98487133b433447e4973872a205c385835511ea1be414382ff142625a62ee8b8f0dc20a540e9918122691be625182870baa0b2409384830df2032c84b8f2891eb0d5440b816b123e467c47a915115c2121c88d48f58e16128c1ca87ff8baa423a1aac817072a228c2be816b133a1c2c2ea85dd2192459c4bd848706a91c2e40b83950baa16a4385844912c23c1c3ff8a9b11c218a488d848514f2049c7ab470b8b52205c84b88f512d224044b988fd11c21c2c7434973a27a44b24b4c48d1f5a238247ac5a9102e0bfc45189610afa12348528e1317a61de2474c1d32166318a466c0dd0666008a40bc8170af20e542ea918f119a439447491ab09c215e4315899f11ea101470648e991d2240c2219094919b0e542ea918f102e138431582870bba05ac2f888cd113e227481c8405174523361ca85d5119a463c83f881702d60b245bb85f112d238aa466c9ff1202205c27085790c5625cc88c8487154e43a4221844d11992a9e2ee912092e727fc480881705922a9c8d18972954f227c44e8443155925ce4ff8901102e05ac87f8973154d27fe480881720fe433c53f848713fd433e83f8901102e15e41ca828721de433c46c90e8a19f15e431590a38bba45c283fc901102e18ac0b59191230e437a480d1a5072923ce24c907e902f05ac8ce84e10af218ac1ca85dd102e23cc2fe91a52146240240bc16b233a16a427085790c560e54148828f0bba074c38a86a9090e433c40b834b066e008a867c3950baa16a4864c4a3211f0b24093907f8906036437cc4a3076605921cac6f9072a2bca7b0d12709fd2b5e202862b21aa111419e88ce872b1384315839521ce1be456b474fa1921e6a361c4050d86423c38782d3228611aa1cac74f0df20e5448481d30afa16a457b85eb0a6e44a2749c57920fd0e562d485f109c2) (q (ReplayFast.packedGroup 6 0xb5c36d4c158b8e17240644a33859201fc04082eb14652fc662380fc97a70b340d68b3e979b102c2078eaa82f72e940bd818102c52ee627581d50a152e8e830821e972f05dc7554a7f94fe28ba5c9c023024645725c7c0d9034e114426a815d08ee10aa5c6c17b0da92e0e622903a93ef07f411646f98df210fc22589f696ef3b340684ae185162b825b9c0d91ec92da611182f293db18bc31589ec93b318b431789d896b3014c02a8e60960b19440b34afd9b1a33bc6a94af79d56058a555c05715552bd60c482bc95c30b5c15843d187a23c8403948f5824a23d256ec65f1c92058a56bc4b109012b5612f82650add239627488e4959f364c67b82291ac12396285803911c9166e0de859a958706047554ac183fa40aa559c01d16b12ab60b1816700a62a8405c8f23006e01cc555c32100452a9e2ed901c81cb02c407242018ab60802550c021003a18cc7558ecf010e2a665ab8072821713a408546db8db60a52151c5f7054529fe16a89f294fb0b5c17a4a798552040a539c35521ea29f24dbc2d9136d29be0e68a6784ea08aa530c1cd03ed294e0e6869c949b29fc56a4a4b86d60de464e48cb919e112446548e589d215cc7aa850a91ab176c8b48b82888f2354486844711c9042e085856e949317ac81644cd8bd613324dbc2db136d0ace16b8e8f17260aca522c1210332058251ec2a91bb5275e0b3816503323aaa4d4c9d71352454a504c199031527fe0368f3893eb17845c649d794ce2a842238afc9353112c2248a52933f069c269499d9b7a36641788d46931f0a4c192498585b626a24bdc4990242120a4bcc6e70f3902f624f907a817702ec05e85d68347068c83842e982f60ba24bbcf091df925be16a89f08217161427485730216142c01c81d50642015c16783b3094a0d1c1328283014e008c30480b902c5042e2c285090215255e031816292a306ac04580631ef923d6209847e91af181c77e8ac091a3034c0b0410b859e09341238063021522a616a82428aaf155c2748585041e15cc02b856f059e01b4252834d068e0e94126826503aa0a0c05380230246058a451c2d912791ffe8118fb28aaf083c27485850ae6155c02b834d074a455a3aac2e113ad1d3e08f82be8dc71614318849f196d155e16782bb0b4e0c0c1a343b5859e018c13d824a833b0ed421c819d02d6127c33781ad09aa1c2c26d83f307f20b2425981270eaa058c2e08069077a30fa26cc1d3220d11961ef838e873b346c5a7839d1cad06761da8465033a0cf426c85570dc6234422288ee8dc717ac4518f728aaf3a9c46b44d9876a1194509819d067a136484b912f0aae244c4a8844512dd155e53084451589136619e84e109b217ac89290931ee51366315833d09b2155c4ab844512e913660b5849f0ffe1b8a0cec465076a284c26c819d123a177431584e111c61d3c2f588a51e4e23fa3a7c8a9120617c4793419d887205ac0d3819c89b311941da8a13087205ac0d3819d09b22a5c4cd913d14262b7c244911a89b310e40b581a7033a13643a7844b12a623d4523474f89c21d3c2f5896303a6442c4bb419d82d6127c1648635024e058c0ce83bd076215847fc85bf098513660b5860308720fd40ce84d88e9f14dc3a744d982d6127c0d383990c9a0fd426c870b05923b14259808907b63eec68d8c47029e427a4bbc9f51faa28f247ac4891d251be64fa844513f9119637c892313422c647ea8a2a833b05ac24f82c9024e067436a85d508c906760b582c914e6067426946f982d619ac164849f0c6a41ec60a81a70e1623d48cc86f892e7254c21e897092d3100c24486c2923f3f0414a4557851217c427085dd03a645f47198535148a101452443b582d60ed42ab8451123d258620288f0923f18d40b5849f0bce0b24337865f035a0ee426d491383a644a2451c53511a5158609384828aaf0ed4451855702d6127c15485611226311c06c810092270b2474846e38592049c5cb870b0da915860d3816a8aaf0ed40b5849f0ac205ac1da866b0592127c31a907b1146179c2ab86e3024e047c259808905d61a6415d48f980f601e4175455782d6127c16486350daa29cc0ce85568dc7127c37148a3876a11440b547718a562c3a371c3b909a10ed637183b51336433448e46e38c6a05ac24f86e30cde0b243b885c10cbe0a1c2ea81ad076a1be4270862b0bba384c3bc85f10ed6228c82e8a7a9147100c83547718dc61d54270862b076a177447c877111fe100c86a88a48ee31d5447c87710be243344d18e87080612241648bb88ee343344be475785a63fba371c3b50ee225cc1438a130eae247c37189690912244a371c62d12c2228c24486e292e725cc1da897912f625dc244897c92f715e431590cd11fe122489a49798eae1dc24bbc5791f2d25ce1da8771050e238c2bc896303a614dc8bd492784c60baa371c5dd0dc5247e4ce897a9227433447047718ee2284c1da85dd0be244f447c8973123e244c4938ade92e7229447f89278912429a48fd13d0bba244c0e990cb214d244e89e897d09122e0a47cc5f111c63eb44b1477194260ed40b5849f0592049c15e82d30ee223e461e89a3124a2c5456481d30bde432a47cc8f921a6410a47cc5dd1346444c4924771940e2a7c471896303a617ac70746a38c5218ac54d468985b20bca2abc68902c5107e5f88720876b) (ReplayFast.packedGroup 6 0x7040e1826d0312164423c8fde807f33246618cd9036a006404583d507b6335c66a8c7300170c7401f80290636002c38380e30ce904360e08ccb0372332400c825b19ba1e6412d8cdd04a633340f3816c816b0614073409f8a1a027c66b8267199601341308ccd007a094438186bf0112021466c84b1096a131466382f1032d027e1338ccb009a0984666826f19ba00f41288089010a027c1e4810d1ea61b2c76f85930ab6335466c84b308c611e466280b5055a046a0f3cc730a3607cc66d416d8156335c1e2807b02da334c8c381e682db029c6638c7302da013401d80ab19ae02341b6904319b21a2c78987031dea096c66887e519b9461e010807d06c90f161e283c719aa3e5c6694ef5809a096477a4523878e0f141e48cd319aa33742918f96989f0c946275183838206e4163858b04991e663cc8cd8a3033adc6644bcb97963b12031c2cf00c6059a8bfced918824502606c42b173a30324eac62b13a9279e0fa81ef1b1126c64d882d513cd29fe51082d513c926be16c82db135d232616c89b0915729fc45582db119129fe16c82d5117126de4db8a7e935b0b6c4d642c1858e0b024eac62d0c5e27528b9c5e50c4d15660478558a1d300dc06f4c2f8bc630ba4aec5e30bce43a44ae843b088625924aed0e90bc645cc4ae50e98bca178c874895d087e074457650e98bca178c2f3843b088643a251fc43f147d45ce21f8988a2e3178c1548c34a19700cc865516d86420d3a8b3c45d0c390b06160818105753b5e0d084d488e7060c2398ed6895f12bc56b808a9417272c16a8a0aa2a7101421a5151802600841a74e3189f238c2852c0cf2149453e7098e7d1c1545160288053094640ba7c7cf8f1ffd450e02880550ec92b5e041807f00ae014c56b5133858a2d62897c58510a538f62c58e3c9d073a0c237512d8b92174c292512b8b0e0cfc51d4f378106020402b80551e6d44a602a80532249449e02a8053058e0afa892c2c5057d448614182449767161c5d9511d8042007c149511b8af2460a88cc01f0822204c7f2847ca21b44348004e778a6a39da88bc2c7046a098c73081810115424e31f853721252b8e1678ae2a227069406c8608a2170b1c885820b14a1442e011812d22b9441e1cf84a708f93fc61638ff1049543fe2c5827919ee0bfc1cf8d1aa1ef015402b8792a1eb123c35850eb969a43ac63050ef84e215ba3bac3dd0ee943ae1b68c509f573eac2d98500a1d3074454850e787b60f8c2b64e978be23a5c7fb50e59306073c450478580721e141a7490583a2073448250df8b660a5286ac6870ea1434e2f285e30a9925762f285e7150207444ae4ae399ee2b8a2d2c57d0b49433e0d684d49d973b2c27e50cd9e0600aa72ec5791cb9432e2f285e70ecd43260b38890a18714dc55c41dd8caa195c0ee43fb8caa192c1fd81af09b54306276856e92ef07444bb4a618bf6144a363c6c714c142ce14485fb2282144c36886d6a14b1244744509790263f8c23e45a583a6169284ac3511449321e64383711af1424e0e885a4a11f16242854ff9874e3fe276dc2db0be214c47608edb1df941fe1f183db16812bd60c18af498f700ec01e803f18f541e6010801900260b2452849138bd615f44894a9995320c840394e77a186112c8864a259f36100473b42af85b60a34157405d8b0a083c15f82bb0ba6031402e8572822f0f8c08b49b1944a0b6c4d8507182de0274086506b87a60d8a375ce0b05aa1baa7c7cf8f1ecd418e2ef84910d614186335844f0c3940a6508902915914176830905c932707340e78992a0c314c429b8afea0bb2c242968b0ea0b714e45844f119e22022a821c029008940ee64683711afd40e60df8b4aa05f0b340b1502d838e085a59dc181056e2cea65ec105030e32f2813c5190bad0df61be89eaa0470094022501d8cde126c22884d501fe10ac7f7c1871efd3f5e24d8fd69fdb0a341584fe5830604ba7ebc45109b5263e010801f131d3f56167858501793f0633584da832b02740ca44b7896e37b27ddc4e70a7a142a7d6c1c104ce07927cbc3d9064e0d9225cc3c909713c9e2c08f26854b00f41524f61874e204a716c26f03d5169671685a51ec138b671686069edf178486a4b6b88862daa75fcebf1d1d3d5e318858318211e7e37b879e9eab122c3584f4980722aaa79fc43f1c562e9a79dc213040e05aa0acc177025d055e0ac81569e533a940f441c98436085c0e4856c9e4f13a42b74f079e0e1bea791c4951fc93c862768b949d1b3a347a04b878ade07ec5c34f09824e0b2415e4b9d89462e72783c6ed1d893b3e087869a9d9b033c78b4ec585160ac2760c28d05413a9e20084349d27042439d4e918dda0aba73ad07312f23992724c62f051619e2719c28d05aa0a82715c7791c1f1c6c7cd4b89858e2e22706cb95041e443a5cac5851729363624e9026902f127440b456189321582514c4a314512ff6336914e977319bc7f64aa18ad2418a4f6c2c71fad23d624c88f493b316245dc47438c52276228ec62913d9067e31a8aa081cb18ac7a440098cde2ff2002c16d01c90006002836d0a3a1d0c0048001033d354e2ee8f3a9a8f12e460e8e8e8b5717742d54cf784f609e40454cef88a231b2631c45121812a0e0c8848f097528de82d8a37089a2a0a3cbc7971ed9317e031902e988b19fc2b74c3f8516)))) (q (q (ReplayFast.packedGroup 6 0x271a789c9c51d9a215a788cb150af22c2a77aca1f1dd315e4513456b8ad6175a746ce8d1f5d1cf60e5873c9dbf04ec53e4ed99de20a62763c88713222a3c85a8b0894ff2a4c85c8888935f26bc53f4ec185b6199275dc2db0e69036e06a80db00452b4e2f98ad2999725a46654c63887a318a74cc48d21e139ee1d1911880bb0b1c02e49f78af627da4bbc53712ed396e0d8901c98bf0b3462f4aad8c6a2ab20cec4f50339269631489a4973312445cc481b8936206a5aac66f16a92eae3368baa976b19bc5da45238c62148a72bc493220d2f1e0288bc69c9f18c47ea4a33811e408a1fdc45b07f5006e00d8a329b1b19ac6c6417f82fe3b1a726c5df1e792e4e1648b929c4315e48bd4d918bbe42a23a3c5790e8d00262288008955b19245564b8f893e2e3a66ec57b22f926962f089a499b715f48c94a33801e28ca1ccc49d0731291624c8a4499b312d48b14cd78912401266ac491216d27ae33b89eb0781334e01a8e9886070be4181865e99a311e472b4ccf8936113c33584d0999b09b40f54ccb998e05aa664c6e70541307660e8a82998f162c71b4cc58bf63b02661c773071d31ce2a08f6298c712348634c5d83223e3a37ecfe90dfa309a40dc44f08550c167bf881b08550a7e337849f059a0a7c1824c5388a22e72361c48b021e1b0a60ac49f1cf5140e201850297ff032c8cb4bbb8bb6407a5dac49f219d2eae2ff8bfe9717162c5cf4b798bca3e725aac49b18c52d4e2a0913880670d3c0198d1a969f364467e82251b3d2cc6587858f16252c161eb83fc95a713942c78512950f05bc3cb4a6b839a073c4c84a558ae615b4135859e8657447419549ff9f5a07ac4fec26d057527ee2ef8baa92d3160c71b491f8be21cb62ed872c8fd30c942b7479983a213fa3b8c71f14c11d4e21d8fa089ff178435686410db21b8486f84fe8d9b05c4365c5d11ec11b262a88e908bf3110c7e445b789be17e42db46bf8516247a09ac51b1c5904be0978135030611f2350c059044a2bf233ac32b06b919663378f768b270b5416d89fa805f058c01781608b2300d401881648a6b01dc03f81b28a5f3b0486a8a608a471614844451f8ae60ecc126408d811a147c29a852f15fd147e3b88b08899f160c7d8421d8042085c10e826b109913260e883cb05350f7e2248b8a879f161410782c704990f2e78c850087932d3c1e043c58936136a1e1cfcd05750e4e02b83db1c9d0c96326865b06210c2e32e8312860b19bc1668bba84fb0b34162812e822f18c408b8eba84cf12440678f890845096e11582550529096618e86c884a7396c89b41e78592079a11ec2db1f7d08de0fe82ae846b0b6476c421f81a61822100c5830b8e3d845db812103fd079e5da81e70ac107fe83f84b083cf2bd48b241c5831212c20e0c585041e15ca0dac337030b008c279821502e30e9c593416d8b06162c0b5414395a629ac543411b859218d42f38b30821b18b42ef89688193162c4ff4097859a0c5204ac64f1609023652a8e2114c501a62cc859f07ba15ca000c069000100f602882c9007901a605182351c9900f60348b9280530e84005c5831681000604a80010016148c62e400b800200a404a80ad007a002c661402980020254055852319ad002e04b8cd8800300a401e8cc3012a023403d8c7303ca07ac75c8cc903de07cc6668cdb0156029c2908cd7198e334c0058000805303246668cd118e60bf46648029012a3f9c01e8cc30156335c0ba808d007607cc3f48fad19b6070c665851f1dea3c4c08640c998e607bc06481b91991032604a807b03c902be0dc8c4e807f110c22489fc807b00f401f80e6812b025463980af03ea336a057cc73019202547e180ae8193032404a81e318e607bc6298cc88193025463981ef230102be0f78cc8812b333404a803f04c23c4204ac09516f2197432c809f9f5a0bf4126409581120a041e1808918e600ec01e803f044202bc32d8283046e08f46658cc9009a06dc66784cf05f6331c0b38cd1012a05bc12c86a10fd21b348c18753013d02be044828316aa2d4c5948cce813f04bc6624097878600fc25880e1028500f601f801702da334c01e8cc5012e0f3c1e583c719ba336466a8cd7099209bc17f409784fa02bc1308ccd012e06d4661826d19a205d404f403d807a02be00e81e8807b00747748cd10192336c28d816d19a633741e781b5198605c4025803d030a02bc00e803f03fe333404b81e51f5a3d4c0448ccb1dbe0ab408d846309663362064c1b502da042429380c904de09f2064cc15225a14942e880c882db31cc0b6801d0a421fa466d81f5199905b600f816c836b09f40da8261199906d6639801d0182030c5aa8b5303ea336c0f4851f204d065e23184b2830b094413e416d86ca0f7c66c410d821a2d545a98325008a0d9c1b6837919a60e4c66d416984b60802086c09918e5038e0e3821e812f025c639403f98e601e404281e5037233240f78ccd050631cc66781ef199a0c2417d8cc7007e336c639809519a205a40438079010a00ec5aa8b531d6e07947d681eb199e33240e281c31996148428f851b03de175c6698cdd199a0f3c77a8f1320860d9c1b68cd716560c1418582811c520ff201fcc73010a07cc8c0400b8382332c02681b91992330c086826d19b206240da850d007e038c66a800b19ae02ac0f78ccc81c7) (ReplayFast.packedGroup 6 0x23244d84cb38b8232ca85dd0bb21ad210e4218fa0947f0b1451f520792be10fc4b6515fa2be2c12902c491019e3bca901c603146148062469114a397180c8e551ff888629028fec0cb19dd457e29d915f0c060d248e551fba12e2f623c4c789235b38747ff51638b162c82525ca4b193e0dcc6e24e919d221e6a8afc53b1472458c8d6852722be139c84781cb23f3416484c51ada35a14ec51c51ada3f214ec8d651f9a2be14ec1ca88d2a3ef05ac5798a1b121647c44ee51f594be15ec46949fb892227ea878cc5b12f9204e36b8e951cc916b62d6841a825343c40948812a3e711142258a6ca3e307f48a74e7d9cfa08da8f7ce9f226d43f607b80f90625336666c90fd091223da8f6c9c7053547ae03383c0a2fb14c454a4031806200d40b34e6b893e19bc7354f1d8b1232da692c6290c562c5253ace1114e92c36586857b12352c1629d853114b52a266268b0494eb036c6774a0d8936021c1f1917d1a4a135a4e5cf1d00e5270e31789ca9383270422189c294032a242218a74807f00fc506843f1401142e2e9850aa3d33c042938bb386722eca285c59b0a15479e03e8087036527ee06789faa3cb124c32f4b018a6e2c02879c2cd21e52c062988b00839307242b843c588a206c41e2413f827e34f284bc40b092a425a8bbc07922ed3c760498f1c9c1f383c3cd51e3a3c614dc86b51e38a6e42ea8f0c5371231477e25091df08560cdc06d51df869638428eec4b10306120a8edc247216a092a8ecc0370855475e2f584871ccd47563178d52a3a7101478ac48b1e29448e2459122978b12445e251d18922122443d51cf8d3a31045cd4b078c5218ac5834ed98802033c76c841ca39b110c2664e0d858e38328b6c0c9007245b28e5d05b237a1de474f8a5712a6472614481d1052928fe3aa8a5085630b6c39a810f05621e6a51aca3f1469471e24e84daa38b0b3c8e1c06d094a058a718ce311e1d47068e08a62a20b0b6c88251c1a0b626f411e8a64a37f01b44eb40978cde06b404b429f835a3bfc14f8bb482ff127c0d3816102fe04028dec5f10c0d26fe8dc8a56934f16542cb808a8b2726fc2c989a69f0b16547c283d9168126fe16a89be828b05142374e4b80f6392a8d5c13f0e99349622881b29a3f047c67b49d789462f64215840f13ad31e66928d1f03de31e2862cff71e2e072c06590c4a123424437750c58c1243148c55161859e46aa1f6c3ed048d447688e86749ef306048b04b8f89462e3c22881a71ef117be2f7872ca37715e452f51b98afa234a8dbcb8b12d206728dac2f303f609cc1a350898b164222823c1d109be0a2486c9046a36711740d38fc0988b13b462251b1859a12947ab51af83f615ba369c6d31f7146b621f8a40a357162c036824c8da71b4c3a4512d858e44b2887c20f221e07020dac34b036946a63148a648fcb1f9415b8f608fcb160c1d381710ae213b43f24b3b976e3fe42e88b3aa34f0f8c2584b3b892e0e9c0b88b3b0901469627484ce830b3d840968184a34709dc2eb51a1892e1db28cfc5850cbd409e09190269c6b18b471a519d803a082c5cb501b814e406a8cdc28901963f1a8ccc0cf2049465e2fb82db1845140e2468502a32716142b751918cde06c41cc518fa0c2113c2e38c6c96d30b545b48e0aa20f033c2644d33a20e34ca8c6c2891f91462e167806d0b16093a8c3c2cf0b1202f2072c57b01c91d4e16c8752a307122428151818bfe18828bec49b09a1255e0d48956a2f70854730512d841e2f2415f85d303121d845ca4cb38b92173c2ea8cb3225940b62b6857304d640b26c8cd570c36357a5f5cd91052e16bc2da8bea89d713ac0dc850aa2cb2364475843f11b94396224889a920b241487246d38da627da82dd05b22c714dc29d8a56a0b7416c53141e183c201ca674c22319d144e62c38fb699cb01240278ce4a247043c5a85119924a09d45165111858e0aea6d1c275124536866d1842f1b4136ae2178daaa20f37942178deca1e3104c2088022a1bf36542178d24a1ab10bc6e250cf943e14dc51550c7887e2a5a7f1cb2b01123f8a85ccfb114a9045e08b8072a16f07041ee8b94a16b00c40ef49f38c5218bc4f950a99c2e2be4563843b15393fce2c284f3041a15ba3b2c2c7041e1d921e1c5e10922033c7e542c387860b0a155c2ab15e5218602a8ff290bb01e404383fc840b0814430885c9643179c590507f858a0aea70fce131c3e41ca467c44b0892233a821c1cf2221409e069815c8c4f00e43134fe381560ff2598cb31163111de1078f2688e711dc7f184730855408e0c183db1d5a007c5ab406f80de0f027d4c1d11f5214b48914f0782123c1a80fcdf5067e152a778cef11df13976316862f1259210e49f8843021e24a2398c5dd1cb90f2632e865b07910ac63768f47056216d43984e8b9e2e3a2c7ce501d95aa2caa802c44b0c1526fe16c89be8bdb17b429886068a7f14fc7db4f079e0e0bd27f6c4e514c13f7e15481009fab06347c74fcd80a20912173c65d0ca20f4c1734fc98be23f1a7d8c59716813c560878f151e813ebe49c885d019e272a102c20510c30b5416d88609f431cec4944f9d85aa3fb2710c28b03a23882769c491019e3b4a7c4c9472236289a7a9ca9f091a2bea79eca7f1329307660e8ffe938f271c4e4485990b2266a4e3c85b019e24d242cc859019e)) (q (ReplayFast.packedGroup 6 0x2a0e3bc8e9f23912a062d8842094d310642f880b7146a181c3bc87831d3e1c04862899a946b10645134a0580aa014412649d38e9615441574959804a016a4a6c34d00452306540918909122b322a9cacd091621fa20cc8c10aa6106437cc3490df1252e4a5844b088a25624a5c94d087e252a37cc67312c510662a988c10be202dc30387791d3e10641a4833f127a3b342258862883317c437c80b70c0e1de474f8f170196154c46087830e0218ac3018349218a274c7de893d0832112c8fa872c93a70d2489b9164927b29c42228a388aa71be449e8553118228d42f886f9016e181c3bc8e9f13a628147e28a0fa26e2102502c0b70be2181c3bc8e9f23c5274e2f886070ef21c6c4e98fc5069a0ce462d85f10c0e1de474f8f170eee3a5443e905705a60b5475089c693a717c430387771d2a283c54f45538df2154c49ec5f1016e181c3bb8e1d1ffe268a2a9c9d3034e28d437c80b7127a154c24485f10c0e1de474f87830e02431450285f10c0e1de474f8f1701961e0c38090c50eee3a547c691a1141f0b6482b45538be202dc30387791d3e3c5c06587830e02431424e8f470e3618ac85385530af60b247c6918311fd24f630189d30be21be405b86070ef23a7c78b80cb0f061c0486281a7093a28d449e85f10c0e1de474f91371505274e37c80b713a6283c5344a798af62292534c5f10c0e1e043898a78941f274c51a88c10be21be405b8a0f14d218ac853857b24162102507c5f10c0e1de474f8f170eee3a5482b82d305aa271c1638339069a3eb452849d3946a02dc4e9898712e2283c4b149d3946a17c437c80b70c0e1e0c38087791d3e43140b58a690aa717c405b86070ef21bb431590a70af645ac4e988b70802453c2a98f6e950722ec4564a79909e2a0c4c34a358692230249dc4051e1d22ee2f886070eee3a5445d48c1816e24ec4608a352402481a51ac5f10c0e1de474f860324023c5c85d80cb14323ef451a8ecd215528d62f886070ef218ac808915e943347cc51a493d85920584623909e9277230449d8ab9067a484a49dc0b72401230646086f90be202dc303921b0eed237606c8fde918302dc50c48bb85aa415a37cc6f9016e237445d48bd85a63a8245dc9470be2181c3bc8e9f10be3b3450346f9816e230445e88bb1406069c2f8893d0df218143bc86ed12763f7c7e791b30be218ac7c6872d0912285249dc5f11276181249ec5f10c063ef4303893b81961de474f8f17128d22ee501893d12761be453c83951175280e501865105922e3a53cc2cf1406281a49ec5f10c060d0c7de919b127522f645e80b71182069c49e86031f7a17c420b86f90c0a1de43a086091f7124f606585f1016e181c3bc85f11d3e3c5c4a1893d087e443245ec0b7118229e43018fbd1fbe22f48409213888a472a840c5f114f23f7c30287790e823ee674f8fb89fbf069c3044fbd893e069c22d8fdf188e0584328839894f317c406580d91f7a24ea501c49f034e03642288161188e03fa460c8dd007e17c405b86030c0a1de474f8a0308c2420453c88c1226e250253cc4a50c060b3c036921302ca311c53c5213819637e44a05081816e23745038a11141f10048404a03867e237450180b70be200fc30287790e82283a501c8dd007e02dc2f8862b1432280c77a83de943317c488648dd86922372507d0011431237605b9201143d22f649e88bd11ba283a900c5f11ee5337682b913719b947de40f8b7d0f5d47c613a88f0a3c744dc47151c18c1246de8c5901b22c1421e1269087049d2aae55580c89f733ee4461913712853ee67dc889783a2073c44b51b38af6231a8d0c9f123e224927e7c8c7145a08dc4da49d391e23f3c4e94e498bc239228b3c6032381456e25291b6a2a718cc8d049578596255a893c5f522a530563378c14878b19bc1e25117893e46ca887c2c7221d39ee24b8e7a955b191c5564ce580963392840c48d210114be2fd852e9d7f18a475f43df891a0f7a885c66b22cd436602891168b6f17742db46a184e61a820daceef036930365e68c0c9e1f178486c48e58c5e3c3a465c58111c9042e2c2810a888f232c2234ea1a24e442a528d15b14a1337616a88b491bb0a2466e48cf8be23a82465c8cb119e113446e4a69a412478c70b8a68a3c705ac904515f951e418c4434a69a3ee12345038a9711c647c44e4467b8cf61b52432c865091629a243dc487091e21ea41ac835091622ba540d1891501430e0d6849f17a602e48174ba18a6e278227ccef917c202cc66b40b7a41a13e48af9215242618ac05b863f0a6e0cf454791e31c262e8420090c2816f17c419e921523c6480405b50c78c9a194412344f9a2be0cf427c4c3181b2396a27cc603241a431c2f8915f08b6430c61d90cf055202dc618843f08023a1c84c8f6f0eee13e490dce1d1ffe2c2a863d19122bd30c631590c7186148660c48070a42f20a45ea8824a01f403c4cd46c3880a1b0a05bc537151d02d608280b70169485629b8aeaa42714dc581521188b626ee33789baa41f3e6c439520d867e457a905d16b19aa44fa904d20910d6123c5425209891a12444405205951e10fc55c50d78512481255ac9870892258a505c9c914160b5c4c240b7820e02dc082445583021d82199c45508560ccc06d4a019402112455a49b1825626c424085d515e926c609584829193) (q (ReplayFast.packedGroup 6 0x1de474f86291aa648744524141828212743188583196e16f441f922f1dfa1de427a8f65247746448e54f658e363a7c724d1c9107725f48f28962906b472442741418c523bf43bc85dd1c921ac474f814109da20ec7b2848b092220cc91d8f170b4a032c41a523b907e24b27b2c83310b520ee33785830c620b14590883b107f133c2c687fe90673bf43bc86ed0e960abc2c681fb18ad05063148efd0ef2177472486b10dda3a7c41f8833092248ec78b85a50196050439d8835915a3d9441a523b9dfa1ddc8828934907f19bc24e85830c620b1432c8b210b7a01bc41dc83b107d20ce27a884f0b4a20ca724c5830afa127477e87791d3e1ddc2f588a5243a39242f38659116d20ce419883d1d2d48e61078f210b2e4592234c39108d148de3d190729c933d0434e80cb09f639241ff8ceea37f2e2474e89ec9277137c49d490f8b4a243a41dc5a5107504a600881289a0f179c6834fdf89e23f7a816c63120593b2e2ee8eca941b01f45065047859e46fa0a2c48b028904a603f81289db3124476c4b3b8bc2411a3f2c7e51675351e2fa8d46a1b3028c86c522f8bce48ba68fc20f221e449470683dd1a3d48d616d8934a46716141078b950582269c034523185a61634706522f8c62161459b522d8a6e2c2a7d2c53712293c6678c8fa4a45716944b352299db622ca872c505122724140e781d121c9111e30189551226111a5b7cb6f17c1240e2ed8bbb12061ac2913c2cd1f15398e2258e6290930b3c4245223839a355a481c62d12052b16314862b158916b638d85ac8dd3022437450f38816125491144a3894643ca05dc0bb21d148962288b55078a47ec4e85223981a290a26dc38b09b5488647183df121543c64718c5b11fd403687889629def033c77b900d0c09487e0678f431d9948764718ecd1081486e6b38ca103de366290ac9631df225f24bfc99b12c6261c3158ede929f253c226897ea427043c4be451f858e083c28f496ba052164c1a988c8929f25ac222894e82f3041c081817901cd482e22591a8a40f0a244a9406f874e133c52a859f07ae01ba900ca9514e20d4c51c45ad8b5a1ac215ac28d056947d632f8167034e19c251fc211147d415e3379056a3cb112c62d51e38a4e37d405b51a38c62468a76bc1a11dae061c07f447b965611ec0645195a32a242a8e8cfcf231223642248a8ea28701dc04082832285448602a805100ee02048904da39b4628aa8d0c3a1011541de83b8a90a33717442b64e258b0207a471284ea90f718b431788ae8aa721ec2a95189a29e2baa82cc2ff1a35330e5898579161111962328cc2927b07144ce47698bba1da210ec277043a008a46dd0591279144e26f8512907720ec248848b11b523668a7857d11b127364f0857d116d1b367ce86cd1c1527064e0843f0892273241dc839091220ea8c2c9dd091a2722568d18515a1277e463857d143d26b64ef82d913591b360fd81090d99460619c8022839301bc03d859f039145d630387791aa624928b2c2bb05d6457e15d81811cc13f3e7e789229a0f12843b64c759a0e31d28a7c57d1215452e0bc830489b70e2426d42e785ce0d8a437c489092221ba89ec4ed1f6238bc2b950aba3ce4142853c0e701f94236044908c942f285c57d509fa08212341555041953e410454b4f8b8c663e2a50ec4f1043b08747ef49df93be0b5450e459f80f601f42cf4cc98bee19a4664879ca13718a48ba5081995a37941b68dea930b0b644c242178b062c9c10b856c8edb18c43b650578c664792824cde919560db46f150458bba426a808c51b0add3f7e1d28b269487290c23f430d8c9e0c348174fcf8afa2c227dec245049e16140714fb98b0601a279fc54d1e7d1e4e1d287929edf160c51d82769dbf17c41ef4d079dbe341a79fd05b061d2bde25283bb10ba2bda525ca4b069d3c6e1308710803f007c1a74edf86ee0db46804e259f5a04d479348c5918a297a66ec66d23012cde24d8cb680d301a42b7421784d6085a570c56f0ae2015c13b4adf991236141b68d7a94ef00dc1a74a6985fa3ae41884a4b863e0dba51ac2711e35256e5258ca51baa0db46e549098f3e19a2369c1cf0da51b46368871891c314f47b148c5a08a299245dc401159104ce0c481330389219e2ee84011d9501c618c831300e2098c59b48498c6612645bc4845835600ba41fc83f10921224422483f8922122c4ad4689a3a229dc24588668833049401142a395c23b7c7a04257816e247a04dc09b12123dbc20c85f1016e266c30387791d3e0d2451a82a304ae2a5a151c0b711760a242f88fc701960d240d389e91f1a2a5c2448ade81373dbc20c85f1016e266c144809b1f71095e766888c819b20fc06788e0813710644cd8a6912123dbc2f880b7118a181c3bc87771d3e3a5466e85f1016e181c3c187010eee3a5470e87791e8e0a247e380cb0692127c0d382c91f1a058489e8109123e452c8a6916b08062d9c16c907305461a2479f8e25019a013c17a82570135231646285f1016e181c8f787789213242420c8a69133617c405b86070ef23a7c3bb8e9519ba44dc4624909883229a47b7899b0be202dc30387791d3e05ac89b8909107e33541a488e09dcb01540288ee494d329a420c85f1016e266c1448f6f1f730d248248fc69edf10644cd8f6f16052b362f88acc9edf17c405b8acd8c0e) (ReplayFast.packedGroup 6 0x111c8168a55010e2f32223c10909ea137413b84fd024a273439d8a1685db46f43bc87770e823874800899b1f4e22d44778ec1119d04ce01e80d900dd02b62f8803d00de451425282cd01b20cf425180d702c23de40328133015a06740918f6f09e102b603782cd094a00f406c8f7902c2128c16982ed015a303421c83b30c0a3ec43bc8e9f0dda44344cd8fa7131622d2099c06f059a129401e80d902c22d7c06b833d0266067409182e11ede3ee2099c06f059a129401e80d902c22d7c7bc84a30be213d41768133015a2f34606827108720ecc302857108fa1de43bb8a13221a27544cd8fa710f644d424388fc815b0efc251409789ea2ad44898e96807b01bc0d2806f007a01b4252902f0b160b3404b8b5f013e0d1a04bc06f007a025c30184f51c2e02b21fbcd1f0ec902b6304806d04420bbc09c80ad0a9a0d9c1c585a1073a0fdc2c584a5165206ee1a3918b03762d2a1fbcca10e9a33e21cecb450e9a2dc2056c0ad1a92370467d816f00b6009465240ad81f235446f78d09198205bc4ac403d807a025c056421d921e3b7c03440ad89ea284c037816b0a3a17c44bf85a5244101a691588e6807b01bc0d2821d00de01a42768ccd007901a62c1806910a63cda034c06f059a025c10e87e50b0618c425280d7073a01a446c84470e8613c403283f7204e0f04056859f066215a452882fb060604d461a474389ea45a463590e4873b0b3425282e3023e0e7483e84ab141101a603782cd012e08743f284a500d213c40328fd3019620fa2cfc84d1066315a034c06f043a0b3406b87430b0601ec032859f00d2409c4268833842a008a3a1c09700de0874716883289e3269c419439d9f320b8c074421d80de0694780809700de1294166839d09e613b48b486070ef2035c10e80d302c20494278874281af035c2b1439d873a025c278ca01156a25dc4e0439d812e01bc166839d1f5a05c21d0c3a10ea900f616685d316b213cc278803d172600dc7e94561874e158241fc06f0c161de438d8f47242a1694471890b0a0623fa419c58318ae15b479d91a08fcb12941d384cf1ff226c48d344b38b060e9c267883b134e29521cec06f094a177430587790e363d1c25985a519b2259c770839c8967182c3bc8f470e3601bc25284b30fca47544198a4c896712cc497483b894a0e9c09084808e871d0c38d85a521e11f96450889b0a06227a3a1c84b0e8611e446a44b39256140c4964479a1c2258a1cec8af1162140c456409780de3bfc0d6866f094a180c27a84b300da162c81787e51076060c04b8f7d073a3fc413c82fe812f06b4252806d205e060c2c58eff21fe11e41a3809704d2416241dc1ad0c1219bc5dc8bb507ea153479f8e3d01f230d23f2c4a500da162c3378e39035a40bc86186091c7e3bfc47587e5030626a475590ff012d1f9633782cd176e2ed456190fc896701bc27a84b3087230541fa91cb0896252c2d288e2896712cc3058779130212cc03786030cde0b34252876d09ea076c8c8854d03a22fca259c4f50be212cc4cd883f12c512ce2f886050ef23d1c38d806f035a19bc25282cd0c0613d42c1876d107638ec56684b305a61f92259c5c1059a2bd404b8f09170212ca566c66f0b0638e416684a50eda3bfc4d4809723223e645c08ad50a9a077487e8c6693033e9c2f88f731239259e27a89cd106624923f2cfbf0fca259c8c1898093530624176826904e2315a41dc06f0cde160c71d84f517722edc1fa883b239500560108014876b0ed43aa498b9e822ffc762490f921e262a4b0c9611725111e3018447135127b61d391fa9087213c248896280df14dc03746cb8d9a133c37a858d246d08c619b840b06960612037c06f01361b2c42189ed1d2e072c494823093db01bc36588430be201bc30387770b4a387404d8e97039624a47ff88c692530b1c10789ed079e3f7c028806b22ae294484690d89087268c2f886070eee38747ff89468d972b34037809b0be2181c3bc86ed0d9639dc49a8f9d2426213a365c09b129224a47d08843106604243654e778d9a24d272ec3cf237e01ac8ab4d5380d60d3a421c84312912a0e107916492c30854528493b8b4a354c3168980825313b42c18497036a0d041d38e7b1f62002c0b8820d004604a44d383f123d501be29b806e920f46448b348f78c6e18fc8ba406f80de2b344d148eb8c62162c24e8f2d196e17042de8140919f1694490487b920e23ac49d88f6846308c474b485b819a233a425c57d114916ae2ee86b10b5639740e9887a907f39dc91d406f8bd63dcc037899b15063bf227dc58d001506d61d381c1221e17443f24141841e2e2485b8c490ea901be0a08efd0ef23a7c03781b52392212a0dac06f02823bf43bb8e1d0ef23a7c0da91c9109e25f44c382b11f661cd49188934836b2eec77e87790c52354c2f585dd114a23fc74b828909f625843b5406f8b063bf43bb8e1d0ef21bb474f85eb074e01bc0da840b1ec2042474787ff05a61634706857103f60ad48e48934836b01bc0a083a71dfa1de474f81b50ba207044198935138e3c5a0dacefd0eee38743bc86ed0bd63d84084873b1d1e1ffc169858d1c1a277442d893519aa2722037c06f09da20fa037c4970282160c77e87790e8201bc2e884dd1ec23d940da863f09f906d677e8777220a13d45dd89cd025a06d27b2d2091dfa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x74c5914939a23a0d72497c5e511a124b60e9828b1f2924ae29684df0a2908ce11981da922736d46d58d28921f238c13a8a069207368469348ef91de35d46d381ef195d23be4778c9103e6356247ecca706d232a247dd1f1142123de61388d291df07c40fa8c8287df02241f748d99f5a3f9c122401f971a3e1a008c011003d2356299853915fd23462c38e26919f276c6e348bf8932290a45acba51e66092a458c53d0c3d22be13a891491431244512489f849a406c127421f8672087c44d40638196018a44dc9d90046075c5d947958c66125c84443298f2a3e5c1b0832908f92266748866890f718c42c08e6a8a2317d4876879f0a2120fe1c88e06907716348d2909e906718a43168ada8fff46cc51347e589da19fc8084797894a161c56e4115894a04523a1c8890e8626523a6c5df0bc2258a3a1c0cf15251c9e2ef85e112bd1a9e3d186648d370a2c2fa848f0c52043c20285a91d9e163439787330e4e1bd426e8b868b4b2be42468a9c83ff15f40ff456983a2073c44c456383a236e229bd13b130d14a650d848d140d13f613a88a489e3073c7764479859a069406b445b9482254c5328a5910c50f7e31489c2870f383c7f5430ba352234c8dc81d320890bc64c4900712c90bae327830a84ef2edc26781711ec245dc0c1886083ff18a40ff421d82761a6a0ffc1d30bba13c20dec9a718ad06ee81f899a82ff0154028824a81b3082c83c40978c62467a048cdb9133501a602a8fcc807f3a7c376898a806700f404d858300de1294318860309ea00fc019843900d20b3c036914300c202441fa854d0a6e45c4265860902c600c405c8277203a06ea048c06101920e9c01c806d059e12940d3899f0ede077c0b18ff3037a060c7558ffd171101a60198439007e00f4037860300d20364629840f055205e2034c03f00d20fd446d803280d300cc034833111b501a6037803d013600fc0198439133e3cb40d391c70ca2035c04b860309ea0aa4048817f019601a48678c3b245a3a345d040698be2181c3bb8e1d00d102464b0915715ea09b41754069807a024421f806914163a8a048d0291f7e2b22019c03d013601bc01982cf007e0244030860309ea069c06b82a903be07fc7f98ddb0b1a1334916409180de00cc03682cf007e00f404d85830c62180c27a81a711ba116c27e81ff05e214dc61a8090806700f430184f50066087419e8386843b00f4019803f0c0613d410e83f5070f153429b8a3c843b00cc01f806f034e180c27a91c70ca2035c10e833123961534525421d80de00f404d803f0066069c8e38f2d09a6194406b809704fe129430184f50552076c29b8ddb1ace182c2a3877909da1c6c10e8447070d08760d382e502fe36f44ce80cb14163be445f4033807e00f430184f508b6153429b803309820aa46ef403380de00f404d803f08b613d48e586030a9a14dc22881a704fe0aa461b85f10c0a1de474f83df08f20b2450e90090066087223cc1a701ae1d9c4ad43f3841a45821d2c21522c90e1e4b08ffd0b3d0bc62c18d1b167e0e9453b421d807a0b946a48dc11b3a282c45582f10912169449f411b8b06346c2b68b2700ca2182019cb7300660fcc79683a70b0613045db883b0ba242e417f4033874e160c01940978b060e9c25384a91a36019404590b90ba209dc0928f60807f14dc01f406180da0b3c2c184a5236e45848c5860902c608241068b2b01720a0c7c08f38807f01bc252803d0272180c27a82a9012e0884167806d007e105c06c833d02ca311c2a68d2f19f6345c71180b10d4e018201fc06f012e00f408d85f1007e181a08dc06f012e180c01e82a9013613d40ff8ddb02360e9c064838708c107fe03682210a9a0e2c1b38cf90ab2328208dc03d0c06182c3bc871b1d3e01bc04b806d04420aa467d8ca51c92156204bc603007a0aa427a81db0236025c19e854d129e07446b5411b89ea076c01e86030552026c2c1806f0bba182c3bc8e9f07be087419e854d186e35ac48286b1090e11e420583a7176e25ec0ff811a88f345644be421d807a182c3bc8e9f07be026c03784790be216ac10e856888f3182c3bc8e9f07be11e42b143dfa392212a01fc7830e021de474f803f218a2ad208dc7771c3a00f42f886030ce2026c1ef806f0b06046c2f384a50c0214a420583a706963d8481681251edd15a688a8aa70c5e24e42d288b887bf00f427a8568843b00f4037809b0b5617c431f8639043a1e5c4c283df135916ae16485610ba21f922b4c57d13be23dc88f88f08ac7182c3bc8aa71276240a294c7770ef200f42d585290b4a158c79789968ac71e0c38087790dda158c243892d16d224fa2b1c7830e021de4376894116d224ba294c529113e121c45045298c7221ec243852911f513f607d80f90c1111e666c85a508f100f629b803c89e31aa47ba9044888f048c4684313894a0bb61668fd3205e034c5614133a1163aaa056ced5062500f6037803d222601bc0d280ac81bb0ee41dd8aad1cd502b6056866f007a01bc2f3915b171d02b603782cd007a03748a280ad0266067419b896081bb03742b14133807a01bc8a284a5059a0bb48de87791e8e04cc7e9816100ca042422383b30016269c0c1883b001616343ff8a16888f01bc16684a5026605842b18fd3007a179c17691bd0ef23d1c37687410b06451430186010766) (ReplayFast.packedGroup 6 0x109c46d818510c6280c22d4427884e149c0048a63239602dc6fa81cb2132254a22dc427149e00244a9852714c6472c05b8df5039647fc84c442794ca002453191cb084e27e44a9818510c600245318efd0ef23a7c22d89bd20ca032c0d2860914a6234a22dc00914c6109c4fc8efd0ef21c6c2f2818510c6002453184a50b0e196452783491472480c8198c5b0196291c0d28f8c884f00245318efd0eee3a545f28952830b06144a9432d8c82438c3964185830a0cb48d48a390922033c7374345a0d23d02196c1850012298c31f8a39019e236c82a4185830a0d2452b430b89d20d34163820f172a07043c98a5122ae1dd40a09238830b04e4004806f14c500265328009030a293c52086650f360c2c431832d14ae17742f1834513f219b436091b122b628e48dd89bd091a3b821a2ca650012290433287a30e021e6c74f830b10c60cb452b8953217e4314469430b92a604e40c28a4f00120d140c28a4f091e29942fb830b18ba27e2185c45714ca00241968a570bba19b46018bab17fa170c52d852709be1d64185857705962c820c2c32d030a27e422e82a717561524312418588ba481c0c242998bfe15220c2c49d14ca17dc14c88630cd600241968a570bba178c3fb8427137a2e2c46989bf0eb212442458a39148e102c604833723b2032c0c2895311d2297a213c29910c629947ff87a31286254a14cc66b00120cb452b85dd14ca178c8ad89bd0bee0a3414c8a41053e27e43ac8b8f147210042448ebf148e137427086cb14bd0a7e153845d053d0a668dd8e4f137d00261968a5714ca178c16c82db13f226f4336915b084e297c1968a5714ca0b644fc895308b6234c0e9828905b626f416285f70fee218c23a8a4f053228e41538008853313842ee91a9019e0a6436b86790802290223ac32d14ae254c22d88d303a626fc14485dd2352123c7ac4427865a116c4df8a6505b227e44a982db137a0b1433685e32352109c4318d071eae12748a98a39149e291c2018c0b13f5116e53282d913f2254c14482db137a18d4162866d0bee0cb452b85dd2352472436b845b041e297c27091630f2a19e451c8403148d116e213886314ca0b644fc832d14ae254c0e882db137a18d4162866d2352116c8dd83c322c628e222dca6505b626f416c89f905a64494084907f0ba60cb452b895323921b5c73f852303820e4423a8a4716ce128451c442794ca0b644fc832d14ae19b416d89bd0bc6456a1a2c45b14710cb6532832d137a0b6c14683c914c90cb61a28273065a27e44a98a65081f0b641f0c28907910cb64a98289065a299433682c506220b4c1e4434592a60a2431a832d0bc60f8433682c5148210341a281cb081e23142c08f771c6e128449788631472293c6058ed8868b254c1a288d3065a0f84336840d039a3f9c6ab440f948229940e58ff70dae38747f54345865a0f8433682c514d20d12206c5ff11610d162c4832d1f760d1420685991fce367a206c58909d2147a1f0c95314ca17dc4fc82d921f23e4417981cb0b1a1bec74f8a5d0b1211dc7dd88c4879317dc15089790e690d162c6847711890cb6532895305120a9c4fc8e650d0e1e8c7ff42e99d620b0e75b808904de0d748274255a26e09d4363421b85b633120f1c275039a06ce4fb825514a5053647c8b1e827f0cf4205814d081e06cc5cb84570baa17342e385e703c6411c8f38675058603bc11091e720a212ac72582e9027e420468c8cad19fe46ac69b413f8b2608144d690290882342c09f8c7483c7102c0a684ab0366259c0ed82e50436078c2b485931ae5078e205896708ae05340d9821b03b612ac20681e30efa13c46c38c8b06e235f210dc2e504fe12ac4d783a51b49078e161896703b6115c13f840b029a12ac0d9821b0cb619744f581e309e20d1210dc0ef05ca076c13f8457031a17542e685c70bce275c8f38e4b0cea0dbc2938617084e1db410d88f68367053422b8f01081e102c2ea81b3058e007c0bb8131065a02248b2820b23bd0cb60d18f3b13f906ce0d9814d081617540b591e71c961a648b2865108a641441e441b383663c041964345868a0e964578a1e868b36c464b83771b690cb620785d10696167a0d9cf01029a115c20585d50b9a171c2f383450942477c0d9832d0ca2146c2124345881a102c2ea84530ca20d14708832d07c21d8433d86d514a246740b5432d8b2e0e920d9c32d07c22a2462683c102da06ca161c45702f3103c0bc41e395be321c1bb8369190905362058f0112ce078c72185c708ae19ac3109061034e068420780ef0a4e23340c685d50ba217342f3814d1d520f6c50683ef211a02bc7d68575058623de1228a13130223dc44b9043120523de4a488f70e921414481c8af135e240c55e48f78e021b8447b8ff709fa25fa4a4c949130a28824c0cf8f1301078e22b81a1199e477c0f182fe930b1afc4dc49819f12287a4bfcc7f1ab60dc46af497784ea23fa4b3cf0108ae171c29e840f0baa17342f3861d0c9a02bc7dd49438e021b8437a82a291870b1c10790da83af075c0ea8022912f225c4a181cd1185259629e908e92b3237c0e6895e929f00f404d45619792174c0e044c38072077a08dc2c9093218cc2c183a70ac23fe44d885bf0ba2130c08d494b8bc207347e54941858e11dc107834d1fbe29448ab8271150524fe17280729277)) (q (ReplayFast.packedGroup 6 0x3aca0e7c1cf11390bc617882d5061e24544c8832f839a3a5a187c2f105aa13c41878e9711490c3e16a82f1237a1de43a08f4485e30b540ed8fa518760aa4019827f074a488a16ac27f1b46076c23a82a91aad024627f8090853b38ac2fc422da27e2bca100cd0d1a2607bc63b41b780f62f0a0b4c1b702d1078e8ee84aa800b001486686aa811f28cc047878c83ab2ad417841558512204c78b414386f20022090c0c101cd040e2758e18803f007c0a1810303fa055413a86ea82070484081899a8243050c08181208287482400f8221020605ac8c241038a6e007c110920915a2042c08181d52309040e00f822124122b440858143230a14a408186cd0dde39cc85f853683ab13a40a1801f0c7e073452986dd02be2b440b881fb045a09d429441218242050c00f81e30a510556294814395a20554904801f0442042c0a186030402193414e83a7024a44f42f881d5067e47a451886050ef23a7c00f91370a6d0a760a180b7007a007c081833f053a266c51b8394853b4824568801f0442042c0a191851ea639f477e4201828600f49048ad10c660b3408181158bca04520aac15503ab050c08190930a6d05569048ad1003e088408591851ea6050c00f815515e214c477e87791d3e294c29b415595a23d4c41d8143091a45f475a8a70828714dc0a185a524122b4431985e5059a19b408a4143820648245688485059a18cc0a18c110b49050e00f8ad1044248240858583230a0484496801e82432a5c2468af2803f46542c59209003e0b34242812103aa0e9c2d580c915ae050c1eb81550b7e192c2de8bb712f642e44d48ae282ab0e9c06482cd0b562b5c0a183d7024a18cc2c58f8b053a05c452a820d040205541498c4e82ab162c1d390b9019201b48c58c5f061a0554259429d8ba617142798567189e45820a1c06d024a0e9c319858b099e3fcc2b885d10ba616f42e282091ec20a746278fbc8243007c904919502420b540a1803d1181075616a801f03aa00f42d2430187262d1c06441d5803e48248ca812105aa075405b82d5003e48248ca812103aa069430480cb231a260c246895e85ab465400f879515a1097e0b281fb2105087e093820f065d0756548848d15d9061e16a86ca803f007c8ca4125824a104c7b0410b8b5605aa00fcad12412121456b810b017e0b3c09391c3236e007c00a859122ad04ce0c38b328217482416784850a524614085848d15f61b1c4c3410b859e258c3638a9e82072a3c2468aea81c7072c8f140d38c7218fc43340c78bfe1872049d0211341000e0498339067e18cc2e585c30c620c3c4e5839119620ebc34780030aaa0f741b58525118a0c02049cf510c921624284824d04060ecc04940bf8bca0b3c03680bf0c12470c05c80c7198e38f442487971586021c54c40c7817e182416791c30172014c08180bf0c120b3c8e180b900a6034c05f8609059e470c05c80530242462c063834d0672008c10581d4818f462c12f82cf017e470c30480b90216190c06381210bca049c23d80e2821702fc30482cf238602e406380530242171c1a6810b0266462c5d9825f0c1a0ce4011820b043e0a746688b5f013626dc1548dbe853b1294064815508f9087e08582cf017e470c029860901720d3409983390046082c8c5812103ab2dec7554133817e182416791c30172014c069410b817e182416791c30172014c081d16101a70ce40eb40bf826602fc06980c786720d3487b81d707e6008a05fc339059e129409980c70bca1db409080bf0ce1031e09990f7094a1794167876d0c62048403685890996042c7b58209035502fe16784a500da059409990f70c6217943b684e9043e02fc06380c50bae18440814133824201b425282cf0b12066420c834d1e720a7419c847902ca46dc0ea81d702460494099908501122c6c1a344798b12106419c84a5053a034c10f44198242106419c81a70a0e276423c889a8a0f12948954479867211e40cc812100da129416785890bca034c0b280bf0246031c0629087116a0ebc0398507022a175c39381038c1e040a23cc33908f21c9e0d384a52256048403682cf0b1203d40b291b703ae1424091833f20a23f8c0448ba3068d11e619c8479034e1294895806d059e226c1a480d302ca02fc081833f08c111e609084198a1246da10fc12103ae46da099c13306721062090c1210a12087a183c63520be3ab2090c727060e12942f2806d059e16248b0918b0692069430491c3017211e419f8339155a008c73590891652082c0908eab15ee417c79c412182421184818421f843e1c9e02b807701063bfc064833f07f90c1e87b821f069a43dc16783070c12470c05c850922c208348c043078c6212942c485e5060e14248c5421f834a087a197d12d065d1b2e36580cb1e821b5c74f8f0b0df646d43c546cb894a01b4167860902ca063478346c785ae01b436386fb1d3e1bb47a0906f1d891b1e53e8b9b031a09cc8e1918b02121cf2360c5df17d50fc61f880c88cf71b848e446798e1a2a0233ac5e510f5167e3148e4088cb41242cf88fc88b311646c683f508c9196e2ee87268b3f0ddc1b88de08b27118c25545699ada367c1148cfc835306a4045451f83b611d45f940318062076223ac4751326074445344779f3240d223ac993122d116e0c48c58884f19ac7a641858bfe451a004c00914c6) (q (ReplayFast.packedGroup 6 0x41608280088e2f0e043c746618eaa0af232ec1eb01121dca2b4cfad1fce091a21bc07b1ebd0dbe0e681d112290c9678c90be85d707b47ed8ccd222102460e88090839f04dc0e7896c826f074444f41059d660dba070c43d00110286050866d19ba041c0f48fc303d63f9c16682c5003a021410090e901ce1cf40828d691b3607bc65140cd859a1b2205ac3711ac5028666e80a1132e02d40508cdd209a3374050877d152902863368cdd0c42171c06582eb026e04e4070866d0c42172466e8e51019a04d40f68ccd1f8607a47f3810720fe004c00e80e9064a0b2c7d780a115c2239c57e81fd15350336070866d0c4217247288cdd026e04e409a81ed199a3f0c0f48fe7020e41fc009801d01d20c9416580a115c203342c78dc30ad20b6c45640cd9336216406682db159d04de070866d0c42032c2e38cdd1ca210dc05a813503da33340f48fe7020e004c00e80e9064a04dc16580a115c210ac41c88690b1e2d3a21bc0b501c219b431080cb0b8e337443682eb88561974083cccd1fce0c42070ccdd01c20bac0678661086e06c408387588cc302d443b443785d6033c0708437087602d4441443799ba3f0c7f3921a85d7268c070c0e119ba33347f381b101d1041e66682ea81c303844b880cf01c202d443940e18c5219b4728840101c2033c0838543016a2cec443410780120384067866d1ca2149c31085c50b92171c66e85e3016a391c28881019c4a2232070c417003e261c21d84010cda188406585e90b8a3374330858d0b1e266c07084370e2e1ce425d818d020d03860708101031a308c16981ed1fce1fa2330cfeb0cc21e840708713185a04023bec66d0c42171c0658786816b0b3436481a501691a8e4ad8008872b14ac0044285850a0e5404d827d088a1a8c1a489068d470a141ca809b078a179c24d83b90cb109f64a78285072a026c13e82c5016e396c065834910c911e61e283af0ef909f61ca828501362d541e283d50cde126c2f3827d20ae197c4e88189153109f605b827d158a15dc48f43f98af22ae20d7c1af07f23f5a1cac479087e2a5c4588479087e1a8c13e8579072922c623c843f0d4622c413e8a8d116a0e5223cc8b108f2253c55b4479813622c423c8ac504fa095a23cc57908f122d62bc920491630cfc46d4285850a385a432c8651579227e0e688ec91370024226889e90cb273c832896c84fb219444d8a0304f921be2228ab890cb22c446d427d80de09f445a886510de0d24438486f90ca122c1a48aa490cb21bc43248b584fa10fc45a848b14f6122c1a48ad8916b21ac1a4888684fb026c21c889b1162236c2058bd90bce18cc242866f01aa26ec5aa83af0952120c13e8fd09163226c453d1910135227e88480089137007c142c89b129e0a1244ecf4113b9226e2268443067a2902142c349050921ee0f78d6290cf09d448544278d3a277214ccc330532109a431c3390029005e00e801723be00423afc2890ebe3c5a40ec5ff10390546227849d0bc619ac3b68c09081605444f6421d843a2f823bdc2cf012d038e2f88e730ef63fdc07186069093137c8e481d10a5a3c9241dc4910cf3033c264c1d10536132433c86de8e4f1c9c2ca48138e8207447d540958c9a227c04a47f786920bc23e9cef11e2d1e7e2528bf102c1141e08d8506811f009404743078c660c1a22cc8cd08b1040e09a81028f2f15f449d47939f862362223c2c9088d1e3691788ea8c93179c59b45ab89122cb22cac4e712c9145e31a90bc8237046c2d543d989962682014c59500510c9e19383d916ae145a11ccffb0c92191c321819f00622ec411c81de8efb30c491245ad8bbe16b23bac081147d1b0e31686c28ed3124490f47619d9a46b436b47598cd6117465e84d48e7b06c465e8b548d930a9c364432d8bb60cb2341c5f121f20b640e586828e4f0ce41614683a3c61a0a37cc28f23b504c63b781308dd7043c7418bd08d9b0b1c54146c98cda3b42355c2db16a11a3e647861b193105f61618fb6820b12ac879817d020919ce58c82d71455198e16580968c2313843b440c78a7a031a307c49d171505460a88f608c1b3eb475c82468bf3033c36045ef8b1e2b4c3cf9072847308e40018b788b9717cc7c845a5a08624640e689948577197c2e082ba8b23124477b4567858e093c863806b0416008a29bc4ed235d14a64d38f2089e7180c80f44cb8996258c339818f099617c45d7900c8967179431a82c50cde2342135c5e51e39063e265826b003e063c27984b3234a16344b189a3070e25c2135c26b0a52251a135c4b3031e0cfc4a98971234a13a40b8826b092e161c31985e50996258c32c8e6b196e38bc42191e31cc514a60c784f3096646942c68e1f134513ce37c84b2831f132c4b18673016e125c25985870bca132c4b187d30faa13cc283884f1086026c32c8987134625c47b687810e261ddc70e86651d6a12ec63182dd05be43ec25c818e85c30b1410382e1057d141e2c386330bca02fc0858e6b013513ce4cd84b30b0e18cc2f284cb12c624d404d84f3017e39ac45289a31cd2261a279c935051a02dc4cd84cb1086268c7b68aa705b61de43648662899f266c7c180bf14f1132e1a484b38066264223dc03d132111e650c91912175097e25282cf00da097c8b04419893a41ea1f9c10f0e75094e2f08252872b02dc2f7430f8702) (ReplayFast.packedGroup 6 0x12c0278049012a1b3c0858049009a054c53787ca82a720bc027804b1e8e2d9c000811f0e562052091cff70f65047e000810b05de026a085c0010fe6047c000810b0be2384c303853b00120d0c401843f1015042e3f9810b024505467fa87ca828f3fdc3e841458fa23fd43f341238002047e01e882482171de474f86b70faa042c89b87c08217012c02480bf06921ebc5cc8802817b1bb4025804d017a0ad43e240bd8dda3fd435b804b00921e9c5cc83490fbd02563d987b91fea2e645b387b50f4a141c3de40358bb61ac490585ac800300043f98095006a1f0204ac095039a1f5204ac09504ea0124026822b02be1bfc11a87d8812b0a24024804d04ea073412d4035817a00d4025804f0092042c40c87b1012a20145b387330d7a047a04ac82b02a6042c410866b006a1ec405e88190916012c0278049101a101423781450e66063435e814701960252085c153103e042c41581650246012c0278049009a0544245819903ae05ec5e886eb0de60ffc35d81470196206c401417b905619ac2f1817b012e126c3fc41d782a2012c027804916ce1ccc35e8b990fa90666025804f213a11c20bdc2c70fc10596415866b024602f4027804d02f61d743ad86f50e1e06640b281d70916405a0ebc0bd1056178c000804b009e01343f7880f17a240643f184851715059605e88150b1220ac335817b0eb61c3c3ae86f50bc60004025804f16ce200c24d8b9f02c90666025804f102211c4404417ba42e20a4415804f009a159441381778bfe14f488541538246012c027810b16fa1ad473f846d02a3205405ec0bd105d047e5cc87d8817b00043f9804b009a047c0918b7d0d6a3c2c5e880bd036a1faa091c0350f5d047e05e85851056178c01a80010096012408f87a90fe219ac2498b9f0fb61f1c7fa86f30d762e640a887ec823f02f40da87eb009601345e886f30d761f544158035009601243d7881f1732200c60480cb1d1502f641480bd0002047c091815282cb012c02687eb17a21fca0a9c04b009a1f145e887c68247047c05e8ff50fd5047e05e804f009a1bc43848bd50aca209c3ea87eb104a20ac025804d0b123eec0e5902a821700043f940bd80021fcc4158497006a0ed4163858b20f6042c20984110179042e085811f105600d41da8497058e162c83d8291025a2bd4521411f9056125c01a83b5058e162c83d811f003e0cdc05e411f809e013441480bd20320ce4412410b9056125c01a83b5058e162c83d90ad08fa0e8c05ec82b006a011c027804d0f5e207c41491f7091e1ae480c8709104a15940eb86a6812b126c7eb845119de0eec1d784d5167a339201ac82b000202f43f98035012a20843df898701b30b6408e4095806a1fcc04a810b0f7a1f3c06c811d851245fa085c82f05b2012c027846d1e961cd206cc2d91031025604a803502150256025804d02a500d6036803501b201240278d04806b00d4024806d009a03646794035806a17fc0f64035812a05ec2f18035023a31547ee82e70c6215aa08ec0d900da012c0248ce6806b036404a817b154201b4025804920be339c167884d1fe601b40238177023a3f4c011803500c103660bd84aa812b025408f81992389025603682cf094a02548e281650096012407a8ce0812b025415b8927068d025606c812300da05ec16785e319960c1c5558039006e0252183c3af02da011c0278049009a3ce46788ce5040e047c1f88e451a0905ee036804700960124026817b024e339466f820709320b3c0938163073e068a0bdc49900da0b3c0258049009a1fcc1838cdf02f6338c41782d70fd51a9e2ca8826860f012c026812702a71fcc41787eb17a20b5c40586f50d4d02f62f1866b017a393c0a98e3c85cf417c8428eaa82a7013c024804d0c6a18cc5d6806d16c60c1c5b640bd8cd6013c024804d017a2eb479a8b6318023cc41d890231ee102f600089010faa11740a98b8501790ace06383a482a719ac024804d05922e3c159871d0fbe1f743f0843d02a617fc063861d0fce149c66d42b3809601343db87bb0f6a17f415987c282a70b243ee87e10096012441382e706a634040a98d388e3b012c02681cd20550006000882b0ddf11740504307a10a0c1a1dacffb17590c4685b8585041e0ed2000c81f0dde20ac5c2871d0f9e028422b87fb08be1fd440382a70cda178c024804d103212ac63186f30f423fd433287e305a60b1471b831121fa1eb406780011a211c760508457170a117c33685e3009601243ca87330d7a1bd438e8ff510da1cbc3fc8b991c6e1eaa397c2a70cda028422f84570f2a1ccc37a8ff510da0b147a38737003e10e4025872f100a2dbc5a8472f814210e4025804f1d011c763ca872f0e3a1f343e487cb080a3a62436c7950e5e1c743ef87dd08063a623cac04b009e2d9c70487f88ddf20ac3778b85092e145a377c66d0bc61e543f587d51fea0a2c3778e7310da200c24a852322821f02436c04b00921f545c28ff5244e1bcc3d786bb17311e56436804b009a207c3d787eb1052123c3ea89f50af61e543e0486d8cda178c1668b851f1511561078585221e158422a857090d3180c1784865913a261a42cc05500ae02040418f0c907318d449f47e99eb6093a3c3c4f11229109e21389868efb03640b54773998602fc8a4473d8bee17f456540a1854e028239cc1b92169)))) (q (q (ReplayFast.packedGroup 6 0x43745c49040811f17942f3800100f601e403e80ab07f645dc1c7801f087217c40198e870ef21c6c6348063011e29b454991cd0a62163486e8a8a811f179414e842312da032c06781dd10e1018e2f3801f0bca2a147cd8aae800316f4329808f15aa00045bd83ef01160fec03185e70326385c61740638b7a194c0478ad500022dec1f7808b07f617940c481cb0ede08cc8bb8c690bc6179461d82d5014e2dec2de865315aa09cc32a86570b76192c2df8a2b04be27bc15d82d305e61bec13b8e9f1186018c14d425f8bc6473c58c4189a2e206245ef81f3167106262f182a880034644000404b8bca178c61d89ef055a3c5457240018002194c04785e50b72178c0c4905d1f0a097c0258f9903b611d42588bee8097178c2de865315aa170413d923313e627bc2f185e518761cf42f38a9d003e16f42ec85bf04ee29cc18484f72152012a184c28b1c61097e00085e30bca2c220c4c0010bca178c2f3825f20ee062212fc001011e16f43298ad50caa195c2f185e7158e0f648548a9d0eb630d4633828917e63b6418480f912664322000c0010bca00cc57540018bca0d9c2f38001006642ec0c440018bca48b42f385f10bca00cc85d8e870f021c4c00f8e670976133461e809d04ba05bc4118000811f023c14280b703130dfc633408f873a06248c8808e831317942f1835b0eb9023e1ce808f0bf209e412f8188855b178c448425f8bca178c2f38a9d187617e413c808b003e330c2e08657162e3adc7d6915f13de0a2c83390a5019622442ec85e3162e179c00f85e5198630ec32086f504bd062604582ad031231a2156c5e30b82195c6218fad22be301c4f78183855a2ef40c18c688d1b17942f1875c8bf33e645c081b70501023e1b385e50bc601e403e80a7014609ec3ca8475165e2f045ae8a330d1a3c0c2f3808f005604e409e8b7f175202e4874439d86ce17942f183ef0f4a028c1fd819305aa0e741108b4d0ab22dd21cec5e7003e178c2f282d5198630ec54e82210bf242a41ce47a587de2dec5e1475da0ba1d723d0c5bd0ca6439a3cac5e51dc633dc0ed476396f6178c15485e503b62f7c44b89270b4a0b64612451f8bca178c28f475d8bc616645988c6e84671794119475b8bc61d3e0e883d88e6f2c0c2c78b0a8e670b5c3b1472f8bba15f4764471d90b20c2a071c01f0be244542ed801f12aa038c35446c7859e1b1a387c27f1aad1c2666a80cf215e2ba2381d0bb0a511b3e00f806f21761b3a37fc05500ae2c9a379c28f22f50ed622583b48de3284c35846e991c623c45e288408d9f180c76346bd8b56381c53846b988022ae235bcb3b0c6e21220a2cafd028a33a467a422d845a11248b546b587b213fc0e6885a8d4f164462d887c8b5b238c2d688408d4318b47aa45ad889616422b5c33f1609159600f80b71426247a2abcee30b162812294c887099616445474507803e247a085c10b099513fe2bd921c8957180c84c83d8883f107c7cd4493a26e310461344718c2e1864660446f85922582114c1d30451110e1b88008887f22dc2bd89e884d71274001826a87e31a748f64031835a0b347358161033e00c2196c32d0b4616bc78240bb8bca02ea1dac44d150900060008b24875b0004838436980020eb2188c0010e050036000800c838b0f8c0e243078dd201ca173cfc30ad10ade0e68ac081d309b413080e8856b151c0a98548852b1bd4157425ba11a071211ac2db0cca10ec707422f88ae0282115c40d0c9a3eea114c57d09fd089e76680cf20a508964bb8a1483af033c7e4419980662b620bdc07b00fa25420b2c77d1725057e067875e82a7117c0504151844a08a46aa4147828e089c1148bf6828f2f5c1128bda828b2bf435082271aad04c61b4800882472354004411f9ec619b4165810682172bac55c8915088629ac84c40958bee404a027c06d17a5013610784ed0a520c443a7404b8c5e0a2c72640498196097a023c4ed02e1000641780010216011c3bc811f0bda209c27680490f361bec83982350b1a2e543e040498fd6042c00080470be21b947194047808e072c024804b023e042c17789288097011c0e5804f0dda00042f8860723c60512023c04d0096012474f811f02160bbc0008047128201bc0a3404d8096047c0248e9f0aae0252025c6ed1d3e042c0258f9d02610126027800100920134091815302be05948f1833f02a10136024804d0f7207343e5404d8002072c026833f23c6013c0a8d005001101360a98049869201243e087d503a62092024c3490d9e01240268123045e15f441241239d3e048a098cff70f8902560008033028d013e3ea86ed1fea1fac04a810b0002013c17786030fed02f61a59156812b042c02787830e023a7c08f8047041e3f7c72e811f058e06d40858349041e072c14d829501960a1c5e48b8922be0b4c17a818d0c1204c2027c7771c3a1bb408f8047012a013c0a887df017a0c2c3fe40bd80660002027c7771c3a02547a380010096013c5b380bd02f600cc407417b823e06d43768001028b00cc0a240bd812a02fc08f8047061602f204ac09502a505960e586cf021601240268a6682bf1b3c0858049009a299c3dc41538d9e042c024882502a63da43dc4153904a1b3c08580491ed21ecc027804b1e8e2d9c3de86ed0d6e047c0248ff517321ed408d87a4812b3d1c37686b70002) (ReplayFast.packedGroup 6 0x17ac3148221007a176c5f091d71f663a3c04e83e704ba05bc443882321ea3c5c188821d07f215fa04bc06f007a2baa02dc03d0a761c0a012c06f08f600f4004802515de113470a87791d3e01b425181a5152618248e2867d0196018c7a0812713c90096000800900de04e411082ef0c06162c252806d034a444c1da905b0a9a3cfc0128b291f5a0d1a012cca519f635240128a8700b501be037804f800206b4371866f0596162c051804f1c7a01b48e28037033e077c843406f8cde0b2c23d803d012e02dc0b482890be23f1c065806f0e8505a60008097016e19bc165847b007a05a42c580a31c52415c0318efd231a1de474f86ed07e6032c6778f1282d302dc01e8efd0eee387433780a31d76215a04bc0010cde0b2c24e8096829f1fa4011404b8b02040c0254063830605a4031829f031205a4031866d059a069415386c90f3e0c4c038814f23890626000806302d219b46654183942a25f42078ae682e718a42f0878882d3060c0b98ae5142a05a41128ae70d0625f20c1c19915c905ce572803d15b20cfc56c816911fe2b944be8009039a14ec74b4169817e018a03ecefd0ef21bb43a5807d055d051e21d8d4681570b240cd906c814f15f4851406395ce018c50a840f12f9028e000860e80fb163429b406f9c5233ba031c06300fa2b940378ad880fb018c572897d10fa01f48f18349067e072c8fc8a7a80fb0a241a481d714f5018e050845d12fa018c03e8aa9233221f203ec22f14f5018e117801f02a600244c38879150a089c551405d80ba01bc50f405d80de2c2c16c809b00de180c031807d1f263ffc7c78c5d187a1e6c3ce818d0dda1b9c82e83a515d6161405390c101463ff402e85f11c662e82053c1fb041e382c4f040a38c06416c21c83f509a501f6037888680c70b647df404b9f5a430201cca8f001f033c4434001800217942f1800f0a8e41740f68b4d183e028c00085e50cae194c0dc8062801f17942f1807d03b6003c597836f07b1003e01c80a7028e01f4025800f0155051e00785e50bc60d9c2a690ea815717940ed80ab0a36028a055c0090bc6179417881db0b7a16e4292838b03de2fb432a85e30bce484485440a7809600e42908b4d0312028a03ec0010cae194c0c480aa8097000432b8653031202ac000800f0a1a00e459a8c1f0a42303c28d8c21182e012c5b2818917b616f4329807d0766304c2b6831b0d321c1c5fb8efb02d101f62f28a6a8097000460b818906da15647d68146807300042f286570ca601f4000804b00722cd2025c1f50002179432b865303e201f4597403983e62f6a007c039001e2d140008c1b03ea012a007c00f0bc6179c1fa90a8801f003c0254039809617942f1905b0072000432b8653014e02ae7d68246814f3eb4053826f07ae163421c80390ca626ac0b983b1015505ce02586550bca195c2dd864b0ca605cc8f08a4903060b4c15d41838bca2924455803d05b622ca0b9c5e3124502ae000814716ca2d741118b60814f0e0c02585270bca16f42dc85e30a4a4172025c17300960e34055404b807205cc02583890002029a025c17307ea00e4597804b168905ce01c80010bca178c0b9854d014d05ce2f285e30a9a2d32055c03900022d34053cc1f014707bc5f9407d83723eb4031d1db03b500e601c80010bca195c32981db168601561dd87e88003018c02a80010bca178c82d8b4c80ab000402a86550ca6432c4f54055800200242f285e300aa01f462583790a9a314203ec055000200242f285e306da0dcc2a68c6080ab000400485e30bce434c02a8c5106e2319c23084c118d1018e00090d280ab0004007c5e50bc6416a000c001001e015400c80510d223af2000c0010a4e16f43298fad1fb215bc031807d04e6178c2f385d9158e0f6454e8b1303a217f414484010c5613840fb86850d3d01f62f185e51612018e32985bd00023f647d6856f05fa01f429385e5007a46440518a1322c2018a051c0010bce17c432985bd1fb23eb42b7828500fa464400f85e5007a2c1c88a408fa17641da03ec2610bc6179432b865305e205cc04f40638bca179c381404b8bca178c2f381d512ba074485d8aba80030d9c0008063009602ac05183fb071e10e403e86570ca6027c3b1407d8bce007c05180ab00fa01e42f285e304f61e547e784750a3e2cbc5ae8b1d17c62fa454e905d14660f1c286868b0e0a0d5c1ac84071d5d012e2de8653011e2b5414080a70b7a194c0478ad500c617942e085e320ba48cc17e8fad008e178c2f28c3b0bce2a745399161055a033c02540a7811e1e9403180a70f4231a2053c51f0b7a194c56a85c119ee48cc17e8fad17e6301c05381dd0306310a0eec2fb1869029e2f285e313c6074449b408f8f4a018c000808f0a3e09e4053868d0b3a4372053c0630a3e09e400081eb21ba0f8c634408f800217942f1905d21ba023c1f180a717de062601c9172814f07cc5a4408f8002178c2f2905d21ba1e942fc82790b39018e04780010b7a194c031919101362b5414140638bce17c42f2803321763a1c3bc871b00c6029c2f385e5006642ec2f88e870ef21c6c03186ed003e170432b85bf053a316c211896d157a2a9406580cf10e2079c52288bf1d26273a053c5e70be2179401990bb1d0e1ddc70e87791d3e17045368a9312be47345b58ec1226e163416989c511be)) (q (ReplayFast.packedGroup 6 0x7920bac03315d600cc01280b704663bf43bc803302ea0cf4547423380662c2a01ac33d0069089611684aa82f7032c119407980f205ea106c58b1aa60f02092c331041a049401141f79dc644820d3c2730fd105d6224867c82a30b342528224826b11f403140f99e46018a079c90f05e6281a069cecd110102d605a82cd034a01b432386450c6218d4843819f02c502d632382cd034a02d432181a50c8e18cc31a82cd062a01b417640b5847608e40b14071817e013a02fc1a70cde01c2021c6291c6a26cc84d40419c1a083c2c2857118920e8201dc4051fd616a43cd81091e8e11a42b0402b8b1612740b4400d885229da002c37d001200140e8802b001a00ec30d86931ad100ee0e88009000a0df4015800d09ea00ec05a84f503a20024002802b06fa003407a86130082028418b80d28083001401581d100120df400680ef09ea14e4409803b0d8a09441be8c7b001204d47d6826d03f207dc020804306e236046908d6f02ea0ebc1dd8d7719d60f340a8805e807702a418b8d6701ea184c01d8f5f0142034e0f5811b03ca0c8c009834f077604fa01dc4c51b0d00ae14f8004801b31f469f8d410c360dc46a1400583a2002429c8d6b054a362400280fb1a8900160e880090a720a946c48c8d008200ec6b5837d1afe00241d783bb1b0633b418e8bf501f203cc6878d23005602c400286971f460034219828909c6034a152c0090a7207441be903a853f13d42a640b5816a320214ec8a5019e238a069c43d0802034c726404980c618cc0d740318d3a3d040e5804880030004018429780020caa13ec0010cc509ee000832684ef00043bd425f800224e2120c00120ad08ce00091f4844f00048d1422580021db2111c0011e35087e0008e6a843b00048ad41e78002334a0f0c00112d1077e0008cca83bb00045c541d78002331a0eac0010605071e0008658815f000405741bf800240e20d8c001131d06be0008e3c82af00040ab419980023ca20c4c0012261060e0008e3682df00047f04169800232da0b3c0011d49046e000871081c700040e340dd80020902052c001037d01d6000865e807f00042eb403d93d60f4c0524035869201d2001c075069200d403a8003094a02fc8f18009007a007c0b583b50c161de428e809b059a180c80483d9229a10fc0d282db007d01f68b586b0807b000404d84a50b0e196473581ad155a03741d98bb900e628d490c81e0806b059c03a91e30692002403e8063023646f43c087130eee38743bc8f47000600d43018169076a2a1407183d9100200f48c64169869219d47ff8a0682cf01d48f18349001201f40318a9f0237112c34091e480fb01d42748171000602fc08d867e806b18b431b85a30c72018c303811b0ef200d41ef400380ea478c00183490c060f642f886070eee38743bc88db0e360d248f1807d10d6224c39586a680fb478c1448e9f069243dc2c38591153e13cc03e89c922820c2c471400380ea0d240014097a2d218143bf86f70c060f642c8888d11162b4c449400380ea0024001844b23c6182c3bc871b012e007c7cd80090896180c1ec859110e5025e8f1844b0c161de474f809b0c0609ac1ec91370b59000e0048097000201d48f180090672180c2c3834d02ce18ac2f886070f021c4c3bb8e1d0ef23d1c3768e9f01360f6454f8801051244dc14b88e304d60b2c0018a8501c600f4031849713a6272475083030c19059e4cd8a9723c6112c2c8888c816713fc53c409d892e018a04bc44504f901d60198025804a287c0128869004a017403a809d012e2c2a04ec8dd1135025e70991ad0eed01d6012800900ba025c5038a21089601d44d78c3c80eb112c7098779144218a404d85db00ea046c031848913be1ac204bc097132a257c16c844b1879025e434809b0b0a0b3c04b89af23e6384c3bc87770f063a7c3768e1d0e023fdc17981cb04e6091c0fd878b1ffe279204bd1f31c261de43bb8e1d00ea3ffc54940758136087c33e8062807b2f3c24387351f66475c5f082df05ba12e41f483ad06d201d435980b308da11ac2a78409072d00960128497007a3bbc205809d0cde06c47eb845116aa129c25481af066e477c8ec82ff0eea11e201ec03d143211ec2f8803d012e3a1c3bc8e9f00b72a3c7668886804b002401e847b004a025c0b38a7f0bd60ed402d80630512475c7438bcf187a0f9c1f487790eee1e0416e82df0e363d1c74a8713054a0da435984f9151d059e000849d012e00f40128689106611ec2f88a191bf21d0c89a8e870aee1de43bb86591d3e387475d8f12804b11ec00484a1004a19bc0d88fd716aa27440b480cb02cd05a6228866f1dad059e01e886f1bf1009601e8097004a11ec44d803d0be2154c41980631bf244d474391890ef21e047a38713110e087455c4097812e30c404ec03d004a042a04bc02508f6180c004905b1e7e000401e806f1dfa1de437684a5034a0b3474b918d12b2032c225816102ce042439d8097077e39aa04bc9591dfa1de47a3871b0c5212942838565120a2734281811b00c501be2d28e9680b700f443f8fc51509009601e8b0b0012025c23d806f004a016c1658557007a02740318887001211345d387771c3a1de431485db21ea441419b834b02de05a44e78231156d05be1fc816993c222f4332409d889a2e9c3c087130eee38743bc8f471d3e) (q (ReplayFast.packedGroup 6 0x6de04281b6857717ec742421588760852079c41701e50036191800c855b0c7c38b417d8a7a05f20dbc081036d06060c0847684830b1c91c4215891a0e1a0e4d12907ed05068998140836b43dc18540f3808e007c24482cd0482018a023c04705760cf400482ad08a20cdc16e80630816395c8fd835d075e0f1416a4047855a07242c180f310a60aec0da8215008e0b7a0e4c2bb039208c61a4800083930aec0bd848b00c6102c1ec81c90e921b8478b82bb23fa0ab20e4c4f5057605d419e905b200106d622891de81e708c407982bb067a00240da823d055a121431f863d021605ec0ce86c306a6018c205832905b6160c4f68bb7074e13040e442db84361664176423186920aea079c2bb06920aec19e8009047a00042958485046205d40798329043616641768353033903ce031848b01e61444069423185be0aec7778230836b0aec19e82db1d66002411e817b033a122c1a98063036a086c2cc834905db15140468e0085b70b6c16fc06305bb122c0bd42db8216049416d817505760ab42c586330c9208f431f82dd072209442af42dd85760ab4205909719dd0b6e15d82ad08a227b216ac2e50426119215dc0b9092205ea156c17b091e053a152cdef085e34d214fc98713ba24144724285930e2f2c4ee426b858e1be2000c0011611095e000873c84a3000433940938002024a11ec001161d08ee000872884670004810422d80023f3a112c00113e5086e0008b30842700044db420980020d520ecc001162d06f60008cc2833f0004416419d80022b1a0c7c001145505ee000889082eb00045894171800224320a7c00115f104a60008a2e824b000458c410b800227ba079c0011129034e00088748173000454e40b7800209ac66140b3800206742d38b08811f00043b9406f8002248a026c8f500c500ce39b8afe804b102c031400382f60a6a000c025000602fc00040258002013400180250066180c82e8b0b13c208ec1ec400180020094019808f132a2c04037408f800200940198aff011e000402680330bda3b6c3bc91ef1261023e000804d004a00cc48c9229122100063018001004a15ac46b87791d3e13cc0e5804d07b21a741449141116d017650580f2809b009400180359f5a07a46669078800700d419f80250c06152c0008035069237d40e580090a76132c0018585004a235c3bc8e9f0e3a0fc201ac00300ba0004318802b006a1b3a001c4cb004a00cc301804d011e000c298808d110a2a2c02e91910e11000e05981cd011e01340ed80250066180c2a382f1110e000c547852917ea46448e883c281671ba4047c04d067a000e0ed8002809b48341978001004a13cc48d88410692072c2f6829d2079012e48d8275144500960258033011e012c0198025009a180c8c882f0813713b437f807b010a084c0de408f809a042a03cc49d038d01360258033004a0004301912f00f20b1c790820f0b1a0cf404d878d1892023c02684cd1e79026e00084ed00f20704163804b125248e43b7828f1e9101e603c80010c6200ac0258033004a0cf4301808f1c261ddc70e8b0b1d46025e16d89e080f3025c025803300020094318860300ba06bc33882cf00da017c014912f0b0a0d040d5833100f218248e282830172053a04bc001225e012c019802509da05c41a08125025101f64ac80cf1079017e27686ff00f6021410481bc8097012c000c0350001016e907886a8003180c1ec805b00be00042c4807d039602dc74b407d8a7e000a000c05b000201f419f80031336072c00f80b7044a0cb203ec001003e02dc315809702d601f477e87791d3e026c00483b50166402204dc33f00b501f68a680010c5601f204bc62b0002007c05b809717763bf43bc86ed0af6274c45b40978002007c05b85f1229a1cb203ec01f04ad017e000801f016e01f428e809700be2c3448f405f8002016c05b805e812f01f4000805b016e025c02fc0bf00bd025e05b88d70efe1ddc37b8e950136247404b821b1249026e28e9169003e02dc04d89e90e5a3b6c8a6409b803e15ec48f409795a622e203ec05b00fa02fc05b800100bf235c3bc8e9f00be02dc26580970892034a03ec001016e235c3bc8e9f0c0605ac00f80b70bb601f4358822d0d6a089203ece9f0c52063a02fc0b711ae1dfc37b9041152e3fb454a4001914e016c1a680010466127402d8587050a026c001821f038e0b340ec805f0b42067c5c84001806a0004119914d0bb601f40ba87791d3e1ac40c7c5af0c5624848a0900282eb02dc8de407d816e01f43bc91bc80fb18e48a6889320c62a7a000c09b0466000405b8efd0ef23a7c314805b0c06176c11e8175177610fc1ec8a530692419403e80cf108105d60008233016e3bf43bc8e9f00b6063c03181750922132c128834911c5094652983491391063e31f80b71dfa1de42ed84890d42063a11ec4b300b508ce02d826b0135063e1a4886a8003016c19f805b017e161c05b8efd0ef23a7c265849f0136000c00081cb05123d720bac05b0c6602dc77e87791d3e161c04d821f141e063a02dc23302ea00cc01280b71dfa1de430183d900663a7c19e805a84773bf43bc82398dda3a7c0184175813600cc0128175035a19bc1cc4175806600945838175067a15920bac033016e08cc77e87771c3a026c0ba8063047a278411c82d31d4508e609382e10efa) (ReplayFast.packedGroup 6 0x4c42aa83af1071003625090890b1617fc03a84191dca185c30a800d23be038c05290c722c22dec3a29030801b162c25080750c2a185c2a0853d001a05e2095d1db0372431a093c74501f9002609383590012327a093c367194901ae055806b05c60b1c0958fad057d01ae05582c700d609e4103820280d701ac055808b8c6a00aa035c08b0b92175405582c70c6a162c04e806b06220c9c15c8223048d01ae04e81dd0b160a442ea82c722ae159c0358cf7049a0c7415c8326811702ac0928127029e058c0008589058e18d404e833916f2022c0ea907f1f0e082c096894c81170274163824f0ace019c09682f301160c741934163833a000c023862907b202ac0bd81750af20b6c3cd85e10c821b8433282d320fe082c0e8879905360d4c049802505da0cca093c2c70c6a16141078b89049202740ea40ab824e02ac107858502c6174c2b983b3051e130c1e74163841e16143668b890582249c1388765076615c2055c127037a000c023818f01560492093c3490172049420b83d9000608cc0aa818e80c7049c03140438af6010a086c17503b2184206ccd5d011b0d3c63f4083869e3272040c07f0b02006a017c0930689006e1ec86350106087c252801b0212020405c802f039244dc81b8cd68107063c1ec81c901b20492040c34900ff09f4001807f07b200040e481d302da00bc2c9857d094a006c084810d01720cf40ed905b0a9a362a02bc057064d01fe026807e80ef01dc26a407f8c6a087c13e407791e6065a026c64d0006160c059402f824e013200dc00302d60b24379804d00ee06940178029047a17ec03f800302d600a400d8601088e008c191822680ff00a411e862d0006006c143915706620ce419b808d000208b426f82091d9501de02685930592000c00d816b0352066c0b0802f00ee0b2473640778006006c0b581a90336022c16a875522ae062c198833707fa03b419c8767146237ec7018369197d006e31a801b043e21640b5404d8c6a0bbc026805700ee01fc04080830036098c10f84ae809b18d416482ef00ea013417081630de60adc0d585d505e60af4730802304d221120d5c2c905de0adc3798063098e00bc223802282c70b241778163064e175473080030d31058e02682e10c6a0b2417780750006058c031870b098e00bc0d58e610622455a0d5c2c91ce20c4462c915c82c7013417082ef00060b242ea8e61043208440d583b302c50b8631a821f05920bbc043830900c6175436a404d8c6a0b241778075000605ac0d4804d062e098c19383e3233506a61648f3b1cc20afc2e990ee809b0bbc001816b056e0b2437981a9005e2e4c8ab80231cc201348bb845a835319c40cdc19b03510ade17d8313064d0a0619c834d172509f600182f08393000c03740ab82e60f62001c0ab00e2000a0bfc06d079d02ae16481c9024e162c03681df0ce20c340bf80aa839307240ef827d0ce107260a781df0ce202fc00085dd024a04241ec81c902ea13848898629017217dc14484031cf245ba13ec1a5238902ae252806d0156049c8e282e112ae0c04045831d04c5072610785850c6a01b425281df068e19c40ea81c884c7049c17783288007000c09241a7821609440c786cb07b1000e05f806d059e12942c5863507b20dbc0d386fb1d3e000a0d3c0bf06de0f64036858b031e069c13190f904e62d2c8c54263859e082c3f48e9d20f1069e03682cf017e162c8e08609031a0bdc0d384c2846f39fc70e84ed033a0de41c8856d0b1a3fac092421b8802108206fc013003a037a0c0c66f093a151c82e8181005609f410d859918e1060682e823d0002019411684df00de13641ec411980ca15dc03c811782f6042c8e9819c80e7424411b406586960194377809280cb032c337849f17a606b41668eff00e2058403284d70302045c1d8807305fe098c1e841178196019433781ad093e2f4c26b83bd043d01960658bd300ca032c0d6849f059a05841a58281062a04240388117043e01c42bb8eff023219bc0a8411982320c2408680b8823305d43aa83d900de0adc08541178c623cd4811811702320fac2ad8174862b0ddc2609116850301c40d6866f059a0c54130828086ef2f4c60a849f035a0b340b08f7b077a3b0c10f434b8196396a062c371064e03147f2416f86920ddc0b7834b145105761dd815c8697048c1bb85ff0a4e1744212864d06fa0ebc2928fad07ae09bc4d5416f867a05bc1ea852706ee048c2ff906110ba12c20b7c37d0a4e0ddc09185ff20c2001c0b7822f215505be1a5852706ee048c2ff90611e02115c00b8cb310ba039c0b7842901fd0de60a78e0903390dde1a48375867a416a1b9cfef01fd0dc6176813486df1d3c000412386920cf4091436d91f242341fe436b804a0bb4215436786d2375210bc31b013a085c1938135003a3f92022c367008900261b5800886d30db4004435986e600221abc37500110d56299800886a714e4004434f86ee00221a0c37b00110cbe1a98008865b1104004432b88c61052031c47f00c50ca62408062864f120c031431d873e018a18dc3a700c50c5e1d48062825704ac03143138756018a188c3a300c50c262538062860712a4031412d825a018a093c12700c50bee208806285e7104c03142ef8932018a176c49500c50b7e319806285bb129436342db8bc243d216ac2c50cc1))))) (q (q (q (ReplayFast.packedGroup 6 0x1c04984c91571024e8128006811f000402b84b5003e01947b1852711c2143400380a1087229c454f8a8f03fe07442b188e305363ed454b85230dae1c943cd809d1cfe19947f586bd224e097412c406580023d8c29388e118e6015c032801f0056001c0458629011e2a3c0e882290ac6238c54b8523013a164c3c28d68811f0004314808100ae019400f8007014210e40678401110e07441148841042a016c3a3858d0e4222343708f2107e1022e015800700ae2a7c06788928103015c0038873019e29c203fc0e903d5018e177806280e317cc2fa8abe80570694000866d059a020418c8f990dde077c0564007800200ac16681a50cda0a9c18c82730dde077c066807f010246c44cd84a5000e04544c888a5126a01c436940078c8a001a040c0010cda02d40d7402b805601fe0a98000805701fc0158991010200042c382e91f75020639380008057015c4b1800100561bbc4c3402b80fe268c4b88001091a028421c85f5042a2894015832f131900ae00080a1087216340dd802b177d01fe000815300020a9c03886ef130e015c00f80a1087225c44b1884f0802106c3a387191336387403f89a31fd600ac27d407f80020a9c03f84f5056901fe000805712c625c405084390cda3d8c30f89970bd20cbc45040718002149c1ca8f63132d01be1aa899680d7076c55981b90669015e1178000800f000417c8517182248640034053800207ac08d85d12095013e0f581e9010a2f9a026c0011d6e07941159150808f326c6b081ef1b25010e42e90ab214d00260048dca808314b44d7403b9bee380c2218cba806300941d783268017014c02b4001809e0002001c67700cd0006000807f07b200ec00182390f3600c409c821300821b2c33281288007000403f810a800300ec000837500050006026806b008600c40558003067a011c000812507b20a2c2a2817b00de002c398817480170094250863109da002c18d85e9018a00fa037d123033901ae026803104a1010e01880ab0086042a026c0310099010e021806b05ae0492035c031015600c417282a91b81010e018818e80770bc4018c0310006126c01d81c707720f1201dc003007600c45aa830308f100ee018806500760f6403881170062022c01dc06f00760f6402181190061010e023862d006201944a5403b800630c4018c19d024a01ac040803107b200ec0a78487065a0ac48cb86ab031a04248e2817a807701ac018803b008605c475d91ef0f35010e14485e1080a095c243806f008605d42c182370dae44da035c06b0215020619e800280e7006c1c94031800601ac018803b069200040478175024a042c037823b00e500c60408031008d020601d80030102013c04781bc8103000c118803b00060204047c029011d02061ec85e100d60894354817509c2074438a406b8076000c040804701260f64250833d0b1628ec04a80b700d6072c1a480b2816f07640ba80030bc202040238349000206f427086a9024a067420289a4816700040de810c812b13b410781411fbe02f2049c081008e000c09283d900de18a412983490459023e25080250636078c18d806680f30bb40974067804a0dc201dc03b009f0d24001403b830208f482e8547000606741b7833d1d660cbc6bf8dff00363962018d1130005006e0428e9a800702e401d814f0006006c1ec8093204a0672001c3d9021602e4018817b0c5e000c7694031821618bc01d801f0172177c00186410dc21bd4027803107b1013e01d804f0002042c00f800307b208ec472404f800602e42ef810b0076007c05f862f07b2190437081628077013c01d83d90172161c03c810b01e6019c0ce404f87b2127401d866f01720004027817b011e042c03c81dd0b0608ec8588174811f013c023819d07b2019e20080651e863d02027c00107b219bc032804f059a02cc0d6815100de08ec085817503fa06cc3ab8344809b02ac085403b87b200ec11980b9008e000c360403b8076006e026801a8077084c1ec8289034e063c8bf806e8017160c18d84ed001615cc2c681fb113100be067821a80570e445c1831a800700ec01780010af205d431880b9045a019c01583d91462023c085800321ae05ea047c03b005e00042bc81750c6208b4033802b14620f6405c863f0516099c0bd8ef3034a41d2033c02f045a02ac0d3817b021600ec05c83d904ce03840ce40419422061c069403b805e000405c822d033a04942fa8401033e15e40ba86310c7e18dc2bb803b013a0c6c020816907ea02ac68d818f0216019c146808f168215c411e81fb052a16da047c28d0c6e18ec2bb858d20e602543cd81090ed60ca426e830310c215ca020c31b013a04940ce814f046a042c05580410382443c2e881c5026900ee0928631011e053c11a810b015600ec2c68040811f049424e81690156084c0d3810b224605ea017c02f02da067404780b9029e0f640499024805f05b40ba857b033a01bc04780b702f602ac085812504a217d40bc86690aa200bc1ec4179831e1e6c3d18e9f0dda1c0415183d882db02e40ce81790c7e0cfc0708f9b0e3239fc41f863f033a05b405c41798c7e0c6c0b6c33f024a2efc07085f50b1a3e6c61c871881670784059416394a601ba097c12f064d0206040800302d504b611786430bfe3d3c31a8541014a19dc18389da814b186c2d085410736) (ReplayFast.packedGroup 6 0x24f2159c5710aea19342e28146856337641518ddd0b2605a42c7816d06360ab62c181ed0ae1022e0a9808a8553066c26a42a785b204e2151c01b1809020e098830f0106371a098c13106d2328214fc4a122950a661a7813106c6327208bc299022e0d3c0988ca685370da46d481ef1af50a666548de1088637a208bccab06d2378a00cc0210032004c08b429581c20cb45424291869e04c464e428fa46a268a145d189053d007600e884e807700ec1458cb5026232fa145c34f06d237ea141cd85088635e20dfc509037d010e6058ab08083103c0bc4007800e010a006c00700810006006800084ff001c1f64127800e049a096c12d0001029600380a5000107de00381f68097001c025405d800e017213ec00712d509e6238800082ef05dc000422b84560002138c00708cd031e063800084d3001c22a4267903a00020bec17d0001098e00390aa84bb001c88c425ba216000212cc7590001095e347800084a31654000413f8002001c09f424f88b20002126c007074909261618000848f001c1f74241800e23ea11ec00716f506160c280008477001c8e04239800e3f8a11bc40d000108ce00387fe8463001c494422f800e0902116c0071dd101860038060844f001c7724225800e277a10fc0071359086e00391e68433001c7254217a31e0002109cd91000108468c380008417001c77a4205800e0812104c0070a69081e00389ae8407001c4644201800e22aa0ffc007112d07f60038a0a83e73eec00041e79c9e00020f0c0072051076640b800083ab233400041d3945200020e4c4250001071e8278000838b001c58d41c197f600020dec453000106e6312800083671a5400041ad800e1d120d5c00705a106a622f8000834f117400041a59ca200020cfc61d0001067630b8000833719ac00041978c2600020c7c5ff0001062e0038a068313001c41b4181800e217a0bdc00705c905e60038a1e82eb001c1414171800e25120b6c007144d05a60038a2282cb14f400041638a8200020abc00704fd054e2a1800082a3186c000414f8c3e00020a6c6230001051e31080008283001c4634139800e286a09bc007145904d630a8000825f18640004129889e0002092c0071369047e003814c8233001c13f81db1ab9045628487848203000400382b281ef445c00040e9800e03dc08a80e9020212d400f81191dce284208cc2d90229045e237877c822b03dc25a801f12c6051c4b8410d800e096a085c0071421041e2378164820310ec00388a281ef261c003894700021174079c0010cd63f548e340e9800e0b6450340e5800203945a98fc3000203940748dd516a635940f880f681d3000400380e50a8603a46b280f304fe225c6cb84f1115d03ce000800701d2039422f8dd116a603cc2b482c7199a07a402781eb1b760084695808920520d9486a40f3800203a46b280e50a862d4c2c285991bae00cc0e8900e81d3000407285430c4d039600080e901ca06e422e81e5010a02242588dd281d30004074822b01e603de7f38d9681e703cc6b240e99aca03a46cb80f383de327a074c0011aca039422b8c9f03e637542a482610099039600080e50d2a374464f84431b8a0ab46e940e59d6637446e28443193d03661df81568143164c05040d395f60cb456440cd86921522059c3551621028600082ed004a002c055836b23b2035405080b30bfe0cdc0c440b38166028416382df22c60004059834905da028419e8549004a02ac8ec800b0cd603348ef80b9804202e2066c00706da0412050c349067a0284062c35316150286176802501420d24055836b067a035403c83af0636034c06280cd1112446c44740d380023f0407a8298819b0284062834901560dac0658289004a035403c831b15f6123c7888e88818b007442840bd81c6079c12240b9a2ae082c88840b3869202ca001c791000502ce19e80b2816f001c88c870e816b362464684431afd02ce059800703b6169405580670f22446413f809318fe110c6ad40b381560ebc056c00703b6169488c827f01b2024a055c4570001028600080251451025600381db0b4a446413f8bdc8127001c0ed85a5223209fc6af408f81c23e6a045c32f159100764d18007128e00040458971089e19ac25087d723be007416c8f931f1e13f40c681dd1f82135449a8fe5224600c2045c971130e0cf41968c1d0103001c4a3407f800e440c508407d953e258c032c007081e281a02bc90f000f0004153800680570cbc75340078002001c03280a11f863f9c03f80f70401001e0008007059601943368106800f000403e8065000e19b4049802b019e022c16281068057000403e86ef011e015c00f80650056001c2f08081108221ac200828901ca0402045c057005621ac00080570dde2a140a9801f00ca00ac0038081138e0fc490088e50dae15dc8b5872309d2022c00080650056001c2f080a1087201c434d843507fe085a049c00700ae073414e802b1081023e032802b111501f600086ef02a60194015800700ae024c04a811f00fa023c1aa8abf110a2a2c8cc8ae8812b019415a407d8002001c3778057120a04dc4ac9025000e015c03e40938002054c032800706a6074415a808f8002047c0ed8d6a80cb0004015800700ae23847b1852700ca1bbc00f8a85110219e45754065800201947b1852711c2023c02b84b5003e)) (q (ReplayFast.packedGroup 6 0x4fc677401d8916066c316801d0042268c16c872f114a12740ee8935224625c2010c991003b100c3b440199f1e07fa008c0ab00222e74012862d140600640a081390102121c01a82528033004450180210032242c4c381cd21f22bea00cc02100323e4c4924019804200647c989a28033004401080ab173a009424384b50c5a073414488a921f2090c05382d313e220c4585801905010046008801d005600e413a81cd092643e40c88892807300742f08181026e44dc24786291ce61aa401ac349044900ae00e8011005604e489b819b0dba1b6401a81bd068605a47f48178806b00ac01a8353069205e201ac01d002200ac09b8349064a025a015c01104ea00740e690f9067a09541a480c4802322940088140804309d427e8011881e2492004c1db049a006c1a98c8c800f194432690c1025605aa000c001015606a40048021031e001c28c843100223dfc042804c8023046c01f80850241001e010818f0002002407880ed034e06a4623814f0c9e19440b0801101ce001c04381930d45004600480010042063c0a78643015606a406080c3007e139c0084021809e0022009c6291572042c478857d0f11003e0d8820c801b19443268fad0256098417e827e8013003c004800d0002004c015808904de064c0e34013800202ac542801f130e10e4575803d1561003e00980210012003c0068001015600d421b804c806b0004055801f0872010c01a803902ae006c6ab8275115e238c120803d09f9010e11580bf069a3c7a01ec55d239100e611d80c9064229da01ad16d03b500ae75b822a8043000401080ab03150086004808100260a2408585fd0042063c0a7864d0216123400084390056040c84a81c68057105c01c817880430004085848d087205940bc81d1083d002600081a9001e00d400784a5001a10c4000817b03da3f9c0f58fc303d20d1c03d8089008e00841fe835f040608041aa8145077e002409a80d900ea056c07e400f800202ac006800f002600ac0c7823709ce190c02680bb007900ae0f480df0085003e006801f001e004c025807d000210e401582891de500ae0008439130e014403884230e321c8470e87230e0200ac03f88468057000421c911f005605c2028c99912ea26542fd832f18521b44495404b801e032c021c00d03d600f610c80fc802706a4000400f800206a4000800d002604d4007899106a63294008878521d235ac09381ef1b39003e000800d002604d4007803986a607443c28d6a801f007c000843900fa003c021804b161631740bc4013831e003400f80010872053c2938013007200f403e804b204a2ae2025d0d1155d010e438902510fd00f600f84c900f9004e00680130073261c040884f18ba268a009c0390002003400f843900fa033c02d867b0e4100360d380018026000400681b902a6076c01e8385013e014400d82a30172358c027842f18f10036000809f007a004c039800d02a60e140ed80b90036358c2178c79026635a200dca6b0f0d00360218073001a10bc0288082801b05342e481a50ca219340288013016e012c0f581e9199a19744ff801b09d637940068dca816f027c02880b68087027c0288013157e09046ce8043016f19746ca4043813e01442878e2d1b3d000604f80430001027e00981568087010c009815700a2027c05b80e5065e012a072c013048102de05b8d98813f00f4028906b1b91010e01e84c5097e096201ec013007a063c0d98163028e055c091403d81ca010c009803d02ae027c0dc852702a6076c04b84f11aae012c09880f3044904c6615873f1c3a3ffc42480808173004c0ed8157039e09046ab409f867e004c0ed803d012e13c46b4801b03d5025e1268f9302f1010e1f2804280a3063c0d98163028e066c0e182470472039409889db0521004e04f8fad04da004c0c78185028e1ce48634013813e09b47d6805103d233347e1865d1c5a013c0098ff3218e02e40d282b1054600f414a81bb008e080c0f0827d085a054c35b8096852b370c14c8d3084db08f41238bc6813f3eb43c9818f030a051c3268651013e04aa0b9c17302f1022e822879909be265a01ec26d011600f47f3426d84da022c039819b028e063c7f3426d81163f9c0c781470336034a045c08b0387063c0d98163028e048e0cd8000816f110c647408b9622022c0dc8001067e022c0d286510c9a0b9c05b408b83d609b404481e90042048c0e1854906be022c6ca41c39b2636640f481c3004207b40a980b722220d9402790df03c1048e0f5826d011207a401081c31f8609bc0f6825d1fe644443c98365009e048c0a982951b9a370c6988ddd053310bc0f042958066268c4f88f111f51048e044921b05320eec07240b783b6169405b408383d6006c0278d2c807b058c0d94001800200f407280438106041201ec07320d600f41a481230a92372c2218ca4807b0a540218a70800310c4039818f030a06cc0a3864d0c9e194415980e510ba00f4599800105590ace0d9852105210ab615682b1993a21ec6ca42ad8886328a000c00103b501ce0398185055a0ac2000c0010f090ac6313921a855b01cc0d98163048e08e407281318262233a151cfc3243501ce6ec917700360a8c0ba8ddd03da363c156813700e6373c159855b16290ab66ec9177003605d41518ddd056201cc156840f037501ce8bb83db00e6) (q (ReplayFast.packedGroup 6 0x5ec24d8129007a0aa41be816f009e00c4028c37318d900c6094817b001e126c4798a99003a10a401b81b10552280c239849b07760354094800f00220d2401881f700ee29d411e80bc809f04a410b804d9bce0004152403d82520014262829f095a34ca014c02902f602ac002833d005b3acc08b4029809627740bd8417005202ac026803d1a6e043c088811315f619946f68d4b1bd61e6c74f842710ca00b45bb8194807b1284025800f0212311c01e8d3301960c7c21581c9179a0e04043835c809b012c07c836b0212032c01e404b801e3f5a014c59313ba012c2fa8e8f0f363a7c43280cb0051012e31780a0807b12dc142400f867a012c01e8021001e0412025c0110096003201ec64d0ca20044113819b0472015401e404b804219341a18fb706760922022cff30b0a0b1c10780451c19010e27e8080807b02ac8ef4027807a009c040403da2f2009c2c7858d007a0b644cd89911e4e13a445281fb172a24d46628edd055d00f62ee84df007a010c146828709ea009c2c6804d009624d2026c50d0375012e45282c7041e2e247f98585008b047c8ed40438be618a43b586e51cc900f616c85b5079100ee1e58ff6807300f43b5402981560daa013c40f004e00ec1ca802909be0a242c785f30b1a042c19785150ea21a1c01c82a08077009c26f82890bc217cc314803b05421b943b5833d031600f6200810a807700a42c7858d00730b4c0b681411c1a09c2014c027217e1b7436c8796804f00a40bc8029004e08842c7858d02da2efc1c891370dae39fc008818b0b560c6a014c2d9023a009e2c7858d081e05e40b681411e4e06d40fd8271024a1e2c76e82ba800303ac0004021833a000200ec197000100660a88000801f04bc000400781ea0002002c00702c600142e685cf007209ec4e54005800200ec0138005000e058c0ce8151031e00f424e84d1001e05ec1478117052e1e3a007c001000e0594010803b004e00f403e8151093a00140ce84d102c6149c0c7818d02f6006400783db003a045c102883b040d0066000816500fa058c0ce81510a4e02b400c8043020200a2021c3f10dba1b7c36c870d0a0214142d8863f08421da44e38181187e224a01ec03b0042001c10c816302ca45440f2402780020084003816302ca0674293803d003e06b410d8219008607741638027013a01f43168047008a221c80a8090808f266c3988990808b033c2648aeb18161f4a021c007003e0594293804500fa210414e804312290116000800702ca00140b18151015a000400f816502c606740a885270c52006c0148e1b020100f6000800702c600840028165033a0544293818d014602b400c8045007900a60ed815700520462022c6290cb601f404b857d0a0a1d2436c86e1106a1244356403d80020544293803d00fa124414e809700871324452403d81e6062201dc001000a001c0ce803b01ee077a01dc001000e067401081af000a03dc00f800102c605940a88527015a18a400d803b1cbe05cc4c8403b82ca15dc3f28a128053023410940218002001c0968151094200140b18165033a149c07a8011085607748b1813f047e0374290817b022e0a3c10381d110261b140fc8283069e0a6a002c001000e058c0ce8005025a004401081af04c50086000800501ea0eec010401d82f62a6412f400586fa000400381630d2605940ce8151031a03bc08a801d1ca600a4489810100ae001407081ff1b0d001600284fc80532ae40028970803b00041db8007033a058c01c83b900ea05948a88151002e0ebc07780290cb61a4c293818f031a0b3c0ee826303620564149832902f60cac01f84dd007634cc03e810b0a3a0074244901510ee1ccc42a403b840a0a3c0fe9107040d00e60528000805302a40038163005241440d0858309da1bfc17f89a700be026c6224007800203ec003403585de09da015c33902f9009e3b2820f21422d6a003c18f033e066c0138219000e00ac4ec81e48057063c006819e804f009c12381b70389009e003806d031e067c32880070c9a3eb412540078022001a004c25f0075001e0c7819f0336063401a8001031e067c07a803903360024003838f06b6052c00f8027005500e60cd86510c9e45541044027831e067c0cd801f0012001c1c7835100720d6c0a5818d004e01f401e810b05ee1bec74f871b201625c2013c001031e067c0cd801f0012001c1c7835100720d6c0a580f501de0634013403d82ae10ec6da403984ba09042fa805708762892013c157004e00f401c8ac8807b063c0cf864d012601ac0f9403988762a7a013c0391b6a325c6948d150876026401380b101a21a9402240399f1e042a015c15700fa00ac1208db0805710ec77340078012063c0cf819b031a0f940158219067e196c0ab818f033e066c00f864d1f5a09bc00390c10516284c28e86f1097a1bec02e843b00262b22015c37d031e067c321864d1f5a079402984ef1e560ebc2b94009831e067c0cd86430012414421b83d707a6014a004c18f033e066c0c68157005600e402b80351816067c321864d007a3c040a181f1001232242858ab3015d00f6000819f0c8609e44f38ab31dd6166c0574035806a261a01cc15700560974074807d006a302c70281f5197100d64858493027100ae01580351b660d046494035869e0d5c64c402b992a36bc0a18db68043) (ReplayFast.packedGroup 6 0x103c09c825b0216063c2008b3b02d1002600a8007003a18a4207810b0012100459d8169000a41d48124007801a076c0118001001a072c00a8031000e062c02b90f8800f000400681cb03b600940188ff70dbe1c3436b8e1d003e00543148037021600b421d8c5b000d00de00681cb002a43e488f824080630054017c08109fa3e4a012c00d039600541538139130e219c121402382ee3f0a00ec00d10c6008c00e8991109e009419f8248804b020400a82d9132e009c72a8cc90f3a1e8c2d9871f0e0229848818f6706aa261c0c681d8803b0004011802500fa00c40c08289019e124400e8177067e04e46058ef2804b010400a4023801a072c00a80bf13223e7c0bc400d800200bc01183530066075400f81a904ce13d401280150c5200dc000802f00460d4c01981d5001a04340d481d10062062c09c810b0876361a019c52d002a004e4cb840f02d10036000802f00460d4c0d485dd09ea009400a862904ce075400f8033007207446ac8d71001a004c02b8bf90876453a01cc001005e008c1a981d5003e06a413384f5004a0054314803781021cbc00688a4806700bc011835303aa00541398247047a12c40198f93010100ce017802503a235ca017c02f227200540208990805f009400a802f07c22642017c0010e9a009400a86291bea00bc0c5808102d205b414485f70576139401c86e4805f008c018833f00dd0096011802f004a000401980150c5205e46fa803702d205dc128801f005900de19f8354804b000401780230066178400a862909ea003c8e483530a5a39cc0b481d5003e1aa410582310449008e012802300670204017c2d90029008e01180250056096c2e2818f002a265c0408991004e172c84784fc8057096c0c780150bd2265c01389090a250096015800f0046066c051802b004a008c12d818f034e0054127865d016a0b640ff402b804a008c12d818f005e047c015402f84b617140c78d75005e07447d68e2d232600cc6f9402f82ae35d46d381d1049900ae66688ee804b008c0cd81a70b0e0702011c001003e008c012802b002a00bc16c80310c52264439788a5006e05fc02340378002258c00a8935046a25c2018c40f002900be0008023003e0054314808102f21e641168061044900ae000801f002a18a46fa802b010200b4128801c805b08cc1298140805700046fa80230e9a007c00a840f1336133c2f7859f132e09440214025802a261c153813905123e7c8bf81d112162bac1288df505563322011c001002a008c542898702721d844404023804600542078008804700540408c5d109d00564d180150c5a18bc0118d2513e206d40034023804a008c09b4025802a18dc12d818f1616212458840238002005404a862f0c6e18b454f8afb161634944f891c91092161410780450dbe3a7c58886bb0df608bc2cb802d0baa09ac0ba889322ee018a00ac001153e0004012801f00460a2409b8afb161620c48e481d1014e1b7c74f9101124a1aec37d8f11005600b444982cf00da061c4f88269008a00543b283dd04ca068a016c001003e064435780cf05ea0524139800f00b21d92015c137051208c4030800f1126064436d4015802a162c304806d01ae2d2c083811f0fd100960008a9f04b6063c0118ac916222c2c2008b3a8047000401180250b1200ac0cd825b0382170c0e5821100fa3fdc36f870d1592224c248802e80572bec015801715924664449402b817e00960008023005200b400f802b031e139c063864d0c86142c7db803f03960ffc7fb86df0e1a2a7c012841a805b05dc014802b867e02ca014c13704aa2492012c33f01a5008e0d481a70b0e0ce401583610166008c0ab825d04ae36b41b48db3086e07aa011c1a90b0e00ac00ec9d903d1005e0008a9e802314b426f852e801f09c416c896e80170d4c2644009800201f4085808123320602003c31b1195000e03e80018942000400781dd002100060018001000a00a425a817b0156001c1b5833d1d66014a001c029096a00040f08005067a09f419680ab000e3acc1b585931bf5000619e80ab001e00040cf818f020a003c000819f031e3acc25085c7005212d40bd805502de37c40f0827d065a37f2000c4a1005212d40bd80010006164c25b800901fe21741824009805212d4000817b0006164c25b83b9001e12841d789cb00ea00740d884290692074c0d58017077600dc00e81bf0472091403480e30045000e2508029096a05ec0128003022e01541d7806680030074250800105be0094005836b0362059c06d40018052078419684b50b26353c0008d1d18ca007425080ff188e0c1469e8087027600240ae8204800300a40f0832d18ca00740008429197e06fc6c38199044607bc2908912805300a410f802d009601340188029043e00b4025833d0252126c154837d001e067c0c7827d02de353450183bb040a11cc681813d1a7500b619e8029043e00b40038216805b0014066402982f60cf401e8029000a04a4759804f000a04a4016404f8d26013a01ec33d02f600f40148129009a0df40b78031195e37bc2218de6809b04a424d8051055100f6025802995620cf4014817b007a02ac026405587aa0ebc0f1404d801e12840cf85c7031e10ac759816f009900f601e837d003205ec029802506d6074c06a83af00f1014e2c9804f995a37b42218de4807b)))) (q (q (ReplayFast.packedGroup 4 0xa2473a80070a4e008485984e5001e05b42c081828043002401382891cea050200fc027051239d415d86e51d3e44dc0a0401d8042001a00cc00909be14b40e8803a801b009c00640118a92001a006c2d9002100264d1802f000e00340044011a0e633243ce85b30ee100364d181650a4e02044cb85ef133606d400640099322268c00e800902ae13d40ed808109fa001c01080190036357c008826712e5004600080070102002427a801b114a18a442580210a4e15244cb808b0dfa121400f818d09b5002600089a3000e008427a8963002216340138997004624d4004884309120122004c0010b16258c00380210102149c398899b0c6243045a081af03f60e4418d8009109d008e00080070042149c01181d71086011a008c9a3000e008400c8025051e0044133800112c6001c293802b130e199c3cd87410e3640044cd81e712e2210c047402b8002258c10a89708023268c012828f126a00444cb40258102001c0108635035e028c4278c5d130d008e2c680271e42265a00ec00112c500560b18006801b268c1478997126a009c1468cc88013100c37540078012005404082d9000e0074006898704b600ac0c78032801b00244b880010012005404082d912c6001c62e87531832213c0c690748013000400a80650012001c00e80150c52) (ReplayFast.packedGroup 3 0x1ae420e4003800e149c004800f000620ec2078892801f00240bc8007000200740e8818b0a4e20ec0c084a5043a049471086bf02da09dc112400d803200340bc801f017e007c004800d0a1a0bac00085fb03160604138815e801b0084007800d1125008600f80bf0041003e004801f0042000403e80cf0bf63b340aa875f0dae20c4007830b162a349427288bb1e1d0086010800d800e149c006402180322c2a00fc01f0042008c0c0402180020024012807d0042001c2938027216616c43b440258282008e00480070a4e0034014401f803e0024010c0070a4e00a200fc027003200241448e7502f20074004801f004e)) (q (ReplayFast.packedGroup 2 0x2a001c00305ba2782005cb0b001e002400d90f8800b001c293800903a20074004800f0002005c0088007000a149c00582290196103c3048924803b18fc282867b0e91005e00b8009081e003a00cc01d0069000e00e81d680030004001807d001200640708ab880330004443807d1d9a1b7c38680cf0922) (q (ReplayFast.packedGroup 1 0xa000c0050002001c0b28009801a004a002c001000e0594001c00d1621000600080030c5218b404a80191a49000e0028001001e00245858003115e) (ReplayFast.packedGroup 0 0x80150012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31822 : (runProg 6 (evenMask 217) (s31822,get4 s31822 0) p31822).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1.H3 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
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
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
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
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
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
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5899 := (m.poolC false [17] [57, 60] 1 0 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h20 h27 h28 h30 h47 h56 h64 h68 h76 h83 h84 h90 h91 h98 h102 h107 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u19 := (R u83 Z917 83)
  have u34 := (R u98 Z1712 98)
  have u38 := (R u102 Z1924 102)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u83 (R u71 (R u65 Z126 65) 71) 83)
  have good : Claims4 f s31822 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4577 u56 56) u120 120),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1046,Z5610,Z1046,Z1046⟩,⟨(R u57 Z2086 57),Z6472,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R (R Z3069 u91 91) u107 107) u127 127),Z7832,(R (R (R Z3069 u91 91) u107 107) u127 127),(R (R (R Z3069 u91 91) u107 107) u127 127)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z5039 u56 56) u120 120),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1231 u84 84) u120 120),Z5768,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2345,(R (R Z6796 u28 28) u68 68),Z2345,Z2345⟩,Z3331⟩,⟨⟨(R u76 Z595 76),Z5290,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1640,(R Z5856 u127 127),Z1640,Z1640⟩,⟨(R Z2584 u34 34),Z7018,(R Z2584 u34 34),(R Z2584 u34 34)⟩,Z3619⟩,⟨⟨(R u71 Z745 71),(R (R Z5396 u90 90) u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u98 Z1847 98),Z6116,(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R u126 Z2803 126),Z7551,(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4671 u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1076,(R Z5642 u127 127),Z1076,Z1076⟩,⟨(R Z2161 u34 34),Z6530,(R Z2161 u34 34),(R Z2161 u34 34)⟩,Z3120⟩,⟨⟨(R u71 Z362 71),(R Z5201 u90 90),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R u27 (R Z1363 u19 19) 27) u28 28),(R Z5788 u127 127),(R (R u27 (R Z1363 u19 19) 27) u28 28),(R (R u27 (R Z1363 u19 19) 27) u28 28)⟩,⟨(R u126 (R u102 Z2391 102) 126),(R (R Z6844 u28 28) u68 68),(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,Z3388⟩,⟨⟨Z629,(R Z5309 u127 127),Z629,Z629⟩,⟨(R u98 (R u65 Z1692 65) 98),Z5934,(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨(R u83 Z2649 83),Z7208,(R u83 Z2649 83),(R u83 Z2649 83)⟩,Z3715⟩,⟨⟨(R u76 Z791 76),(R (R (R Z5415 u56 56) u90 90) u120 120),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u102 Z1900 102),Z6212,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R Z2877 u127 127),Z7698,(R Z2877 u127 127),(R Z2877 u127 127)⟩,Z3885⟩⟩,⟨⟨⟨(R u20 Z157 20),(R (R Z4934 u56 56) u120 120),(R u20 Z157 20),(R u20 Z157 20)⟩,⟨Z1119,(R (R (R Z5677 u56 56) u107 107) u120 120),Z1119,Z1119⟩,⟨Z2247,(R Z6592 u47 47),Z2247,Z2247⟩,(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩,⟨⟨(R u65 Z427 65),Z5240,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1498,(R (R Z5810 u107 107) u127 127),Z1498,Z1498⟩,⟨Z2485,(R Z6879 u68 68),Z2485,Z2485⟩,Z3470⟩,⟨⟨Z659,(R Z5345 u90 90),Z659,Z659⟩,⟨(R u102 (R u98 Z1751 98) 102),(R Z6008 u68 68),(R u102 (R u98 Z1751 98) 102),(R u102 (R u98 Z1751 98) 102)⟩,⟨Z2700,Z7404,Z2700,Z2700⟩,Z3776⟩,⟨⟨(R u83 (R u65 Z849 65) 83),(R Z5542 u107 107),(R u83 (R u65 Z849 65) 83),(R u83 (R u65 Z849 65) 83)⟩,⟨(R u102 Z1974 102),Z6294,(R u102 Z1974 102),(R u102 Z1974 102)⟩,⟨(R u121 Z2953 121),(R Z7739 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R (R Z4243 u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z272 u38 38),(R Z4990 u127 127),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u83 (R u71 Z1161 71) 83),(R Z5704 u127 127),(R u83 (R u71 Z1161 71) 83),(R u83 (R u71 Z1161 71) 83)⟩,⟨(R Z2289 u107 107),Z6682,(R Z2289 u107 107),(R Z2289 u107 107)⟩,(R (R Z3232 u47 47) u64 64)⟩,⟨⟨Z493,Z5273,Z493,Z493⟩,⟨Z1581,Z5833,Z1581,Z1581⟩,⟨(R u57 Z2512 57),(R Z6922 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3570⟩,⟨⟨Z701,(R Z5378 u90 90),Z701,Z701⟩,⟨(R (R Z1815 u67 67) u107 107),Z6054,(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,⟨Z2741,(R Z7522 u28 28),Z2741,Z2741⟩,Z3823⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5574 u56 56) u120 120),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u71 Z2022 71),Z6368,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7777,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,(R Z4387 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4607 u107 107),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1053,Z5615,Z1053,Z1053⟩,⟨(R u57 Z2100 57),Z6488,(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R (R Z3094 u28 28) u64 64)⟩,⟨⟨(R u71 Z332 71),(R Z5046 u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u57 (R u27 Z1239 27) 57),(R Z5773 u127 127),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨(R u62 Z2354 62),(R Z6802 u68 68),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3341⟩,⟨⟨Z599,Z5294,Z599,Z599⟩,⟨Z1649,(R (R Z5860 u56 56) u120 120),Z1649,Z1649⟩,⟨(R u98 Z2602 98),Z7032,(R u98 Z2602 98),(R u98 Z2602 98)⟩,Z3645⟩,⟨⟨(R u71 Z751 71),(R Z5401 u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u98 Z1856 98),Z6144,(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨(R u126 Z2816 126),Z7562,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4711 u56 56) u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1088,(R Z5649 u127 127),Z1088,Z1088⟩,⟨(R u98 Z2171 98),(R Z6544 u28 28),(R u98 Z2171 98),(R u98 Z2171 98)⟩,(R u62 (R u57 Z3125 57) 62)⟩,⟨⟨(R u71 Z369 71),(R (R Z5207 u90 90) u127 127),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z5793 u56 56) u107 107) u120 120),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨Z2431,(R Z6851 u68 68),Z2431,Z2431⟩,Z3422⟩,⟨⟨Z638,(R Z5327 u90 90),Z638,Z638⟩,⟨(R u65 Z1700 65),(R Z5964 u68 68),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2668,(R Z7245 u47 47),Z2668,Z2668⟩,Z3722⟩,⟨⟨Z798,Z5511,Z798,Z798⟩,⟨Z1911,Z6238,Z1911,Z1911⟩,⟨(R u57 Z2941 57),Z7714,(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4071⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4944 u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1125,(R Z5686 u127 127),Z1125,Z1125⟩,⟨Z2254,Z6632,Z2254,Z2254⟩,(R u126 Z3199 126)⟩,⟨⟨Z436,(R Z5246 u127 127),Z436,Z436⟩,⟨(R u126 Z1536 126),(R (R (R (R Z5815 u56 56) u107 107) u120 120) u127 127),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2491,Z6887,Z2491,Z2491⟩,Z3519⟩,⟨⟨(R Z678 u30 30),(R (R Z5351 u90 90) u127 127),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R u102 (R u98 Z1755 98) 102),(R (R Z6018 u47 47) u68 68),(R u102 (R u98 Z1755 98) 102),(R u102 (R u98 Z1755 98) 102)⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z7451 u28 28),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,Z3783⟩,⟨⟨(R u65 Z856 65),(R (R Z5548 u56 56) u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1987 7),(R Z6312 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2957 121),(R (R Z7751 u28 28) u47 47),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4267 u90 90)⟩⟩,⟨⟨⟨(R u102 Z291 102),Z5017,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u71 Z1169 71),(R Z5753 u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2316 u47 47),(R Z6702 u47 47),(R Z2316 u47 47),(R Z2316 u47 47)⟩,(R Z3237 u47 47)⟩,⟨⟨(R u76 Z573 76),(R Z5277 u107 107),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R Z1603 u127 127),Z5838,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u121 Z2538 121),(R Z6949 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3579⟩,⟨⟨Z705,(R (R Z5382 u90 90) u107 107),Z705,Z705⟩,⟨Z1823,Z6068,Z1823,Z1823⟩,⟨Z2761,(R (R Z7528 u28 28) u47 47),Z2761,Z2761⟩,Z3833⟩,⟨⟨(R (R (R u83 (R Z967 u67 67) 83) u84 84) u91 91),(R (R Z5581 u56 56) u120 120),(R (R (R u83 (R Z967 u67 67) 83) u84 84) u91 91),(R (R (R u83 (R Z967 u67 67) 83) u84 84) u91 91)⟩,⟨Z2048,Z6382,Z2048,Z2048⟩,⟨Z3018,Z7787,Z3018,Z3018⟩,Z4408⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4635,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1060,(R (R (R Z5622 u56 56) u107 107) u120 120),Z1060,Z1060⟩,⟨(R u121 Z2126 121),Z6508,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3104⟩,⟨⟨(R u7 Z336 7),(R (R Z5054 u56 56) u120 120),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1280 121),Z5777,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u62 Z2367 62),(R Z6830 u68 68),(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3355⟩,⟨⟨Z615,Z5298,Z615,Z615⟩,⟨Z1654,(R (R (R Z5867 u56 56) u120 120) u127 127),Z1654,Z1654⟩,⟨Z2634,(R Z7115 u47 47),Z2634,Z2634⟩,Z3668⟩,⟨⟨Z774,(R (R (R Z5405 u56 56) u90 90) u120 120),Z774,Z774⟩,⟨Z1871,Z6168,Z1871,Z1871⟩,⟨Z2839,(R Z7651 u28 28),Z2839,Z2839⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4728 u56 56) u120 120) u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1102 u30 30),(R Z5663 u107 107),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2204,(R Z6555 u28 28),Z2204,Z2204⟩,(R u126 (R u121 Z3155 121) 126)⟩,⟨⟨(R u1 Z389 1),Z5228,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1470 u30 30),(R (R (R Z5799 u56 56) u107 107) u120 120),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z6864 u68 68),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,Z3443⟩,⟨⟨Z647,(R Z5334 u90 90),Z647,Z647⟩,⟨(R u102 (R u98 Z1739 98) 102),(R Z5976 u68 68),(R u102 (R u98 Z1739 98) 102),(R u102 (R u98 Z1739 98) 102)⟩,⟨(R u20 Z2675 20),(R Z7256 u28 28),(R u20 Z2675 20),(R u20 Z2675 20)⟩,Z3739⟩,⟨⟨(R u76 Z803 76),Z5516,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u102 Z1954 102),(R Z6256 u28 28),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u57 Z2945 57),(R Z7724 u47 47),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4119 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4951 u90 90) u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1129,Z5691,Z1129,Z1129⟩,⟨(R u76 Z2281 76),Z6646,(R u76 Z2281 76),(R u76 Z2281 76)⟩,(R u126 Z3203 126)⟩,⟨⟨(R Z462 u12 12),Z5254,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R Z1547 u90 90),(R (R Z5820 u56 56) u120 120),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2501,Z6892,Z2501,Z2501⟩,Z3531⟩,⟨⟨Z684,(R Z5359 u90 90),Z684,Z684⟩,⟨Z1765,(R Z6028 u68 68),Z1765,Z1765⟩,⟨Z2723,Z7484,Z2723,Z2723⟩,Z3792⟩,⟨⟨(R u20 Z879 20),(R Z5555 u107 107),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨(R u71 Z2007 71),Z6332,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2961 121),(R Z7759 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4291 u90 90)⟩⟩,⟨⟨⟨(R u7 Z305 7),(R Z5023 u107 107),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1175 71),(R (R (R Z5758 u56 56) u107 107) u120 120),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2321 u47 47),Z6712,(R Z2321 u47 47),(R Z2321 u47 47)⟩,(R (R Z3315 u120 120) u127 127)⟩,⟨⟨(R u76 Z579 76),(R (R (R Z5282 u56 56) u107 107) u120 120),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1614,(R (R Z5844 u56 56) u120 120),Z1614,Z1614⟩,⟨(R u121 Z2550 121),Z6976,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3594⟩,⟨⟨(R u7 Z716 7),(R (R (R (R Z5387 u56 56) u90 90) u107 107) u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1827,Z6086,Z1827,Z1827⟩,⟨Z2769,Z7535,Z2769,Z2769⟩,Z3840⟩,⟨⟨(R u20 Z983 20),(R (R (R Z5585 u56 56) u120 120) u127 127),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R u102 Z2057 102),(R Z6392 u47 47),(R u102 Z2057 102),(R u102 Z2057 102)⟩,⟨(R u57 (R u27 Z3022 27) 57),(R Z7794 u47 47),(R u57 (R u27 Z3022 27) 57),(R u57 (R u27 Z3022 27) 57)⟩,Z4443⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4647 u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1072,Z5632,Z1072,Z1072⟩,⟨Z2149,Z6516,Z2149,Z2149⟩,Z3116⟩,⟨⟨(R u7 Z341 7),(R Z5196 u90 90),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1312 u28 28),Z5784,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u126 Z2384 126),(R Z6837 u68 68),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3382⟩,⟨⟨Z623,(R Z5302 u127 127),Z623,Z623⟩,⟨Z1658,(R (R (R Z5872 u56 56) u120 120) u127 127),Z1658,Z1658⟩,⟨(R u83 Z2643 83),(R Z7142 u47 47),(R u83 Z2643 83),(R u83 Z2643 83)⟩,Z3707⟩,⟨⟨(R u76 Z785 76),(R (R Z5411 u90 90) u127 127),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R Z1895 u38 38),Z6192,(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨(R (R Z2872 u120 120) u127 127),(R Z7693 u28 28),(R (R Z2872 u120 120) u127 127),(R (R Z2872 u120 120) u127 127)⟩,Z3881⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z4927,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z1113,(R (R Z5669 u56 56) u120 120),Z1113,Z1113⟩,⟨Z2242,Z6576,Z2242,Z2242⟩,(R u62 Z3182 62)⟩,⟨⟨(R u65 Z418 65),(R Z5234 u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1490,(R (R (R Z5804 u56 56) u107 107) u120 120),Z1490,Z1490⟩,⟨(R (R Z2475 u47 47) u64 64),(R Z6874 u68 68),(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,Z3455⟩,⟨⟨Z652,(R (R Z5339 u90 90) u127 127),Z652,Z652⟩,⟨(R u102 (R u98 Z1744 98) 102),(R (R Z5990 u28 28) u68 68),(R u102 (R u98 Z1744 98) 102),(R u102 (R u98 Z1744 98) 102)⟩,⟨(R u20 Z2682 20),Z7379,(R u20 Z2682 20),(R u20 Z2682 20)⟩,Z3760⟩,⟨⟨(R u83 (R u65 Z840 65) 83),(R Z5520 u127 127),(R u83 (R u65 Z840 65) 83),(R u83 (R u65 Z840 65) 83)⟩,⟨(R u102 (R u98 Z1962 98) 102),Z6276,(R u102 (R u98 Z1962 98) 102),(R u102 (R u98 Z1962 98) 102)⟩,⟨(R u121 Z2949 121),Z7729,(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4215⟩⟩,⟨⟨⟨Z247,Z4975,Z247,Z247⟩,⟨(R u7 Z1143 7),Z5696,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2285,Z6660,Z2285,Z2285⟩,(R u126 Z3207 126)⟩,⟨⟨(R u76 Z479 76),(R Z5268 u107 107),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u27 Z1560 27),(R (R Z5825 u56 56) u120 120),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2505,(R Z6898 u47 47),Z2505,Z2505⟩,Z3564⟩,⟨⟨Z693,(R (R Z5373 u90 90) u107 107),Z693,Z693⟩,⟨Z1790,Z6040,Z1790,Z1790⟩,⟨Z2732,Z7513,Z2732,Z2732⟩,Z3806⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5565 u127 127),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u71 Z2016 71),Z6356,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2965,(R (R Z7763 u28 28) u47 47),Z2965,Z2965⟩,(R (R Z4311 u90 90) u127 127)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z5029,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1210,Z5764,Z1210,Z1210⟩,⟨Z2336,(R (R Z6754 u28 28) u68 68),Z2336,Z2336⟩,Z3321⟩,⟨⟨(R u76 Z588 76),Z5286,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1634,(R (R Z5850 u56 56) u120 120),Z1634,Z1634⟩,⟨Z2564,(R Z6997 u28 28),Z2564,Z2564⟩,Z3614⟩,⟨⟨(R u71 Z736 71),(R Z5391 u90 90),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1837,Z6104,Z1837,Z1837⟩,⟨(R u62 Z2777 62),Z7547,(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3859⟩,⟨⟨(R (R u20 (R Z994 u19 19) 20) u28 28),(R (R Z5595 u56 56) u120 120),(R (R u20 (R Z994 u19 19) 20) u28 28),(R (R u20 (R Z994 u19 19) 20) u28 28)⟩,⟨(R u102 Z2071 102),Z6452,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u57 Z3032 57),Z7825,(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4555 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4579 u56 56) u120 120),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1047,Z5611,Z1047,Z1047⟩,⟨(R u57 Z2089 57),Z6476,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3071,(R Z7843 u47 47),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z326 71),(R Z5041 u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1233 u84 84) u120 120),Z5770,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2346,(R Z6797 u68 68),Z2346,Z2346⟩,Z3333⟩,⟨⟨(R u76 (R Z596 u68 68) 76),(R Z5291 u127 127),(R u76 (R Z596 u68 68) 76),(R u76 (R Z596 u68 68) 76)⟩,⟨Z1641,(R (R Z5857 u56 56) u120 120),Z1641,Z1641⟩,⟨(R Z2585 u34 34),Z7020,(R Z2585 u34 34),(R Z2585 u34 34)⟩,Z3620⟩,⟨⟨(R u71 Z746 71),(R Z5397 u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1849,Z6124,Z1849,Z1849⟩,⟨(R u126 (R u102 Z2806 102) 126),Z7555,(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩,Z3864⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R (R Z4681 u56 56) u120 120),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z1077,(R (R Z5644 u56 56) u120 120),Z1077,Z1077⟩,⟨(R Z2162 u34 34),Z6532,(R Z2162 u34 34),(R Z2162 u34 34)⟩,Z3121⟩,⟨⟨(R u71 Z363 71),(R Z5204 u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R u27 Z1364 27) u28 28),(R Z5789 u107 107),(R (R u27 Z1364 27) u28 28),(R (R u27 Z1364 27) u28 28)⟩,⟨(R u126 Z2393 126),(R (R (R Z6845 u28 28) u47 47) u68 68),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3390⟩,⟨⟨Z631,(R (R Z5310 u56 56) u120 120),Z631,Z631⟩,⟨(R u98 (R u65 Z1694 65) 98),Z5950,(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨(R u83 Z2658 83),Z7213,(R u83 Z2658 83),(R u83 Z2658 83)⟩,Z3716⟩,⟨⟨(R u76 Z795 76),(R (R (R (R Z5416 u56 56) u90 90) u120 120) u127 127),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u102 Z1902 102),(R Z6224 u47 47),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u57 Z2938 57),Z7701,(R u57 Z2938 57),(R u57 Z2938 57)⟩,Z3886⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z4939 u90 90),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1121,(R Z5678 u107 107),Z1121,Z1121⟩,⟨Z2248,Z6594,Z2248,Z2248⟩,(R u126 Z3195 126)⟩,⟨⟨(R u65 Z428 65),Z5241,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1499,(R Z5812 u107 107),Z1499,Z1499⟩,⟨Z2488,Z6884,Z2488,Z2488⟩,Z3472⟩,⟨⟨Z663,(R Z5346 u90 90),Z663,Z663⟩,⟨(R u98 Z1752 98),(R Z6012 u68 68),(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨Z2706,Z7407,Z2706,Z2706⟩,Z3778⟩,⟨⟨(R u83 (R u65 Z851 65) 83),Z5544,(R u83 (R u65 Z851 65) 83),(R u83 (R u65 Z851 65) 83)⟩,⟨Z1977,Z6296,Z1977,Z1977⟩,⟨(R u121 Z2954 121),(R Z7740 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4251 u127 127)⟩⟩,⟨⟨⟨Z287,(R (R Z4999 u56 56) u120 120),Z287,Z287⟩,⟨(R u71 Z1163 71),(R (R Z5705 u56 56) u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2295,Z6688,Z2295,Z2295⟩,(R Z3233 u64 64)⟩,⟨⟨Z506,(R (R Z5274 u56 56) u120 120),Z506,Z506⟩,⟨Z1582,(R Z5834 u127 127),Z1582,Z1582⟩,⟨(R u57 Z2516 57),Z6923,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3572⟩,⟨⟨Z702,(R (R (R Z5379 u56 56) u90 90) u120 120),Z702,Z702⟩,⟨(R (R Z1816 u67 67) u107 107),Z6056,(R (R Z1816 u67 67) u107 107),(R (R Z1816 u67 67) u107 107)⟩,⟨Z2744,(R Z7524 u28 28),Z2744,Z2744⟩,Z3824⟩,⟨⟨(R u83 Z956 83),Z5575,(R u83 Z956 83),(R u83 Z956 83)⟩,⟨(R u71 Z2023 71),Z6374,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7778,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,Z4391⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4611 u56 56) u107 107) u120 120),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1054,(R Z5616 u127 127),Z1054,Z1054⟩,⟨(R u121 Z2115 121),Z6492,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R (R Z3097 u28 28) u64 64)⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R (R Z5048 u56 56) u120 120),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u57 Z1242 57),Z5774,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u62 Z2358 62),(R (R Z6803 u47 47) u68 68),(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3351⟩,⟨⟨Z605,(R (R Z5295 u56 56) u120 120),Z605,Z605⟩,⟨Z1650,(R (R (R Z5861 u56 56) u120 120) u127 127),Z1650,Z1650⟩,⟨Z2608,(R Z7050 u47 47),Z2608,Z2608⟩,Z3647⟩,⟨⟨Z754,(R (R Z5402 u90 90) u127 127),Z754,Z754⟩,⟨(R u98 Z1858 98),Z6148,(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨(R u126 (R u102 Z2818 102) 126),(R Z7564 u47 47),(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4723 u56 56) u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1097 u30 30),(R (R Z5650 u56 56) u120 120),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2185,(R Z6548 u28 28),Z2185,Z2185⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨(R u71 Z370 71),Z5222,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1447,(R Z5794 u107 107),Z1447,Z1447⟩,⟨(R (R Z2448 u107 107) u127 127),(R Z6852 u68 68),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,Z3424⟩,⟨⟨Z641,(R Z5330 u90 90),Z641,Z641⟩,⟨(R u65 Z1701 65),(R Z5968 u68 68),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2669,(R Z7252 u28 28),Z2669,Z2669⟩,Z3733⟩,⟨⟨Z799,Z5513,Z799,Z799⟩,⟨Z1914,Z6240,Z1914,Z1914⟩,⟨(R u57 Z2942 57),(R Z7715 u47 47),(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R Z4087 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4945 u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1126,Z5687,Z1126,Z1126⟩,⟨Z2256,Z6634,Z2256,Z2256⟩,(R u126 Z3200 126)⟩,⟨⟨Z440,Z5248,Z440,Z440⟩,⟨(R u126 Z1541 126),(R (R Z5816 u107 107) u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2495,Z6889,Z2495,Z2495⟩,Z3521⟩,⟨⟨Z679,(R Z5353 u90 90),Z679,Z679⟩,⟨(R u102 (R u98 Z1756 98) 102),(R (R Z6020 u47 47) u68 68),(R u102 (R u98 Z1756 98) 102),(R u102 (R u98 Z1756 98) 102)⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z7458 u47 47),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,Z3784⟩,⟨⟨Z864,(R Z5550 u127 127),Z864,Z864⟩,⟨(R u7 Z1990 7),Z6316,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2958 121),(R Z7752 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4275 u90 90)⟩⟩,⟨⟨⟨(R u102 Z292 102),(R (R Z5018 u56 56) u120 120),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u71 Z1171 71),(R Z5754 u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2318 u47 47),(R Z6704 u47 47),(R Z2318 u47 47),(R Z2318 u47 47)⟩,(R u126 Z3302 126)⟩,⟨⟨(R u76 Z575 76),(R Z5278 u107 107),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R (R Z1604 u91 91) u127 127),(R (R Z5840 u56 56) u120 120),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R u121 Z2542 121),Z6952,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3589⟩,⟨⟨(R u7 Z707 7),(R (R Z5383 u90 90) u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1824,Z6076,Z1824,Z1824⟩,⟨Z2764,(R Z7529 u28 28),Z2764,Z2764⟩,Z3835⟩,⟨⟨(R (R (R u83 (R Z968 u67 67) 83) u84 84) u91 91),Z5582,(R (R (R u83 (R Z968 u67 67) 83) u84 84) u91 91),(R (R (R u83 (R Z968 u67 67) 83) u84 84) u91 91)⟩,⟨(R Z2052 u38 38),Z6384,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u57 Z3019 57),(R Z7788 u47 47),(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R (R Z4411 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4636,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1064,(R (R Z5624 u107 107) u127 127),Z1064,Z1064⟩,⟨(R u121 Z2128 121),Z6510,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3106⟩,⟨⟨(R u7 Z337 7),(R (R (R Z5055 u56 56) u120 120) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1282 u90 90) u91 91),(R Z5778 u127 127),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R u126 Z2377 126),(R Z6834 u68 68),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3372⟩,⟨⟨Z618,Z5299,Z618,Z618⟩,⟨Z1655,(R (R Z5869 u56 56) u120 120),Z1655,Z1655⟩,⟨(R Z2635 u19 19),(R Z7118 u28 28),(R Z2635 u19 19),(R Z2635 u19 19)⟩,Z3670⟩,⟨⟨(R Z779 u12 12),(R Z5406 u90 90),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1888,Z6172,Z1888,Z1888⟩,⟨(R Z2848 u56 56),(R Z7688 u28 28),(R Z2848 u56 56),(R Z2848 u56 56)⟩,Z3878⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R Z4921 u90 90),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z1103,Z5665,Z1103,Z1103⟩,⟨Z2209,(R (R Z6560 u28 28) u47 47),Z2209,Z2209⟩,(R u126 (R u121 Z3156 121) 126)⟩,⟨⟨(R u1 Z392 1),Z5229,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1471 u30 30),(R Z5800 u107 107),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z6865 u68 68),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,Z3446⟩,⟨⟨Z649,(R Z5336 u90 90),Z649,Z649⟩,⟨(R u98 Z1740 98),(R Z5984 u68 68),(R u98 Z1740 98),(R u98 Z1740 98)⟩,⟨(R u20 Z2676 20),(R Z7262 u47 47),(R u20 Z2676 20),(R u20 Z2676 20)⟩,Z3741⟩,⟨⟨Z808,Z5517,Z808,Z808⟩,⟨(R u102 (R u98 Z1957 98) 102),Z6260,(R u102 (R u98 Z1957 98) 102),(R u102 (R u98 Z1957 98) 102)⟩,⟨(R u57 Z2946 57),Z7725,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4191 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4966,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1132 7),(R Z5692 u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2282,Z6648,Z2282,Z2282⟩,(R u126 Z3204 126)⟩,⟨⟨(R u76 Z467 76),(R (R Z5255 u56 56) u120 120),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1553,Z5821,Z1553,Z1553⟩,⟨Z2502,Z6894,Z2502,Z2502⟩,Z3534⟩,⟨⟨Z686,(R (R (R Z5360 u56 56) u90 90) u120 120),Z686,Z686⟩,⟨Z1773,Z6030,Z1773,Z1773⟩,⟨Z2726,(R Z7502 u28 28),Z2726,Z2726⟩,Z3801⟩,⟨⟨Z882,(R (R (R Z5556 u56 56) u107 107) u120 120),Z882,Z882⟩,⟨(R u71 Z2010 71),(R Z6340 u47 47),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2962 121),(R (R Z7760 u28 28) u47 47),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R (R Z4301 u56 56) u90 90) u120 120)⟩⟩,⟨⟨⟨(R u7 Z316 7),(R (R (R Z5026 u56 56) u107 107) u120 120),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1182,(R Z5759 u107 107),Z1182,Z1182⟩,⟨Z2325,(R Z6713 u68 68),Z2325,Z2325⟩,Z3318⟩,⟨⟨(R u76 Z582 76),(R Z5283 u107 107),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5847 u56 56) u120 120),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2551 121),(R Z6979 u47 47),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3595⟩,⟨⟨(R u7 Z719 7),(R (R Z5388 u90 90) u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1828,(R Z6092 u47 47),Z1828,Z1828⟩,⟨Z2770,(R Z7536 u47 47),Z2770,Z2770⟩,Z3841⟩,⟨⟨(R u20 Z986 20),(R Z5586 u127 127),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u102 Z2058 102),Z6394,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u57 Z3029 57),Z7796,(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R (R Z4459 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4648 u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1073,(R (R Z5635 u56 56) u120 120),Z1073,Z1073⟩,⟨(R Z2157 u34 34),Z6518,(R Z2157 u34 34),(R Z2157 u34 34)⟩,Z3117⟩,⟨⟨(R u7 Z342 7),(R Z5198 u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5785 u127 127),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u126 Z2386 126),(R (R Z6839 u28 28) u68 68),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3384⟩,⟨⟨Z625,(R (R Z5304 u56 56) u120 120),Z625,Z625⟩,⟨Z1659,Z5886,Z1659,Z1659⟩,⟨(R u83 Z2646 83),(R Z7155 u47 47),(R u83 Z2646 83),(R u83 Z2646 83)⟩,Z3708⟩,⟨⟨Z787,(R (R (R Z5412 u56 56) u90 90) u120 120),Z787,Z787⟩,⟨Z1897,(R Z6196 u28 28),Z1897,Z1897⟩,⟨(R (R Z2873 u120 120) u127 127),(R (R Z7694 u28 28) u47 47),(R (R Z2873 u120 120) u127 127),(R (R Z2873 u120 120) u127 127)⟩,Z3882⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4929,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1114,Z5670,Z1114,Z1114⟩,⟨Z2243,Z6580,Z2243,Z2243⟩,(R u62 Z3188 62)⟩,⟨⟨(R u65 Z421 65),Z5237,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1495,(R Z5805 u107 107),Z1495,Z1495⟩,⟨(R (R Z2477 u47 47) u64 64),(R (R Z6875 u47 47) u68 68),(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,Z3456⟩,⟨⟨Z653,(R Z5342 u90 90),Z653,Z653⟩,⟨(R u98 Z1746 98),(R (R Z5992 u28 28) u68 68),(R u98 Z1746 98),(R u98 Z1746 98)⟩,⟨(R u20 Z2686 20),Z7381,(R u20 Z2686 20),(R u20 Z2686 20)⟩,Z3762⟩,⟨⟨(R u65 Z843 65),Z5528,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u102 (R u98 Z1963 98) 102),(R Z6284 u47 47),(R u102 (R u98 Z1963 98) 102),(R u102 (R u98 Z1963 98) 102)⟩,⟨(R u121 Z2950 121),(R Z7736 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R Z4219 u107 107)⟩⟩,⟨⟨⟨Z268,(R (R Z4976 u56 56) u120 120),Z268,Z268⟩,⟨(R u7 Z1145 7),(R (R Z5699 u56 56) u120 120),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u76 Z2286 76),(R Z6664 u47 47),(R u76 Z2286 76),(R u76 Z2286 76)⟩,(R u126 Z3208 126)⟩,⟨⟨(R u76 Z481 76),Z5269,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u27 Z1566 27),(R Z5827 u127 127),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2506,Z6899,Z2506,Z2506⟩,Z3566⟩,⟨⟨Z695,(R Z5374 u90 90),Z695,Z695⟩,⟨Z1797,Z6044,Z1797,Z1797⟩,⟨Z2735,Z7515,Z2735,Z2735⟩,Z3808⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5568,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u71 Z2018 71),Z6358,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7764 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,Z4371⟩⟩,⟨⟨⟨(R u71 Z321 71),Z5030,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1222,(R (R Z5765 u56 56) u120 120),Z1222,Z1222⟩,⟨Z2339,(R Z6757 u68 68),Z2339,Z2339⟩,Z3325⟩,⟨⟨(R u76 Z591 76),Z5287,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1637,(R (R (R Z5851 u56 56) u120 120) u127 127),Z1637,Z1637⟩,⟨Z2567,(R Z6999 u28 28),Z2567,Z2567⟩,Z3615⟩,⟨⟨(R u71 Z739 71),(R Z5393 u90 90),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1838,Z6108,Z1838,Z1838⟩,⟨(R u62 Z2781 62),Z7548,(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3860⟩,⟨⟨Z1023,(R Z5597 u127 127),Z1023,Z1023⟩,⟨Z2074,(R Z6456 u28 28),Z2074,Z2074⟩,⟨(R u57 (R u27 Z3033 27) 57),(R Z7827 u47 47),(R u57 (R u27 Z3033 27) 57),(R u57 (R u27 Z3033 27) 57)⟩,Z4559⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4587 u127 127),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1049,Z5612,Z1049,Z1049⟩,⟨(R u57 Z2095 57),(R Z6484 u47 47),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z3092 u64 64),Z7844,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u71 Z330 71),Z5042,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5771 u56 56) u120 120),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2348,(R Z6799 u68 68),Z2348,Z2348⟩,Z3337⟩,⟨⟨(R u76 (R Z597 u68 68) 76),Z5292,(R u76 (R Z597 u68 68) 76),(R u76 (R Z597 u68 68) 76)⟩,⟨Z1643,Z5858,Z1643,Z1643⟩,⟨(R Z2586 u34 34),(R Z7024 u47 47),(R Z2586 u34 34),(R Z2586 u34 34)⟩,Z3642⟩,⟨⟨(R u71 Z748 71),(R Z5399 u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1850,Z6128,Z1850,Z1850⟩,⟨(R u126 Z2807 126),Z7557,(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4683 u56 56) u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1079,(R Z5646 u127 127),Z1079,Z1079⟩,⟨(R u98 Z2164 98),(R Z6534 u28 28),(R u98 Z2164 98),(R u98 Z2164 98)⟩,Z3123⟩,⟨⟨(R u71 Z364 71),(R (R (R Z5205 u56 56) u90 90) u120 120),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R u27 (R Z1365 u19 19) 27) u28 28),(R Z5790 u107 107),(R (R u27 (R Z1365 u19 19) 27) u28 28),(R (R u27 (R Z1365 u19 19) 27) u28 28)⟩,⟨(R u126 (R u102 Z2394 102) 126),(R (R Z6846 u28 28) u68 68),(R u126 (R u102 Z2394 102) 126),(R u126 (R u102 Z2394 102) 126)⟩,Z3413⟩,⟨⟨Z632,(R (R (R Z5311 u56 56) u120 120) u127 127),Z632,Z632⟩,⟨(R u98 (R u65 Z1695 65) 98),(R Z5956 u68 68),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨Z2660,(R Z7238 u28 28),Z2660,Z2660⟩,Z3718⟩,⟨⟨(R u76 Z796 76),(R (R Z5417 u90 90) u127 127),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u102 Z1903 102),Z6232,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R u57 Z2939 57),(R Z7702 u47 47),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4055⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4942 u90 90),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1123,(R (R Z5679 u107 107) u127 127),Z1123,Z1123⟩,⟨Z2250,Z6596,Z2250,Z2250⟩,(R u126 Z3197 126)⟩,⟨⟨(R u65 Z430 65),Z5243,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u126 Z1530 126),(R (R Z5813 u107 107) u127 127),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2489,Z6885,Z2489,Z2489⟩,Z3509⟩,⟨⟨(R Z676 u30 30),(R Z5347 u90 90),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R u98 Z1753 98),(R Z6014 u68 68),(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨(R Z2713 u120 120),Z7409,(R Z2713 u120 120),(R Z2713 u120 120)⟩,Z3780⟩,⟨⟨(R u83 (R u65 Z853 65) 83),Z5545,(R u83 (R u65 Z853 65) 83),(R u83 (R u65 Z853 65) 83)⟩,⟨(R u7 Z1981 7),Z6304,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2955 121),(R Z7749 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4259 u90 90)⟩⟩,⟨⟨⟨(R u102 Z288 102),(R Z5012 u107 107),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u71 Z1165 71),(R (R (R Z5706 u56 56) u120 120) u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2304,(R Z6692 u47 47),Z2304,Z2304⟩,(R (R Z3234 u47 47) u64 64)⟩,⟨⟨(R Z515 u12 12),Z5275,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R (R Z1601 u91 91) u127 127),(R (R Z5835 u56 56) u120 120),(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨(R u57 Z2518 57),Z6926,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3574⟩,⟨⟨Z703,(R Z5380 u90 90),Z703,Z703⟩,⟨(R (R Z1817 u67 67) u107 107),Z6058,(R (R Z1817 u67 67) u107 107),(R (R Z1817 u67 67) u107 107)⟩,⟨Z2745,(R Z7526 u28 28),Z2745,Z2745⟩,Z3825⟩,⟨⟨(R (R (R u83 (R Z964 u67 67) 83) u84 84) u91 91),(R Z5576 u127 127),(R (R (R u83 (R Z964 u67 67) 83) u84 84) u91 91),(R (R (R u83 (R Z964 u67 67) 83) u84 84) u91 91)⟩,⟨Z2030,Z6376,Z2030,Z2030⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7779 u47 47),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,Z4392⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4619 u107 107) u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1056,(R Z5618 u107 107),Z1056,Z1056⟩,⟨(R u121 Z2117 121),Z6500,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3102⟩,⟨⟨Z334,(R (R Z5051 u56 56) u120 120),Z334,Z334⟩,⟨(R u57 (R u27 Z1248 27) 57),Z5775,(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨(R u62 Z2360 62),(R Z6804 u68 68),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3352⟩,⟨⟨Z606,Z5296,Z606,Z606⟩,⟨Z1652,(R (R Z5863 u56 56) u120 120),Z1652,Z1652⟩,⟨Z2613,(R Z7085 u28 28),Z2613,Z2613⟩,Z3651⟩,⟨⟨Z758,(R Z5403 u90 90),Z758,Z758⟩,⟨Z1861,Z6152,Z1861,Z1861⟩,⟨Z2825,(R Z7633 u28 28),Z2825,Z2825⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4724 u56 56) u120 120),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1098 u30 30),(R (R (R Z5651 u56 56) u120 120) u127 127),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2191,(R Z6552 u28 28),Z2191,Z2191⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨(R Z386 u68 68),Z5225,(R Z386 u68 68),(R Z386 u68 68)⟩,⟨Z1461,(R (R Z5795 u107 107) u127 127),Z1461,Z1461⟩,⟨(R (R Z2450 u107 107) u127 127),(R (R Z6853 u47 47) u68 68),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,Z3425⟩,⟨⟨Z644,(R Z5332 u90 90),Z644,Z644⟩,⟨(R u65 Z1703 65),(R Z5972 u68 68),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u20 Z2670 20),(R (R Z7254 u28 28) u47 47),(R u20 Z2670 20),(R u20 Z2670 20)⟩,Z3735⟩,⟨⟨Z800,Z5514,Z800,Z800⟩,⟨Z1923,Z6248,Z1923,Z1923⟩,⟨(R u57 Z2943 57),Z7716,(R u57 Z2943 57),(R u57 Z2943 57)⟩,Z4091⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4946 u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1127,Z5689,Z1127,Z1127⟩,⟨Z2259,Z6636,Z2259,Z2259⟩,(R u126 Z3201 126)⟩,⟨⟨Z450,(R Z5249 u107 107),Z450,Z450⟩,⟨(R u126 Z1542 126),Z5817,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2497,Z6890,Z2497,Z2497⟩,Z3524⟩,⟨⟨Z680,(R (R Z5354 u90 90) u107 107),Z680,Z680⟩,⟨(R u102 (R u98 Z1757 98) 102),(R Z6022 u68 68),(R u102 (R u98 Z1757 98) 102),(R u102 (R u98 Z1757 98) 102)⟩,⟨(R (R Z2718 u84 84) u120 120),Z7472,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,Z3787⟩,⟨⟨(R u20 Z875 20),(R Z5552 u107 107),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R u7 Z1993 7),Z6324,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2959 121),(R Z7753 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R (R Z4279 u90 90) u107 107)⟩⟩,⟨⟨⟨(R u102 Z293 102),(R Z5020 u127 127),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u83 (R u71 Z1172 71) 83),(R Z5755 u107 107),(R u83 (R u71 Z1172 71) 83),(R u83 (R u71 Z1172 71) 83)⟩,⟨(R Z2319 u47 47),(R Z6708 u47 47),(R Z2319 u47 47),(R Z2319 u47 47)⟩,(R u126 Z3303 126)⟩,⟨⟨(R u76 Z576 76),(R Z5279 u107 107),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R (R Z1605 u91 91) u127 127),Z5841,(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨(R u121 Z2544 121),Z6957,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3591⟩,⟨⟨(R u7 Z710 7),(R (R Z5384 u90 90) u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1825,Z6080,Z1825,Z1825⟩,⟨Z2766,(R Z7530 u28 28),Z2766,Z2766⟩,Z3837⟩,⟨⟨(R (R u83 (R Z969 u67 67) 83) u91 91),(R Z5583 u127 127),(R (R u83 (R Z969 u67 67) 83) u91 91),(R (R u83 (R Z969 u67 67) 83) u91 91)⟩,⟨(R (R Z2053 u38 38) u56 56),Z6386,(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨(R u57 Z3020 57),(R Z7791 u47 47),(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4431⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4639 u56 56) u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1067,(R (R Z5629 u56 56) u120 120),Z1067,Z1067⟩,⟨(R Z2131 u107 107),Z6512,(R Z2131 u107 107),(R Z2131 u107 107)⟩,Z3114⟩,⟨⟨(R u7 Z339 7),(R Z5056 u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5780 u56 56) u120 120),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u126 Z2380 126),(R Z6835 u68 68),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3373⟩,⟨⟨Z620,(R (R Z5300 u56 56) u120 120),Z620,Z620⟩,⟨Z1656,(R (R (R Z5870 u56 56) u120 120) u127 127),Z1656,Z1656⟩,⟨(R Z2637 u19 19),(R Z7125 u47 47),(R Z2637 u19 19),(R Z2637 u19 19)⟩,Z3689⟩,⟨⟨(R Z780 u12 12),(R (R Z5407 u90 90) u127 127),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R Z1893 u38 38),Z6180,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2863,(R Z7690 u28 28),Z2863,Z2863⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4923,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1105,Z5666,Z1105,Z1105⟩,⟨(R Z2210 u47 47),(R Z6562 u28 28),(R Z2210 u47 47),(R Z2210 u47 47)⟩,(R u126 (R u121 Z3157 121) 126)⟩,⟨⟨(R u1 Z398 1),Z5231,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1472 u30 30),(R (R Z5801 u107 107) u127 127),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2454,(R (R Z6866 u47 47) u68 68),Z2454,Z2454⟩,Z3451⟩,⟨⟨Z650,(R (R (R Z5337 u56 56) u90 90) u120 120),Z650,Z650⟩,⟨(R u98 Z1741 98),(R Z5986 u68 68),(R u98 Z1741 98),(R u98 Z1741 98)⟩,⟨Z2680,Z7263,Z2680,Z2680⟩,Z3756⟩,⟨⟨Z811,(R (R Z5518 u56 56) u120 120),Z811,Z811⟩,⟨(R u102 Z1960 102),Z6268,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u57 Z2947 57),(R Z7727 u47 47),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4199⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4970 u107 107),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1137 7),Z5693,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u76 Z2283 76),Z6652,(R u76 Z2283 76),(R u76 Z2283 76)⟩,(R u126 Z3205 126)⟩,⟨⟨(R u76 Z470 76),Z5256,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u27 Z1554 27),(R Z5822 u127 127),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2503,Z6895,Z2503,Z2503⟩,Z3550⟩,⟨⟨Z689,(R Z5361 u90 90),Z689,Z689⟩,⟨Z1787,Z6032,Z1787,Z1787⟩,⟨Z2729,Z7505,Z2729,Z2729⟩,Z3803⟩,⟨⟨Z897,Z5562,Z897,Z897⟩,⟨(R u71 Z2012 71),Z6348,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2963 121),(R Z7761 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R (R Z4303 u56 56) u90 90) u120 120)⟩⟩,⟨⟨⟨(R u7 Z317 7),(R Z5027 u107 107),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u20 Z1193 20),(R (R Z5760 u107 107) u127 127),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2330,(R Z6727 u68 68),Z2330,Z2330⟩,Z3319⟩,⟨⟨(R u76 Z584 76),(R (R Z5284 u107 107) u127 127),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5848,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2560,(R Z6982 u28 28),Z2560,Z2560⟩,Z3596⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5389 u90 90) u107 107) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1835,Z6094,Z1835,Z1835⟩,⟨Z2771,Z7537,Z2771,Z2771⟩,Z3854⟩,⟨⟨(R u20 Z989 20),Z5588,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R u102 Z2067 102),Z6395,(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R u57 Z3030 57),Z7823,(R u57 Z3030 57),(R u57 Z3030 57)⟩,Z4483⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4660,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1074,(R Z5637 u127 127),Z1074,Z1074⟩,⟨Z2159,(R Z6524 u47 47),Z2159,Z2159⟩,Z3118⟩,⟨⟨(R u7 Z343 7),(R (R Z5199 u90 90) u107 107),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u27 Z1353 27),(R (R Z5786 u56 56) u120 120),(R u27 Z1353 27),(R u27 Z1353 27)⟩,⟨(R u126 (R u102 Z2388 102) 126),(R (R Z6841 u28 28) u68 68),(R u126 (R u102 Z2388 102) 126),(R u126 (R u102 Z2388 102) 126)⟩,Z3385⟩,⟨⟨Z626,(R (R Z5307 u56 56) u120 120),Z626,Z626⟩,⟨(R u1 Z1672 1),Z5899,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2647,(R Z7167 u47 47),Z2647,Z2647⟩,Z3710⟩,⟨⟨Z788,(R Z5413 u90 90),Z788,Z788⟩,⟨(R u102 Z1898 102),Z6200,(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨(R (R Z2875 u120 120) u127 127),(R Z7695 u28 28),(R (R Z2875 u120 120) u127 127),(R (R Z2875 u120 120) u127 127)⟩,Z3883⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4931,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1115,(R Z5671 u127 127),Z1115,Z1115⟩,⟨Z2244,Z6584,Z2244,Z2244⟩,(R u62 Z3189 62)⟩,⟨⟨(R u65 Z422 65),(R Z5238 u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1496,(R (R Z5806 u107 107) u127 127),Z1496,Z1496⟩,⟨(R Z2480 u64 64),(R Z6876 u68 68),(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3458⟩,⟨⟨Z654,(R (R Z5343 u90 90) u107 107),Z654,Z654⟩,⟨(R u102 (R u98 Z1749 98) 102),(R Z5996 u68 68),(R u102 (R u98 Z1749 98) 102),(R u102 (R u98 Z1749 98) 102)⟩,⟨Z2694,(R Z7392 u47 47),Z2694,Z2694⟩,Z3763⟩,⟨⟨(R u65 Z845 65),(R (R Z5529 u56 56) u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u102 Z1966 102),Z6286,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u121 Z2951 121),(R Z7737 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4223⟩⟩,⟨⟨⟨(R Z269 u38 38),(R Z4978 u127 127),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u7 Z1149 7),(R Z5701 u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u76 Z2287 76),Z6672,(R u76 Z2287 76),(R u76 Z2287 76)⟩,(R u126 Z3209 126)⟩,⟨⟨Z484,Z5270,Z484,Z484⟩,⟨(R u27 Z1571 27),(R (R Z5829 u56 56) u120 120),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2507,Z6900,Z2507,Z2507⟩,Z3568⟩,⟨⟨Z699,(R Z5375 u90 90),Z699,Z699⟩,⟨(R (R Z1813 u67 67) u107 107),Z6046,(R (R Z1813 u67 67) u107 107),(R (R Z1813 u67 67) u107 107)⟩,⟨Z2738,Z7517,Z2738,Z2738⟩,Z3809⟩,⟨⟨(R Z913 u84 84),(R (R Z5569 u56 56) u120 120),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u71 Z2019 71),Z6359,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7765 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,Z4375⟩⟩,⟨⟨⟨(R u71 Z322 71),(R (R Z5033 u56 56) u120 120),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1229 u84 84),Z5766,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2342,(R Z6779 u68 68),Z2342,Z2342⟩,Z3326⟩,⟨⟨(R u76 (R Z593 u68 68) 76),Z5288,(R u76 (R Z593 u68 68) 76),(R u76 (R Z593 u68 68) 76)⟩,⟨Z1638,(R Z5852 u127 127),Z1638,Z1638⟩,⟨(R Z2581 u34 34),(R Z7000 u28 28),(R Z2581 u34 34),(R Z2581 u34 34)⟩,Z3616⟩,⟨⟨(R u71 Z740 71),(R (R (R Z5394 u56 56) u90 90) u120 120),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u98 Z1845 98),Z6112,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u62 Z2790 62),(R Z7549 u47 47),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3861⟩,⟨⟨Z1032,(R Z5608 u107 107),Z1032,Z1032⟩,⟨(R Z2081 u120 120),Z6460,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u57 (R u27 Z3034 27) 57),Z7828,(R u57 (R u27 Z3034 27) 57),(R u57 (R u27 Z3034 27) 57)⟩,Z4567⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4591 u107 107),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1051,(R (R Z5614 u56 56) u120 120),Z1051,Z1051⟩,⟨(R u57 Z2097 57),Z6486,(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R (R Z3093 u28 28) u64 64)⟩,⟨⟨(R u71 Z331 71),(R (R Z5044 u56 56) u120 120),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1235,Z5772,Z1235,Z1235⟩,⟨(R u62 Z2351 62),(R Z6801 u68 68),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3339⟩,⟨⟨(R u76 (R Z598 u68 68) 76),Z5293,(R u76 (R Z598 u68 68) 76),(R u76 (R Z598 u68 68) 76)⟩,⟨Z1646,(R Z5859 u127 127),Z1646,Z1646⟩,⟨(R u98 Z2596 98),Z7027,(R u98 Z2596 98),(R u98 Z2596 98)⟩,Z3644⟩,⟨⟨(R u71 Z749 71),(R (R (R Z5400 u56 56) u90 90) u120 120),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u98 Z1855 98),Z6136,(R u98 Z1855 98),(R u98 Z1855 98)⟩,⟨(R u126 (R u102 Z2815 102) 126),(R Z7561 u47 47),(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4699 u56 56) u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1082,(R (R Z5647 u56 56) u120 120),Z1082,Z1082⟩,⟨(R u98 Z2167 98),(R Z6536 u28 28),(R u98 Z2167 98),(R u98 Z2167 98)⟩,Z3124⟩,⟨⟨(R u71 Z368 71),(R Z5206 u90 90),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u76 Z1439 76),(R Z5792 u107 107),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2429,(R Z6849 u68 68),Z2429,Z2429⟩,Z3415⟩,⟨⟨Z635,(R Z5312 u127 127),Z635,Z635⟩,⟨(R u65 Z1698 65),(R Z5960 u68 68),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2666,Z7239,Z2666,Z2666⟩,Z3719⟩,⟨⟨(R u76 Z797 76),Z5509,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u102 Z1905 102),Z6236,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u57 Z2940 57),Z7703,(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4067⟩⟩,⟨⟨⟨Z194,(R (R Z4943 u90 90) u107 107),Z194,Z194⟩,⟨Z1124,(R (R Z5684 u56 56) u120 120),Z1124,Z1124⟩,⟨Z2253,Z6600,Z2253,Z2253⟩,(R u126 Z3198 126)⟩,⟨⟨(R u65 Z431 65),(R (R Z5244 u56 56) u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u126 Z1535 126),(R (R (R Z5814 u56 56) u107 107) u120 120),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2490,Z6886,Z2490,Z2490⟩,Z3512⟩,⟨⟨(R Z677 u30 30),(R (R (R Z5349 u56 56) u90 90) u120 120),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R u98 Z1754 98),(R Z6016 u68 68),(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z7449 u28 28),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,Z3782⟩,⟨⟨(R u65 Z854 65),Z5547,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1984 7),Z6308,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2956 121),(R Z7750 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4263 u90 90)⟩⟩,⟨⟨⟨(R u102 Z289 102),Z5015,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u83 (R u71 Z1167 71) 83),(R Z5707 u127 127),(R u83 (R u71 Z1167 71) 83),(R u83 (R u71 Z1167 71) 83)⟩,⟨Z2313,Z6694,Z2313,Z2313⟩,(R (R Z3235 u47 47) u64 64)⟩,⟨⟨(R (R (R Z545 u67 67) u91 91) u107 107),(R Z5276 u127 127),(R (R (R Z545 u67 67) u91 91) u107 107),(R (R (R Z545 u67 67) u91 91) u107 107)⟩,⟨(R (R Z1602 u91 91) u127 127),(R (R (R Z5836 u56 56) u120 120) u127 127),(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨(R u121 Z2535 121),(R Z6929 u47 47),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3575⟩,⟨⟨Z704,(R (R Z5381 u90 90) u127 127),Z704,Z704⟩,⟨Z1818,Z6060,Z1818,Z1818⟩,⟨Z2758,(R Z7527 u28 28),Z2758,Z2758⟩,Z3830⟩,⟨⟨(R (R u83 (R Z966 u67 67) 83) u84 84),(R Z5580 u127 127),(R (R u83 (R Z966 u67 67) 83) u84 84),(R (R u83 (R Z966 u67 67) 83) u84 84)⟩,⟨Z2035,Z6380,Z2035,Z2035⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7780,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,Z4399⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4627,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1058,(R Z5619 u107 107),Z1058,Z1058⟩,⟨(R u121 Z2119 121),Z6506,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3103⟩,⟨⟨(R u7 Z335 7),(R Z5053 u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1279 121),(R (R Z5776 u56 56) u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u62 Z2364 62),(R (R Z6829 u28 28) u68 68),(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3353⟩,⟨⟨Z609,(R Z5297 u127 127),Z609,Z609⟩,⟨Z1653,(R (R Z5866 u56 56) u120 120),Z1653,Z1653⟩,⟨Z2619,Z7093,Z2619,Z2619⟩,Z3663⟩,⟨⟨Z773,(R Z5404 u90 90),Z773,Z773⟩,⟨(R Z1869 u68 68),(R Z6160 u47 47),(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨Z2836,(R Z7648 u28 28),Z2836,Z2836⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4727 u56 56) u120 120) u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1101 u30 30),(R Z5652 u127 127),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2198,(R Z6554 u28 28),Z2198,Z2198⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨Z387,Z5227,Z387,Z387⟩,⟨(R Z1469 u30 30),(R Z5796 u107 107),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2451 u127 127),(R Z6854 u68 68),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3427⟩,⟨⟨Z646,(R Z5333 u90 90),Z646,Z646⟩,⟨(R u65 Z1704 65),(R Z5974 u68 68),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2674,(R Z7255 u28 28),Z2674,Z2674⟩,Z3737⟩,⟨⟨(R u76 Z802 76),Z5515,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u102 (R u98 Z1951 98) 102),Z6252,(R u102 (R u98 Z1951 98) 102),(R u102 (R u98 Z1951 98) 102)⟩,⟨(R u57 Z2944 57),Z7723,(R u57 Z2944 57),(R u57 Z2944 57)⟩,(R (R Z4111 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4949 u56 56) u90 90) u120 120),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1128,(R (R Z5690 u56 56) u120 120),Z1128,Z1128⟩,⟨Z2280,(R Z6644 u47 47),Z2280,Z2280⟩,(R u126 Z3202 126)⟩,⟨⟨Z459,Z5251,Z459,Z459⟩,⟨(R u126 Z1546 126),Z5819,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2500,(R Z6891 u28 28),Z2500,Z2500⟩,Z3528⟩,⟨⟨Z683,(R Z5356 u90 90),Z683,Z683⟩,⟨(R u98 Z1762 98),(R Z6024 u68 68),(R u98 Z1762 98),(R u98 Z1762 98)⟩,⟨Z2722,(R Z7483 u47 47),Z2722,Z2722⟩,Z3789⟩,⟨⟨(R u20 Z877 20),(R Z5553 u107 107),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R u7 Z1996 7),Z6328,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2960 121),(R Z7755 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4283 u90 90)⟩⟩,⟨⟨⟨Z294,(R Z5021 u107 107),Z294,Z294⟩,⟨(R u83 (R u71 Z1174 71) 83),(R Z5757 u107 107),(R u83 (R u71 Z1174 71) 83),(R u83 (R u71 Z1174 71) 83)⟩,⟨Z2320,Z6710,Z2320,Z2320⟩,(R u126 Z3306 126)⟩,⟨⟨(R u76 Z578 76),(R Z5281 u107 107),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1606,(R Z5842 u127 127),Z1606,Z1606⟩,⟨(R u121 Z2548 121),(R Z6972 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3593⟩,⟨⟨(R u7 Z713 7),(R (R Z5386 u90 90) u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1826,Z6084,Z1826,Z1826⟩,⟨Z2767,Z7532,Z2767,Z2767⟩,Z3839⟩,⟨⟨(R u20 Z982 20),(R (R Z5584 u56 56) u120 120),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R Z2055 u56 56),(R Z6390 u47 47),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z3021 57),Z7792,(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z4439⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4644,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1070,(R Z5631 u127 127),Z1070,Z1070⟩,⟨Z2136,Z6514,Z2136,Z2136⟩,Z3115⟩,⟨⟨(R u7 Z340 7),(R Z5195 u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5783 u56 56) u120 120),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u126 (R u102 Z2382 102) 126),(R (R Z6836 u47 47) u68 68),(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,Z3375⟩,⟨⟨Z621,Z5301,Z621,Z621⟩,⟨Z1657,(R Z5871 u127 127),Z1657,Z1657⟩,⟨Z2642,(R Z7135 u28 28),Z2642,Z2642⟩,Z3690⟩,⟨⟨(R Z783 u12 12),(R (R (R Z5409 u56 56) u90 90) u120 120),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R Z1894 u38 38),Z6188,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2864,(R Z7692 u28 28),Z2864,Z2864⟩,Z3880⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z4924,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z1106,Z5668,Z1106,Z1106⟩,⟨(R Z2212 u47 47),(R Z6563 u28 28),(R Z2212 u47 47),(R Z2212 u47 47)⟩,(R u62 Z3181 62)⟩,⟨⟨(R u65 Z415 65),(R (R Z5232 u56 56) u120 120),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1487,(R Z5803 u107 107),Z1487,Z1487⟩,⟨Z2472,(R Z6867 u68 68),Z2472,Z2472⟩,Z3452⟩,⟨⟨Z651,(R Z5338 u90 90),Z651,Z651⟩,⟨(R u102 (R u98 Z1743 98) 102),(R Z5988 u68 68),(R u102 (R u98 Z1743 98) 102),(R u102 (R u98 Z1743 98) 102)⟩,⟨(R u20 Z2681 20),(R Z7367 u47 47),(R u20 Z2681 20),(R u20 Z2681 20)⟩,Z3759⟩,⟨⟨(R u1 Z817 1),Z5519,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u102 (R u98 Z1961 98) 102),Z6272,(R u102 (R u98 Z1961 98) 102),(R u102 (R u98 Z1961 98) 102)⟩,⟨(R u57 Z2948 57),Z7728,(R u57 Z2948 57),(R u57 Z2948 57)⟩,Z4203⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4973,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1139 7),(R (R Z5695 u56 56) u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u76 Z2284 76),Z6656,(R u76 Z2284 76),(R u76 Z2284 76)⟩,(R u126 Z3206 126)⟩,⟨⟨(R u76 Z477 76),(R Z5257 u127 127),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1557,Z5824,Z1557,Z1557⟩,⟨Z2504,Z6896,Z2504,Z2504⟩,Z3563⟩,⟨⟨Z692,(R (R Z5362 u90 90) u127 127),Z692,Z692⟩,⟨Z1788,Z6036,Z1788,Z1788⟩,⟨Z2731,(R Z7512 u28 28),Z2731,Z2731⟩,Z3805⟩,⟨⟨Z909,(R (R Z5563 u56 56) u120 120),Z909,Z909⟩,⟨(R u71 Z2013 71),Z6354,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2964 121),(R Z7762 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R (R (R Z4304 u56 56) u90 90) u120 120)⟩⟩,⟨⟨⟨(R u71 Z318 71),(R (R Z5028 u107 107) u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1206 u56 56),Z5762,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2334,(R (R Z6738 u28 28) u68 68),Z2334,Z2334⟩,Z3320⟩,⟨⟨(R u76 Z585 76),Z5285,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5849 u127 127),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2561,(R Z6992 u28 28),Z2561,Z2561⟩,Z3613⟩,⟨⟨(R u71 Z733 71),(R Z5390 u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1836,Z6100,Z1836,Z1836⟩,⟨Z2772,Z7546,Z2772,Z2772⟩,Z3858⟩,⟨⟨(R (R u20 (R Z992 u19 19) 20) u28 28),(R Z5589 u107 107),(R (R u20 (R Z992 u19 19) 20) u28 28),(R (R u20 (R Z992 u19 19) 20) u28 28)⟩,⟨(R u102 Z2069 102),Z6450,(R u102 Z2069 102),(R u102 Z2069 102)⟩,⟨(R u57 (R u27 Z3031 27) 57),(R Z7824 u47 47),(R u57 (R u27 Z3031 27) 57),(R u57 (R u27 Z3031 27) 57)⟩,(R (R Z4504 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4663 u56 56) u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1075,(R (R Z5640 u56 56) u120 120),Z1075,Z1075⟩,⟨(R Z2160 u34 34),Z6526,(R Z2160 u34 34),(R Z2160 u34 34)⟩,Z3119⟩,⟨⟨(R u7 Z344 7),(R Z5200 u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u27 Z1360 27),(R (R (R Z5787 u56 56) u120 120) u127 127),(R u27 Z1360 27),(R u27 Z1360 27)⟩,⟨(R u126 Z2390 126),(R (R Z6843 u28 28) u68 68),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3386⟩,⟨⟨Z628,Z5308,Z628,Z628⟩,⟨(R u98 (R u65 Z1689 65) 98),Z5930,(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨(R u83 Z2648 83),(R Z7205 u28 28),(R u83 Z2648 83),(R u83 Z2648 83)⟩,Z3713⟩,⟨⟨(R u76 Z790 76),(R (R Z5414 u90 90) u127 127),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u102 Z1899 102),Z6208,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z7696 u28 28),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,Z3884⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4933,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1116,(R Z5674 u107 107),Z1116,Z1116⟩,⟨Z2245,Z6588,Z2245,Z2245⟩,(R u62 Z3191 62)⟩,⟨⟨(R u65 Z424 65),Z5239,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1497,(R (R (R Z5808 u56 56) u107 107) u120 120),Z1497,Z1497⟩,⟨Z2482,(R (R Z6878 u47 47) u68 68),Z2482,Z2482⟩,Z3469⟩,⟨⟨Z657,(R Z5344 u90 90),Z657,Z657⟩,⟨(R u102 (R u98 Z1750 98) 102),(R Z6004 u68 68),(R u102 (R u98 Z1750 98) 102),(R u102 (R u98 Z1750 98) 102)⟩,⟨Z2695,(R Z7401 u28 28),Z2695,Z2695⟩,Z3775⟩,⟨⟨(R u65 Z847 65),(R Z5531 u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u102 (R u98 Z1969 98) 102),Z6292,(R u102 (R u98 Z1969 98) 102),(R u102 (R u98 Z1969 98) 102)⟩,⟨(R u121 Z2952 121),(R (R Z7738 u28 28) u47 47),(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4227⟩⟩,⟨⟨⟨(R Z270 u38 38),(R (R Z4988 u56 56) u120 120),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u71 Z1158 71),(R (R Z5702 u56 56) u120 120),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u76 Z2288 76),(R Z6680 u47 47),(R u76 Z2288 76),(R u76 Z2288 76)⟩,(R u126 Z3210 126)⟩,⟨⟨(R Z491 u90 90),Z5271,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u27 Z1572 27),(R (R Z5832 u56 56) u120 120),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u57 Z2509 57),Z6920,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3569⟩,⟨⟨Z700,(R Z5376 u90 90),Z700,Z700⟩,⟨(R Z1814 u67 67),Z6048,(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨Z2740,Z7518,Z2740,Z2740⟩,Z3810⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5571 u127 127),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u71 Z2021 71),(R Z6362 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R Z7766 u28 28) u47 47),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,Z4383⟩⟩,⟨⟨⟨(R u71 Z324 71),Z5036,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5767 u127 127),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2344,(R Z6795 u68 68),Z2344,Z2344⟩,Z3328⟩,⟨⟨(R u76 (R Z594 u68 68) 76),(R (R Z5289 u56 56) u120 120),(R u76 (R Z594 u68 68) 76),(R u76 (R Z594 u68 68) 76)⟩,⟨Z1639,(R (R Z5854 u56 56) u120 120),Z1639,Z1639⟩,⟨Z2582,(R Z7006 u47 47),Z2582,Z2582⟩,Z3617⟩,⟨⟨(R u71 Z742 71),(R Z5395 u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u98 Z1846 98),Z6114,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R (R Z2795 u38 38) u56 56),Z7550,(R (R Z2795 u38 38) u56 56),(R (R Z2795 u38 38) u56 56)⟩,Z3862⟩,⟨⟨Z1044,Z5609,Z1044,Z1044⟩,⟨Z2083,Z6468,Z2083,Z2083⟩,⟨(R u121 Z3046 121),(R Z7830 u47 47),(R u121 Z3046 121),(R u121 Z3046 121)⟩,Z4576⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31822 ok31822)
