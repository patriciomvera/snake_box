import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s38949 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473791) (lf 882780298453483528) (lf 57349)) (node (lf 15235063971) (lf 136348502573176) (lf 855777398829170726) (lf 15235063971)) (node (lf 44535120453641) (lf 8412535051706494795828) (lf 44535120453641) (lf 44535120453641)) (node (lf 132507192090799) (lf 117656200675414) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 9740205143286557491204) (lf 94562295316491) (lf 909828289194442764) (lf 9740205143286557491204)) (node (lf 58827831877675) (lf 981894675969933336) (lf 999906881764573252) (lf 58827831877675)) (node (lf 12396716473473078771728) (lf 1116992771199549494) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 17249018103) (lf 9150666053121420951658) (lf 17249018103) (lf 17249018103))) (node (node (lf 10805715081) (lf 119852807700491) (lf 6493992586751244533782) (lf 10805715081)) (node (lf 11879702701) (lf 819740902544556060) (lf 11879702701) (lf 11879702701)) (node (lf 794653) (lf 109957605818426) (lf 794653) (lf 794653)) (node (lf 3408153) (lf 1130500274633703462) (lf 3408153) (lf 3408153))) (node (node (lf 120407060603027) (lf 1035945568885194763) (lf 936833390257684506) (lf 120407060603027)) (node (lf 172627285327898) (lf 7379517379178834346028) (lf 172627285327898) (lf 172627285327898)) (node (lf 131407143526567) (lf 131948912312384) (lf 131407143526567) (lf 131407143526567)) (node (lf 3293511) (lf 5682272789415183171592) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1335429) (lf 4295163915) (lf 6124985642184786214924) (lf 1335429)) (node (lf 10773348927599370608644) (lf 900814488306286616) (lf 1071961176059789350) (lf 10773348927599370608644)) (node (lf 12175328519692063694858) (lf 1053941275965259828) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 141303419363537) (lf 1053962166686449754) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 80999653353768227677749252) (lf 819754097556504628) (lf 7453160227091591118868) (lf 80999653353768227677749252)) (node (lf 26941055131661) (lf 119853210615832) (lf 114361960628294) (lf 26941055131661)) (node (lf 1728707) (lf 8486403093894271664182) (lf 1728707) (lf 1728707)) (node (lf 210015244632158) (lf 1130517864806744072) (lf 210015244632158) (lf 210015244632158))) (node (node (lf 10403094675) (lf 8456192011) (lf 999900282413105174) (lf 10403094675)) (node (lf 12282388627) (lf 1035913683047809052) (lf 12282388627) (lf 12282388627)) (node (lf 122610245099727) (lf 1080983764853276730) (lf 122610245099727) (lf 122610245099727)) (node (lf 3260711) (lf 1130534359763107882) (lf 3260711) (lf 3260711))) (node (node (lf 1946329101) (lf 1117012563684425818) (lf 855777398426517536) (lf 1946329101)) (node (lf 5033730115) (lf 900814488306450476) (lf 5033730115) (lf 5033730115)) (node (lf 8121000009) (lf 131949851967552) (lf 8121000009) (lf 8121000009)) (node (lf 3490135) (lf 693629114103578632) (lf 3490135) (lf 3490135)))) (node (node (node (lf 4630585349) (lf 128651921014808) (lf 6125012663782550487052) (lf 4630585349)) (node (lf 56628540203047) (lf 1080962874132037656) (lf 1071957877793341482) (lf 56628540203047)) (node (lf 15906463885) (lf 981883681256456244) (lf 15906463885) (lf 15906463885)) (node (lf 1666396739890462770) (lf 1117012562812010586) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 385041) (lf 1116991672963498036) (lf 828753600833699860) (lf 385041)) (node (lf 6936768500368374268044) (lf 125352782102552) (lf 1071978764487606342) (lf 6936768500368374268044)) (node (lf 12618104422856248672278) (lf 9150566945342316298294) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3449251) (lf 138001461182484) (lf 3449251) (lf 3449251))) (node (node (lf 10537312403) (lf 131948912050183) (lf 855771900465643546) (lf 10537312403)) (node (lf 846777897163571348) (lf 8486466129995403804700) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 7181459491) (lf 126452293746746) (lf 7181459491) (lf 7181459491)) (node (lf 3326257) (lf 138002266832970) (lf 3326257) (lf 3326257))) (node (node (lf 2214846491) (lf 136347495694347) (lf 999903581619077152) (lf 2214846491)) (node (lf 125907571876035) (lf 963864884700430380) (lf 125907571876035) (lf 125907571876035)) (node (lf 131407411765419) (lf 1026930672914923592) (lf 131407411765419) (lf 131407411765419)) (node (lf 3539301) (lf 6272640657369000624136) (lf 3539301) (lf 3539301)))) (node (node (node (lf 13221798021) (lf 900805696709787676) (lf 855774098549407756) (lf 13221798021)) (node (lf 12416589991) (lf 125351036928024) (lf 999903582692818992) (lf 12416589991)) (node (lf 6375989323) (lf 8855473082258443518004) (lf 6375989323) (lf 6375989323)) (node (lf 8121147447) (lf 8634112179761805312100) (lf 8121147447) (lf 8121147447))) (node (node (lf 927837190414745734) (lf 1035927979182309430) (lf 936830091722801172) (lf 927837190414745734)) (node (lf 16040468655) (lf 810733701276532764) (lf 16040468655) (lf 16040468655)) (node (lf 6376087579) (lf 8855491097756464660534) (lf 6376087579) (lf 6376087579)) (node (lf 3162383) (lf 137999044624410) (lf 3162383) (lf 3162383))) (node (node (lf 100065692762246) (lf 109960223260744) (lf 8191120065332397817882) (lf 100065692762246)) (node (lf 135802505322663) (lf 8634103132980131954716) (lf 135802505322663) (lf 135802505322663)) (node (lf 125909316706469) (lf 117654187327552) (lf 125909316706469) (lf 125909316706469)) (node (lf 3473723) (lf 5534653800828964536328) (lf 3473723) (lf 3473723))) (node (node (lf 87045020344130017658339344) (lf 1080990361923141643) (lf 765702101304426532) (lf 87045020344130017658339344)) (node (lf 56630151028807) (lf 8855464070661142249516) (lf 56630151028807) (lf 56630151028807)) (node (lf 1941677) (lf 9150639012831959007304) (lf 1941677) (lf 1941677)) (node (lf 3506547) (lf 7231916385199915925512) (lf 3506547) (lf 3506547))))) (node (node (node (node (lf 548869) (lf 85763786211339) (lf 909801896486158344) (lf 548869)) (node (lf 12013887651) (lf 900805692213133336) (lf 828759099599880230) (lf 12013887651)) (node (lf 4899512329) (lf 900818886352912436) (lf 4899512329) (lf 4899512329)) (node (lf 131407411994799) (lf 9150611998930776129622) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 13490069641) (lf 981879282806915083) (lf 909831587729326092) (lf 13490069641)) (node (lf 90068884478223274941366282) (lf 1053952271081603096) (lf 122058139484230) (lf 90068884478223274941366282)) (node (lf 16174948559) (lf 981884780365217846) (lf 16174948559) (lf 16174948559)) (node (lf 2056427) (lf 1130485978969063432) (lf 2056427) (lf 2056427))) (node (node (lf 14027071633) (lf 9328918586) (lf 747680006213517334) (lf 14027071633)) (node (lf 16174686381) (lf 981870486714007580) (lf 16174686381) (lf 16174686381)) (node (lf 69825498701915) (lf 1080973869248479290) (lf 69825498701915) (lf 69825498701915)) (node (lf 3195163) (lf 1130514568285077542) (lf 3195163) (lf 3195163))) (node (node (lf 981870491076804746) (lf 117656804900950) (lf 8781650062872800903194) (lf 981870491076804746)) (node (lf 12684992669) (lf 8412535047308448284716) (lf 12684992669) (lf 12684992669)) (node (lf 130857387704486) (lf 1053967664244621376) (lf 130857387704486) (lf 130857387704486)) (node (lf 3195211) (lf 828744803935240200) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1335431) (lf 109955994812427) (lf 855765302456254476) (lf 1335431)) (node (lf 125905692565667) (lf 1035922479140667416) (lf 999890383050162214) (lf 125905692565667)) (node (lf 15772278987) (lf 8412616116499787612212) (lf 15772278987) (lf 15772278987)) (node (lf 141303419117745) (lf 8634103167064992415834) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 9887652997285959254020) (lf 900818890580885556) (lf 828747003763834900) (lf 9887652997285959254020)) (node (lf 1351106279510458380) (lf 1080983764853276696) (lf 999910180702109770) (lf 1351106279510458380)) (node (lf 14430134419) (lf 8043744286519220420662) (lf 14430134419) (lf 14430134419)) (node (lf 3187075) (lf 1130488178260787212) (lf 3187075) (lf 3187075))) (node (node (lf 12013723795) (lf 117656804573248) (lf 936853186164686870) (lf 12013723795)) (node (lf 169328347856916) (lf 85770363207708) (lf 169328347856916) (lf 169328347856916)) (node (lf 14967029966) (lf 126450683084858) (lf 14967029966) (lf 14967029966)) (node (lf 3195179) (lf 138000521019440) (lf 3195179) (lf 3195179))) (node (node (lf 86322065875085) (lf 125353386082400) (lf 828759099197227040) (lf 86322065875085)) (node (lf 13624713411) (lf 1053936877918748716) (lf 13624713411) (lf 13624713411)) (node (lf 1925227) (lf 8412679177889687191624) (lf 1925227) (lf 1925227)) (node (lf 3211615) (lf 828750301493461000) (lf 3211615) (lf 3211615)))) (node (node (node (lf 2483200005) (lf 136348502523928) (lf 855768600991186956) (lf 2483200005)) (node (lf 10847144912193109417990) (lf 900819985864507416) (lf 1071961176328224810) (lf 10847144912193109417990)) (node (lf 15906414733) (lf 9150566944242804670516) (lf 15906414733) (lf 15906414733)) (node (lf 2023603) (lf 1117018059967332448) (lf 2023603) (lf 2023603))) (node (node (lf 647199) (lf 100064886734902) (lf 855780696156143636) (lf 647199)) (node (lf 8707709974640019669132) (lf 1080992560946429976) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16577716439) (lf 1053942375477149750) (lf 16577716439) (lf 16577716439)) (node (lf 3178761) (lf 1130496975025029142) (lf 3178761) (lf 3178761))) (node (node (lf 12147925125) (lf 136347495432203) (lf 855774099488931866) (lf 12147925125)) (node (lf 1499191) (lf 8412697168098940895260) (lf 1499191) (lf 1499191)) (node (lf 15369789603) (lf 131949851967546) (lf 15369789603) (lf 15369789603)) (node (lf 3473717) (lf 1130517868833275972) (lf 3473717) (lf 3473717))) (node (node (lf 6375596059) (lf 9329164384) (lf 909815090625691680) (lf 6375596059)) (node (lf 1646789) (lf 9150548925446248644652) (lf 1646789) (lf 1646789)) (node (lf 9224444023324234301610) (lf 1117002666804510792) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3391851) (lf 747672309632122888) (lf 3391851) (lf 3391851)))) (node (node (node (lf 188423) (lf 85771235885084) (lf 828753600296828940) (lf 188423)) (node (lf 11879620745) (lf 136347495383064) (lf 8781560002974881234992) (lf 11879620745)) (node (lf 7449862223) (lf 9150639001836842729524) (lf 7449862223) (lf 7449862223)) (node (lf 7986798679) (lf 8855491123045232099428) (lf 7986798679) (lf 7986798679))) (node (node (lf 3288473613) (lf 1116992772475125814) (lf 8781559987581718446100) (lf 3288473613)) (node (lf 12819226791) (lf 9150395794262824747036) (lf 12819226791) (lf 12819226791)) (node (lf 50033349713947) (lf 1116992771602710582) (lf 50033349713947) (lf 50033349713947)) (node (lf 3293455) (lf 1130496975696117792) (lf 3293455) (lf 3293455))) (node (node (lf 18143619768341) (lf 1035937874518523976) (lf 7674638252865355120666) (lf 18143619768341)) (node (lf 9076653869361651925142) (lf 8855473069064303984668) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1062975421309026468) (lf 1080981565829988416) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3408193) (lf 828739306377019400) (lf 3408193) (lf 3408193))) (node (node (lf 10805805200) (lf 1117019160754192486) (lf 7453277329477995986980) (lf 10805805200)) (node (lf 56630687883331) (lf 8855473077860397006892) (lf 56630687883331) (lf 56630687883331)) (node (lf 69826572574823) (lf 1117002667207360584) (lf 69826572574823) (lf 69826572574823)) (node (lf 3408249) (lf 882806691161735176) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 548875) (lf 98965106622488) (lf 7674755336560062316552) (lf 548875)) (node (lf 29140078338083) (lf 1026906483658555416) (lf 101166210400294) (lf 29140078338083)) (node (lf 114912455598217) (lf 1116991671687921716) (lf 114912455598217) (lf 114912455598217)) (node (lf 1080995317913600174) (lf 1035945570495938646) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 221195) (lf 1035922481624170540) (lf 7453367388276404027404) (lf 221195)) (node (lf 129204361715875) (lf 981902372551442456) (lf 1071967774337515594) (lf 129204361715875)) (node (lf 1080978823360086160) (lf 1053942375476887606) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 2056381) (lf 1130494775062216712) (lf 2056381) (lf 2056381))) (node (node (lf 1543675923) (lf 128649974464519) (lf 7453250300183650320406) (lf 1543675923)) (node (lf 3691421747) (lf 1080949679992553500) (lf 3691421747) (lf 3691421747)) (node (lf 69825498701855) (lf 117654187327546) (lf 69825498701855) (lf 69825498701855)) (node (lf 3244321) (lf 1130500274902138922) (lf 3244321) (lf 3244321))) (node (node (lf 18143888236557) (lf 1026940568519524359) (lf 6494001599448057430048) (lf 18143888236557)) (node (lf 1564846) (lf 819749698637578284) (lf 1564846) (lf 1564846)) (node (lf 7584145509) (lf 1053968763756265536) (lf 7584145509) (lf 7584145509)) (node (lf 3178833) (lf 7453160220494521352200) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1597579) (lf 119855827861528) (lf 7674512144379207122956) (lf 1597579)) (node (lf 12148056197) (lf 98959939239960) (lf 8781650069469870669862) (lf 12148056197)) (node (lf 129206509461699) (lf 900818889976905780) (lf 129206509461699) (lf 129206509461699)) (node (lf 9445818464107209818288) (lf 8634112174264247173210) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 95118293049477) (lf 981883684142137396) (lf 6125039689778361270292) (lf 95118293049477)) (node (lf 103915728511147) (lf 126450683084824) (lf 909834881834991684) (lf 103915728511147)) (node (lf 1728661) (lf 8634040096878999814198) (lf 1728661) (lf 1728661)) (node (lf 3252619) (lf 1130500272888872972) (lf 3252619) (lf 3252619))) (node (node (lf 7748434236364146507923) (lf 119852807749643) (lf 909809593067552790) (lf 7748434236364146507923)) (node (lf 101716973740181) (lf 8412616103305648078876) (lf 101716973740181) (lf 101716973740181)) (node (lf 53332689952801) (lf 1035953265466703930) (lf 53332689952801) (lf 53332689952801)) (node (lf 3375405) (lf 1130534360165761072) (lf 3375405) (lf 3375405))) (node (node (lf 103914654638229) (lf 126450683084811) (lf 882806692772347936) (lf 103914654638229)) (node (lf 15235375299) (lf 7896107278036934131756) (lf 15235375299) (lf 15235375299)) (node (lf 1630363545429098538) (lf 9150548940839411433544) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3375457) (lf 7453205256490795139080) (lf 3375457) (lf 3375457)))) (node (node (node (lf 10000343173) (lf 9329164312) (lf 8191048000041778364428) (lf 10000343173)) (node (lf 12282355879) (lf 1026920777309929496) (lf 7674755355251759988778) (lf 12282355879)) (node (lf 129755929673868) (lf 1053941275965521972) (lf 129755929673868) (lf 129755929673868)) (node (lf 1859795) (lf 1117019159478976608) (lf 1859795) (lf 1859795))) (node (node (lf 1187975) (lf 963870384875814966) (lf 101165002440724) (lf 1187975)) (node (lf 3288719399) (lf 131949851967512) (lf 3288719399) (lf 3288719399)) (node (lf 1761481) (lf 8486529194683838267446) (lf 1761481) (lf 1761481)) (node (lf 3293449) (lf 1130517865746268182) (lf 3293449) (lf 3293449))) (node (node (lf 30238650343447) (lf 9329164352) (lf 855775199000576026) (lf 30238650343447)) (node (lf 1396180759362289686) (lf 981870489130188828) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 15772442819) (lf 109957605818432) (lf 15772442819) (lf 15772442819)) (node (lf 3408183) (lf 138003608223814) (lf 3408183) (lf 3408183))) (node (node (lf 35736342749209) (lf 1117018059967332359) (lf 7674755349754201849888) (lf 35736342749209)) (node (lf 13490495621) (lf 9150566939844758159404) (lf 13490495621) (lf 13490495621)) (node (lf 15906726117) (lf 8855464086054305038408) (lf 15906726117) (lf 15906726117)) (node (lf 3244399) (lf 6494019600652427411464) (lf 3244399) (lf 3244399)))) (node (node (node (lf 1237127) (lf 1080949681804935196) (lf 855777397084340236) (lf 1237127)) (node (lf 101166882275492) (lf 119852807749656) (lf 12752191558) (lf 101166882275492)) (node (lf 14966972619) (lf 1116991672091082804) (lf 14966972619) (lf 14966972619)) (node (lf 16712130775) (lf 1080989263351119972) (lf 16712130775) (lf 16712130775))) (node (node (lf 5435957257) (lf 4295442443) (lf 7453178242589612261398) (lf 5435957257)) (node (lf 1450033) (lf 7379517370382741323804) (lf 1450033) (lf 1450033)) (node (lf 120410684874907) (lf 6442975290) (lf 120410684874907) (lf 120410684874907)) (node (lf 3227925) (lf 1130534359092019232) (lf 3227925) (lf 3227925))) (node (node (lf 1261025489527685140) (lf 109960223506504) (lf 909828290133966874) (lf 1261025489527685140)) (node (lf 12416639157) (lf 9150666010240467468316) (lf 12416639157) (lf 12416639157)) (node (lf 6913024071) (lf 1026940568519524416) (lf 6913024071) (lf 6913024071)) (node (lf 3547567) (lf 5534689829625983565832) (lf 3547567) (lf 3547567))) (node (node (lf 1319056) (lf 1117021358502264843) (lf 104464611065892) (lf 1319056)) (node (lf 98531217821732469624815622) (lf 9150638997438796218412) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 69826438324303) (lf 8855419057754612645974) (lf 69826438324303) (lf 69826438324303)) (node (lf 3539321) (lf 999900281473581064) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 77978150488493595035746308) (lf 9060171800) (lf 5534689831825006821388) (lf 77978150488493595035746308)) (node (lf 55528894275589) (lf 1116978477548142616) (lf 1071957877524906022) (lf 55528894275589)) (node (lf 1663051) (lf 981883680853590068) (lf 1663051) (lf 1663051)) (node (lf 7584211025) (lf 1080981566769725526) (lf 7584211025) (lf 7584211025))) (node (node (lf 1269899) (lf 1116987274916986924) (lf 5682272796012252938260) (lf 1269899)) (node (lf 1053936882281627786) (lf 1053959967663112216) (lf 909834889619652676) (lf 1053936882281627786)) (node (lf 5839151123) (lf 7896107283534492270646) (lf 5839151123) (lf 5839151123)) (node (lf 140754267504828) (lf 138001461084168) (lf 140754267504828) (lf 140754267504828))) (node (node (lf 1812127763) (lf 131950724382778) (lf 882806692101259286) (lf 1812127763)) (node (lf 12282405043) (lf 963856087936139292) (lf 12282405043) (lf 12282405043)) (node (lf 69825364418639) (lf 117656200593466) (lf 69825364418639) (lf 69825364418639)) (node (lf 3227941) (lf 138000118366250) (lf 3227941) (lf 3227941))) (node (node (lf 1946378253) (lf 1035947770391609434) (lf 7453232291282698944544) (lf 1946378253)) (node (lf 21475368992) (lf 1053936877918699564) (lf 21475368992) (lf 21475368992)) (node (lf 7584145481) (lf 1080992560946430016) (lf 7584145481) (lf 7584145481)) (node (lf 3293521) (lf 6125012661583527231496) (lf 3293521) (lf 3293521)))) (node (node (node (lf 7158066364012550996100) (lf 9328918552) (lf 6493929530858903093260) (lf 7158066364012550996100)) (node (lf 8412526040113556504708) (lf 98962489376792) (lf 8781442906086034505770) (lf 8412526040113556504708)) (node (lf 15906513099) (lf 8486466143189543338036) (lf 15906513099) (lf 15906513099)) (node (lf 974899) (lf 8855491117547673960538) (lf 974899) (lf 974899))) (node (node (lf 6346382602072256233604) (lf 1026919677798285323) (lf 720657308937617428) (lf 6346382602072256233604)) (node (lf 103915460059277) (lf 8456503320) (lf 7674755369545411149892) (lf 103915460059277)) (node (lf 1761367) (lf 981884780768084022) (lf 1761367) (lf 1761367)) (node (lf 3318163) (lf 1130525561656688652) (lf 3318163) (lf 3318163))) (node (node (lf 83417800140907063963435012) (lf 126452897726528) (lf 7674755344256643710998) (lf 83417800140907063963435012)) (node (lf 103916265447573) (lf 900805695837372444) (lf 103916265447573) (lf 103916265447573)) (node (lf 6913040483) (lf 125352782102586) (lf 6913040483) (lf 6913040483)) (node (lf 3178801) (lf 138003608961118) (lf 3178801) (lf 3178801))) (node (node (lf 846764701413228692) (lf 131948912312331) (lf 999900283084193824) (lf 846764701413228692)) (node (lf 11953940559313576148996) (lf 8633977040986658373676) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 131407546245323) (lf 8486484168583169130568) (lf 131407546245323) (lf 131407546245323)) (node (lf 3539297) (lf 6493992579054663139336) (lf 3539297) (lf 3539297)))) (node (node (node (lf 11074117765) (lf 85770967187484) (lf 828750301761896460) (lf 11074117765)) (node (lf 8486322024707295297670) (lf 109955995090968) (lf 909828291610361904) (lf 8486322024707295297670)) (node (lf 5436465223) (lf 8486529193584326639668) (lf 5436465223) (lf 5436465223)) (node (lf 2023543) (lf 128651317035104) (lf 2023543) (lf 2023543))) (node (node (lf 1695883) (lf 981884783653765174) (lf 909831588266197012) (lf 1695883)) (node (lf 7449468967) (lf 9150359765465805717532) (lf 7449468967) (lf 7449468967)) (node (lf 16644751560) (lf 1026920779055136822) (lf 16644751560) (lf 16644751560)) (node (lf 3244301) (lf 1130494776270176282) (lf 3244301) (lf 3244301))) (node (node (lf 84022336846697872777953286) (lf 963880280748900424) (lf 855777398023864346) (lf 84022336846697872777953286)) (node (lf 105015777091735) (lf 1080949679992864796) (lf 105015777091735) (lf 105015777091735)) (node (lf 6778806341) (lf 1080973869248479296) (lf 6778806341) (lf 6778806341)) (node (lf 3522871) (lf 1130534361910591562) (lf 3522871) (lf 3522871))) (node (node (lf 53330676293661) (lf 125352782102539) (lf 855775199671664676) (lf 53330676293661)) (node (lf 15369543813) (lf 1080958476085887020) (lf 15369543813) (lf 15369543813)) (node (lf 1974509) (lf 8855473093253559795784) (lf 1974509) (lf 1974509)) (node (lf 3482023) (lf 7453250292487068925960) (lf 3482023) (lf 3482023)))) (node (node (node (lf 40133852274697) (lf 819749693805658123) (lf 855780695619272716) (lf 40133852274697)) (node (lf 101166882259080) (lf 128649974513688) (lf 130854635896942) (lf 101166882259080)) (node (lf 62127843434569) (lf 100062001053750) (lf 62127843434569) (lf 62127843434569)) (node (lf 16577650871) (lf 1053968765098475622) (lf 16577650871) (lf 16577650871))) (node (node (lf 9731940489) (lf 109960491499578) (lf 828750302432985110) (lf 9731940489)) (node (lf 62126769446957) (lf 8412535038512355262492) (lf 62126769446957) (lf 62126769446957)) (node (lf 1126020317460381850) (lf 131948912050234) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3227927) (lf 138001058660388) (lf 3227927) (lf 3227927))) (node (node (lf 50031738724379) (lf 117654187327499) (lf 1071961175254482970) (lf 50031738724379)) (node (lf 136351858475188) (lf 8043591158634331406380) (lf 136351858475188) (lf 136351858475188)) (node (lf 6912794663) (lf 119855223881792) (lf 6912794663) (lf 6912794663)) (node (lf 3162439) (lf 666607516339306504) (lf 3162439) (lf 3162439))) (node (node (lf 2886000675) (lf 1117024657037197323) (lf 909817289648947236) (lf 2886000675)) (node (lf 44535120453701) (lf 1116987274044571692) (lf 44535120453701) (lf 44535120453701)) (node (lf 110620845065368920025317422) (lf 1035945568885276758) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3359103) (lf 909831587460890632) (lf 3359103) (lf 3359103)))))) (node (node (node (node (node (lf 90117) (lf 3506559) (lf 7674728314962298044424) (lf 90117)) (node (lf 11476983971) (lf 136348771008632) (lf 765703200816054310) (lf 11476983971)) (node (lf 4899528713) (lf 8486322028001467220020) (lf 4899528713) (lf 4899528713)) (node (lf 132507192058063) (lf 8486529212276024311894) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 9740205143287027277830) (lf 94567328645164) (lf 936849886958714892) (lf 9740205143287027277830)) (node (lf 58827831894059) (lf 109957605818392) (lf 1071964475802632260) (lf 58827831894059)) (node (lf 101553901350691461298454544) (lf 100064014319670) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16712130745) (lf 1117021358905032810) (lf 16712130745) (lf 16712130745))) (node (node (lf 11879456905) (lf 119856096297018) (lf 7453223278585886048278) (lf 11879456905)) (node (lf 132503030849709) (lf 85766202408988) (lf 132503030849709) (lf 132503030849709)) (node (lf 191321466421276) (lf 1026930672914726970) (lf 191321466421276) (lf 191321466421276)) (node (lf 3424537) (lf 138001058676774) (lf 3424537) (lf 3424537))) (node (node (lf 85772310036618) (lf 1080981565829988363) (lf 7674755346455666966554) (lf 85772310036618)) (node (lf 1414162721943142426) (lf 7896026213243641315372) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 135805726941351) (lf 136347495694400) (lf 135805726941351) (lf 135805726941351)) (node (lf 3342663) (lf 5903633718300100444168) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1597573) (lf 9328656408) (lf 6272559594774731063308) (lf 1597573)) (node (lf 11611185315) (lf 963864884028997656) (lf 882796791127900198) (lf 11611185315)) (node (lf 99740291233317385788735498) (lf 1116991671687970868) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 141303419363505) (lf 1080983764853325914) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 9887580933094851559428) (lf 98959939239947) (lf 8191029990041315360788) (lf 9887580933094851559428)) (node (lf 24741897609229) (lf 1026940568519524376) (lf 122058542137414) (lf 24741897609229)) (node (lf 1728659) (lf 8633977046484216512566) (lf 1728659) (lf 1728659)) (node (lf 17249018097) (lf 1130525561388253192) (lf 17249018097) (lf 17249018097))) (node (node (lf 12013707411) (lf 9329164346) (lf 1071957876451164182) (lf 12013707411)) (node (lf 819754100241744018) (lf 1053928081825726492) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 122610177982670) (lf 1117012562409111610) (lf 122610177982670) (lf 122610177982670)) (node (lf 3309863) (lf 138001058758704) (lf 3309863) (lf 3309863))) (node (node (lf 88521223397525) (lf 119855828156506) (lf 765699902281170976) (lf 88521223397525)) (node (lf 5033746499) (lf 963864884029161516) (lf 5033746499) (lf 5033746499)) (node (lf 8121098313) (lf 136347898544192) (lf 8121098313) (lf 8121098313)) (node (lf 3391835) (lf 7453178234893030866952) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1409392645) (lf 128649974185995) (lf 6272586616372495335436) (lf 1409392645)) (node (lf 10846928735012479320070) (lf 1116991671687872536) (lf 104465013719082) (lf 10846928735012479320070)) (node (lf 15906513093) (lf 8412697181293080428596) (lf 15906513093) (lf 15906513093)) (node (lf 2056439) (lf 1035953265466703968) (lf 2056439) (lf 2056439))) (node (node (lf 647185) (lf 98964502642699) (lf 7453232284685629177876) (lf 647185)) (node (lf 8707709976289488486564) (lf 1080990361923141656) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12618104419007622332438) (lf 981884782781349942) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3514795) (lf 1130517865612050452) (lf 3514795) (lf 3514795))) (node (node (lf 12147925139) (lf 131948912050187) (lf 720660607472500762) (lf 12147925139)) (node (lf 828761849185206420) (lf 8634040082585348653084) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 15504023779) (lf 1080992560946430010) (lf 15504023779) (lf 15504023779)) (node (lf 3375413) (lf 138002669486160) (lf 3375413) (lf 3375413))) (node (node (lf 2214846487) (lf 136348770959456) (lf 1071961175657136160) (lf 2214846487)) (node (lf 1614019) (lf 8486466138791496826924) (lf 1614019) (lf 1614019)) (node (lf 129207851638955) (lf 1035937872303882312) (lf 129207851638955) (lf 129207851638955)) (node (lf 3309929) (lf 828753600028393480) (lf 3309929) (lf 3309929)))) (node (node (node (lf 7231862348606289805445) (lf 963856091224653852) (lf 738667309400621068) (lf 7231862348606289805445)) (node (lf 11879637129) (lf 126450682773528) (lf 7453367408067613327408) (lf 11879637129)) (node (lf 7449731147) (lf 9150620987438333214772) (lf 7449731147) (lf 7449731147)) (node (lf 8523800679) (lf 8855473108646722584676) (lf 8523800679) (lf 8523800679))) (node (node (lf 1187857) (lf 1053942377691824182) (lf 999880487445512212) (lf 1187857)) (node (lf 11745452199) (lf 8412526031313100505116) (lf 11745452199) (lf 11745452199)) (node (lf 6107586635) (lf 9150639002936354357302) (lf 6107586635) (lf 6107586635)) (node (lf 3211535) (lf 1130514567479771162) (lf 3211535) (lf 3211535))) (node (node (lf 117657878806662) (lf 109960491696200) (lf 8781415875692177211418) (lf 117657878806662)) (node (lf 135802505322647) (lf 8855464061865049227292) (lf 135802505322647) (lf 135802505322647)) (node (lf 129757741859012) (lf 1026938369496236096) (lf 129757741859012) (lf 129757741859012)) (node (lf 3522875) (lf 6051162634893771505672) (lf 3522875) (lf 3522875))) (node (node (lf 87046200935750735069642768) (lf 1080990363735162982) (lf 7453250307880231714852) (lf 87046200935750735069642768)) (node (lf 56630687899719) (lf 9150611975841031946284) (lf 56630687899719) (lf 56630687899719)) (node (lf 1957999) (lf 1053952272424058952) (lf 1957999) (lf 1957999)) (node (lf 3539315) (lf 792708305905909768) (lf 3539315) (lf 3539315))))) (node (node (node (node (lf 286727) (lf 85771235328024) (lf 936823494653034504) (lf 286727)) (node (lf 15235113123) (lf 963856087935844376) (lf 7453277330577507614758) (lf 15235113123)) (node (lf 5436416009) (lf 98962489425972) (lf 5436416009) (lf 5436416009)) (node (lf 1080995317913796814) (lf 1026938371241181270) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 900799099506311300) (lf 981879286095626284) (lf 999903580276899852) (lf 900799099506311300)) (node (lf 90068884532267569981440010) (lf 1080973869248479256) (lf 130854232637510) (lf 90068884532267569981440010)) (node (lf 16174948553) (lf 100062001102902) (lf 16174948553) (lf 16174948553)) (node (lf 2056411) (lf 1130488177992351752) (lf 2056411) (lf 2056411))) (node (node (lf 14027202705) (lf 125351036928011) (lf 7453232285785140805654) (lf 14027202705)) (node (lf 16174686353) (lf 85768349892636) (lf 16174686353) (lf 16174686353)) (node (lf 53332690001999) (lf 1117002666804314170) (lf 53332690001999) (lf 53332690001999)) (node (lf 3244315) (lf 1130517866820010022) (lf 3244315) (lf 3244315))) (node (node (lf 119857170497674) (lf 117656200593419) (lf 828752502127362080) (lf 119857170497674)) (node (lf 103915929829532) (lf 8633895976193365557292) (lf 103915929829532) (lf 103915929829532)) (node (lf 135255434215590) (lf 1080989262411497536) (lf 135255434215590) (lf 135255434215590)) (node (lf 3244363) (lf 855766401699463176) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1597575) (lf 109960491499544) (lf 7231790286609372577804) (lf 1597575)) (node (lf 12148121765) (lf 1080958476085461016) (lf 7674755353052736733222) (lf 12148121765)) (node (lf 14698504387) (lf 8486403092794760036404) (lf 14698504387) (lf 14698504387)) (node (lf 1153054011731837136) (lf 8855464095949909688410) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 95118293082253) (lf 963869285364187188) (lf 855768601528057876) (lf 95118293082253)) (node (lf 1351104630041640972) (lf 1117012562409111576) (lf 1071967774740168778) (lf 1351104630041640972)) (node (lf 14698569923) (lf 963870382258569270) (lf 14698569923) (lf 14698569923)) (node (lf 3195139) (lf 1130491476795719692) (lf 3195139) (lf 3195139))) (node (node (lf 14161207443) (lf 117653516058635) (lf 999903580947988502) (lf 14161207443)) (node (lf 1387137825643986964) (lf 7896107269240841109532) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 122610177982670) (lf 131948912312378) (lf 122610177982670) (lf 122610177982670)) (node (lf 3244331) (lf 1130514568956166192) (lf 3244331) (lf 3244331))) (node (node (lf 103914386186389) (lf 125351037239307) (lf 855780696961450016) (lf 103914386186389)) (node (lf 14161584323) (lf 1080958476085624876) (lf 14161584323) (lf 14161584323)) (node (lf 61030076801067) (lf 8486466154184659615816) (lf 61030076801067) (lf 61030076801067)) (node (lf 3244383) (lf 855771899257683976) (lf 3244383) (lf 3244383)))) (node (node (node (lf 4630683653) (lf 136348770959384) (lf 693631313126834188) (lf 4630683653)) (node (lf 88859811120685952352403462) (lf 963870381587218456) (lf 7453367404769078444074) (lf 88859811120685952352403462)) (node (lf 129756332376260) (lf 981883683269722164) (lf 129756332376260) (lf 129756332376260)) (node (lf 2056419) (lf 125352782102624) (lf 2056419) (lf 2056419))) (node (node (lf 647215) (lf 100059853537291) (lf 7453277320681902964756) (lf 647215)) (node (lf 8707709976289488437388) (lf 1117021358502264856) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14967038103) (lf 1080963973644025910) (lf 14967038103) (lf 14967038103)) (node (lf 3211529) (lf 1130500273559961622) (lf 3211529) (lf 3211529))) (node (node (lf 810733704834072708) (lf 136348770959424) (lf 738675005982015514) (lf 810733704834072708)) (node (lf 30239992635415) (lf 8486484144393913319452) (lf 30239992635415) (lf 30239992635415)) (node (lf 15772475619) (lf 136347898544186) (lf 15772475619) (lf 15772475619)) (node (lf 3506485) (lf 1130525565414785092) (lf 3506485) (lf 3506485))) (node (node (lf 6375596055) (lf 1035953267681312868) (lf 936836688792567840) (lf 6375596055)) (node (lf 15369576645) (lf 981879283209945132) (lf 15369576645) (lf 15369576645)) (node (lf 9224435015574619766954) (lf 109959619280968) (lf 9224435015574619766954) (lf 9224435015574619766954)) (node (lf 3441003) (lf 7453232278088559411208) (lf 3441003) (lf 3441003)))) (node (node (node (lf 319495) (lf 1026906486276390940) (lf 855775198061051916) (lf 319495)) (node (lf 12416491657) (lf 8456192024) (lf 8191291214212866113584) (lf 12416491657)) (node (lf 14027448523) (lf 1053941277307781172) (lf 14027448523) (lf 14027448523)) (node (lf 7986798647) (lf 9150639028225121796196) (lf 7986798647) (lf 7986798647))) (node (node (lf 5435957261) (lf 100064618856502) (lf 8781650059574266019860) (lf 5435957261)) (node (lf 16040452263) (lf 810733703289798684) (lf 16040452263) (lf 16040452263)) (node (lf 12765570287405265141786) (lf 109955995140154) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3326223) (lf 1130500274231050272) (lf 3326223) (lf 3326223))) (node (node (lf 13745439023113) (lf 1080973870792310856) (lf 8191147086930162090010) (lf 13745439023113)) (node (lf 9076626847213796245654) (lf 9150620974244193681436) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 129757741613220) (lf 1117010363385823296) (lf 129757741613220) (lf 129757741613220)) (node (lf 3440961) (lf 855760904141242376) (lf 3440961) (lf 3440961))) (node (node (lf 10805805200) (lf 126452293746699) (lf 104465954013220) (lf 10805805200)) (node (lf 56630687948871) (lf 9150620983040286703660) (lf 56630687948871) (lf 56630687948871)) (node (lf 62129856897103) (lf 981902372954128470) (lf 62129856897103) (lf 62129856897103)) (node (lf 3424633) (lf 101164197134344) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 286739) (lf 98965375057944) (lf 8191264170624869285896) (lf 286739)) (node (lf 55528894275619) (lf 1035913683047514136) (lf 909828290939273254) (lf 55528894275619)) (node (lf 13490495625) (lf 98964502691892) (lf 13490495625) (lf 13490495625)) (node (lf 1080995317645164718) (lf 8855491115348650704982) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 352267) (lf 1053936880133685292) (lf 909804095509413900) (lf 352267)) (node (lf 783720904639398026) (lf 117654187327512) (lf 999913478834339920) (lf 783720904639398026)) (node (lf 1728595) (lf 1080963973643763766) (lf 1728595) (lf 1728595)) (node (lf 2105581) (lf 1130496974085505032) (lf 2105581) (lf 2105581))) (node (node (lf 1812111379) (lf 128649974464523) (lf 855780696290361366) (lf 1812111379)) (node (lf 3959857203) (lf 1116978477548388380) (lf 3959857203) (lf 3959857203)) (node (lf 52232909938767) (lf 1026938369496236090) (lf 52232909938767) (lf 52232909938767)) (node (lf 3277089) (lf 138001058709546) (lf 3277089) (lf 3277089))) (node (node (lf 2214830107) (lf 1026940568519524363) (lf 828753601639006240) (lf 2214830107)) (node (lf 12819284142) (lf 900814488306401324) (lf 12819284142) (lf 12819284142)) (node (lf 8121016421) (lf 1080990361923141696) (lf 8121016421) (lf 8121016421)) (node (lf 3211601) (lf 7674521149379438624776) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1335443) (lf 119856096296984) (lf 8191020978444014092300) (lf 1335443)) (node (lf 15369412773) (lf 98960341893144) (lf 855780697632538666) (lf 15369412773)) (node (lf 129207314768067) (lf 8043744285419708792884) (lf 129207314768067) (lf 129207314768067)) (node (lf 1153054011731607728) (lf 8855473103149164445786) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 10537246853) (lf 98962489376775) (lf 6272613642368306118676) (lf 10537246853)) (node (lf 97318390292621) (lf 128649974775832) (lf 936856480001867844) (lf 97318390292621)) (node (lf 14161584277) (lf 8855401025763917086774) (lf 14161584277) (lf 14161584277)) (node (lf 3260675) (lf 138001461116940) (lf 3260675) (lf 3260675))) (node (node (lf 1220629) (lf 6442975243) (lf 936831191234428950) (lf 1220629)) (node (lf 103915996995749) (lf 8486403079600620503068) (lf 103915996995749) (lf 103915996995749)) (node (lf 6510223393) (lf 1053967664244621370) (lf 6510223393) (lf 6510223393)) (node (lf 3391789) (lf 16845881528) (lf 3391789) (lf 3391789))) (node (node (lf 103914654638221) (lf 128649974775819) (lf 101165807747104) (lf 103914654638221)) (node (lf 1017928978064244931) (lf 900814489917128748) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 1630363545428901930) (lf 963880279876485192) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3440993) (lf 7674566185375712411656) (lf 3440993) (lf 3440993)))) (node (node (node (lf 11074084997) (lf 819740903148535836) (lf 8781343810401557757964) (lf 11074084997)) (node (lf 15503581351) (lf 1035927976698888216) (lf 8191264189316566958122) (lf 15503581351)) (node (lf 129756332327052) (lf 1080962874132398132) (lf 129756332327052) (lf 129756332327052)) (node (lf 1859763) (lf 126452293746784) (lf 1859763) (lf 1859763))) (node (node (lf 1433745) (lf 963870381587218443) (lf 909828289731313684) (lf 1433745)) (node (lf 7449485359) (lf 136347898544152) (lf 7449485359) (lf 7449485359)) (node (lf 2040023) (lf 8634103147273783115830) (lf 2040023) (lf 2040023)) (node (lf 3326217) (lf 1130525562327777302) (lf 3326217) (lf 3326217))) (node (node (lf 47830836387863) (lf 963880277192015879) (lf 747682205236772890) (lf 47830836387863)) (node (lf 11437512780695877238806) (lf 1026906483659112476) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15772442787) (lf 1026930672914726976) (lf 15772442787) (lf 15772442787)) (node (lf 3424567) (lf 138004682096710) (lf 3424567) (lf 3424567))) (node (node (lf 18143888220177) (lf 1117018060974129252) (lf 8191264183819008819232) (lf 18143888220177)) (node (lf 125907571875973) (lf 981879285223211052) (lf 125907571875973) (lf 125907571875973)) (node (lf 1941739) (lf 9150611991234194735176) (lf 1941739) (lf 1941739)) (node (lf 3285391) (lf 828755799051681800) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1368199) (lf 1116978478555529244) (lf 765688907164893196) (lf 1368199)) (node (lf 96768164659336) (lf 6442975256) (lf 111063426596938) (lf 96768164659336)) (node (lf 16040714443) (lf 900819985864540214) (lf 16040714443) (lf 16040714443)) (node (lf 16712130743) (lf 1117018060370149476) (lf 16712130743) (lf 16712130743))) (node (node (lf 3288604689) (lf 9328656442) (lf 6051252714582900473878) (lf 3288604689)) (node (lf 35737416622125) (lf 7896026204447548293148) (lf 35737416622125) (lf 35737416622125)) (node (lf 1126021967331868874) (lf 125351036977210) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3277077) (lf 1130494776941264932) (lf 3277077) (lf 3277077))) (node (node (lf 1261025489527668744) (lf 981902375571374166) (lf 104463939977242) (lf 1261025489527668744)) (node (lf 136901614297269) (lf 1080949680932519964) (lf 136901614297269) (lf 136901614297269)) (node (lf 7449927751) (lf 1035947767908483136) (lf 7449927751) (lf 7449927751)) (node (lf 3195205) (lf 5682263782215928414216) (lf 3195205) (lf 3195205))) (node (node (lf 1335331) (lf 1117021359777448042) (lf 909831589339938852) (lf 1335331)) (node (lf 98531217821735768226848774) (lf 1053936879261270060) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 69826438324271) (lf 9150566962934502342742) (lf 69826438324271) (lf 69826438324271)) (node (lf 3187075) (lf 1071957875511640072) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1106053) (lf 3892510731) (lf 5682263784414951669772) (lf 1106053)) (node (lf 10773132750418740527108) (lf 85770362912792) (lf 104464745283622) (lf 10773132750418740527108)) (node (lf 58829174300739) (lf 98962489475124) (lf 58829174300739) (lf 58829174300739)) (node (lf 7584210993) (lf 1117010363788755030) (lf 7584210993) (lf 7584210993))) (node (node (lf 1400971) (lf 94566456066059) (lf 828744804740546580) (lf 1400971)) (node (lf 1053937981793255562) (lf 1080981565829988376) (lf 936856487383924804) (lf 1053937981793255562)) (node (lf 6107586627) (lf 8043681236124437119030) (lf 6107586627) (lf 6107586627)) (node (lf 1720444884563640414) (lf 1130511267736879112) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 5570224147) (lf 136348502523962) (lf 101165136658454) (lf 5570224147)) (node (lf 12148170915) (lf 981870486714056732) (lf 12148170915) (lf 12148170915)) (node (lf 69825364418591) (lf 119853210615866) (lf 69825364418591) (lf 69825364418591)) (node (lf 3162407) (lf 1130514568553513002) (lf 3162407) (lf 3162407))) (node (node (lf 18143888187405) (lf 1053962168901124186) (lf 7674593220167616217120) (lf 18143888187405)) (node (lf 175926222913568) (lf 1080958476085575724) (lf 175926222913568) (lf 175926222913568)) (node (lf 8121016393) (lf 1117021358502264896) (lf 8121016393) (lf 8121016393)) (node (lf 3342673) (lf 6272586614173472079880) (lf 3342673) (lf 3342673)))) (node (node (node (lf 872488965) (lf 125353386082328) (lf 855766401967898636) (lf 872488965)) (node (lf 1368103) (lf 1026919677798285336) (lf 104465954062378) (lf 1368103)) (node (lf 14027415693) (lf 8634040095779488186420) (lf 14027415693) (lf 14027415693)) (node (lf 811091) (lf 9150639022727563657306) (lf 811091) (lf 811091))) (node (node (lf 139275) (lf 1053941278180196404) (lf 7453205263087864905748) (lf 139275)) (node (lf 97318390243469) (lf 1035953265466703896) (lf 936859778536783942) (lf 97318390243469)) (node (lf 52232641470487) (lf 8412697182392592056374) (lf 52232641470487) (lf 52232641470487)) (node (lf 3326211) (lf 1130534357749841932) (lf 3326211) (lf 3326211))) (node (node (lf 10182728842672787832836) (lf 126453166161984) (lf 8191264178321450680342) (lf 10182728842672787832836)) (node (lf 101716973625493) (lf 8043744272225569259548) (lf 101716973625493) (lf 101716973625493)) (node (lf 7181475939) (lf 1053968763756265530) (lf 7181475939) (lf 7181475939)) (node (lf 3211569) (lf 138004682702958) (lf 3211569) (lf 3211569))) (node (node (lf 846764701413228684) (lf 131950724382816) (lf 1071957877122252832) (lf 846764701413228684)) (node (lf 11953940559313576148996) (lf 9150485875051465343020) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 130307900137643) (lf 8855419050058031251528) (lf 130307900137643) (lf 130307900137643)) (node (lf 3375461) (lf 828752500516749320) (lf 3375461) (lf 3375461)))) (node (node (node (lf 13221601413) (lf 85766202163211) (lf 855771899526119436) (lf 13221601413)) (node (lf 11879637157) (lf 117653516009496) (lf 936849889374634032) (lf 11879637157)) (node (lf 6376005711) (lf 8855464075059188760628) (lf 6376005711) (lf 6376005711)) (node (lf 8523817079) (lf 1117024657037197408) (lf 8523817079) (lf 8523817079))) (node (node (lf 1433735) (lf 100062001020935) (lf 882786895523250196) (lf 1433735)) (node (lf 11879702699) (lf 7379508363183486566428) (lf 11879702699) (lf 11879702699)) (node (lf 1794139) (lf 8855473083357955145782) (lf 1794139) (lf 1794139)) (node (lf 3260685) (lf 1130496975293464602) (lf 3260685) (lf 3260685))) (node (node (lf 84023517438318590189256710) (lf 981894678989979720) (lf 765696603746287642) (lf 84023517438318590189256710)) (node (lf 101717107859607) (lf 1116978477548699676) (lf 101717107859607) (lf 101717107859607)) (node (lf 6778806309) (lf 1117002666804314176) (lf 6778806309) (lf 6778806309)) (node (lf 3359035) (lf 1130525566220091472) (lf 3359035) (lf 3359035))) (node (node (lf 35736342700049) (lf 125353654730852) (lf 747687702794911780) (lf 35736342700049)) (node (lf 15369543813) (lf 1116987273641721900) (lf 15369543813) (lf 15369543813)) (node (lf 16175177901) (lf 9150620998433449492552) (lf 16175177901) (lf 16175177901)) (node (lf 3359091) (lf 8191120055436793167880) (lf 3359091) (lf 3359091)))) (node (node (node (lf 9739988966106397196292) (lf 819749699509993516) (lf 792710504929165324) (lf 9739988966106397196292)) (node (lf 1400875) (lf 131948912050200) (lf 107764488126532) (lf 1400875)) (node (lf 62128917192777) (lf 1026920777309962294) (lf 62128917192777) (lf 62128917192777)) (node (lf 1117028512710705334) (lf 9150666050922397696102) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 10805715085) (lf 117656804573242) (lf 720658408449245206) (lf 10805715085)) (node (lf 11215908654132681342992) (lf 8486322014807327686684) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 9224371956382669815962) (lf 136347495432250) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3277079) (lf 138001461313572) (lf 3277079) (lf 3277079))) (node (node (lf 50031738740763) (lf 1026938372113596502) (lf 882790194058133530) (lf 50031738740763)) (node (lf 32439015923739) (lf 810742497369554988) (lf 32439015923739) (lf 32439015923739)) (node (lf 61029808365639) (lf 125351037239360) (lf 61029808365639) (lf 61029808365639)) (node (lf 3211591) (lf 7453151213295266594824) (lf 3211591) (lf 3211591))) (node (node (lf 11208532131) (lf 1117024658312331376) (lf 7674755351953225105444) (lf 11208532131)) (node (lf 4899528773) (lf 7379517383576880857140) (lf 4899528773) (lf 4899528773)) (node (lf 110621361578709332567638062) (lf 1053959967663194198) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (node (lf 3383707) (lf 936853185225162760) (lf 3383707) (lf 3383707)))))) (node (node (node (node (node (lf 155653) (lf 3539327) (lf 8191237149027105013768) (lf 155653)) (node (lf 12013854883) (lf 810733698323546136) (lf 7453250308979743342630) (lf 12013854883)) (node (lf 5436416069) (lf 8855256909476329340980) (lf 5436416069) (lf 5436416069)) (node (lf 132507192058031) (lf 8634103164865969160278) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 9731907717) (lf 900814488306286599) (lf 999900281742016524) (lf 9731907717)) (node (lf 58827831861283) (lf 1026930672914726936) (lf 111063023042630) (lf 58827831861283)) (node (lf 12396716473473078722576) (lf 900819985864589366) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 17249018041) (lf 1117024657439916144) (lf 17249018041) (lf 17249018041))) (node (node (lf 14026940553) (lf 6442926087) (lf 828753600967917590) (lf 14026940553)) (node (lf 16174686383) (lf 900805692213379100) (lf 16174686383) (lf 16174686383)) (node (lf 1826911) (lf 1035937872303685690) (lf 1826911) (lf 1826911)) (node (lf 3490073) (lf 138001461329958) (lf 3490073) (lf 3490073))) (node (node (lf 981870491076804746) (lf 1117010364392734806) (lf 8191291202118238208026) (lf 981870491076804746)) (node (lf 12685058221) (lf 8043600165833586163756) (lf 12685058221) (lf 12685058221)) (node (lf 135255904018658) (lf 8456503360) (lf 135255904018658) (lf 135255904018658)) (node (lf 3457353) (lf 6124994647185017716744) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1138823) (lf 109955994812423) (lf 6493920523659648335884) (lf 1138823)) (node (lf 12148056227) (lf 981879282806915096) (lf 7453367402570055188518) (lf 12148056227)) (node (lf 13893198019) (lf 7896107282434980642868) (lf 13893198019) (lf 13893198019)) (node (lf 132507191877809) (lf 1117012562409160794) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 9887652990688889487364) (lf 98960341893131) (lf 5903651739295679725588) (lf 9887652990688889487364)) (node (lf 26941055082509) (lf 1035947767908483096) (lf 130854635290694) (lf 26941055082509)) (node (lf 14698602707) (lf 9150485880549023481910) (lf 14698602707) (lf 14698602707)) (node (lf 17249009904) (lf 1130534357481406472) (lf 17249009904) (lf 17249009904))) (node (node (lf 14161191059) (lf 109960223064128) (lf 104463671541782) (lf 14161191059)) (node (lf 1482805) (lf 1080949679992602652) (lf 1482805) (lf 1482805)) (node (lf 14967062742) (lf 119855223881786) (lf 14967062742) (lf 14967062742)) (node (lf 3326247) (lf 138001461411888) (lf 3326247) (lf 3326247))) (node (node (lf 88521223397517) (lf 119856096591962) (lf 7453250305681208459296) (lf 88521223397517)) (node (lf 5570650179) (lf 981879282807078956) (lf 5570650179) (lf 5570650179)) (node (lf 1621357445350457416) (lf 8043744296414825070664) (lf 1621357445350457416) (lf 1621357445350457416)) (node (lf 3293533) (lf 8191047997842755108872) (lf 3293533) (lf 3293533)))) (node (node (node (lf 2483134469) (lf 131950455947288) (lf 6493947545257412608012) (lf 2483134469)) (node (lf 10847144907794593103878) (lf 98964502642712) (lf 909831589742592042) (lf 10847144907794593103878)) (node (lf 14027366541) (lf 8486484157588052852788) (lf 14027366541) (lf 14027366541)) (node (lf 2023651) (lf 1053967664244621408) (lf 2023651) (lf 2023651))) (node (node (lf 385035) (lf 98965375664180) (lf 855777397621211156) (lf 385035)) (node (lf 8707655931444491223180) (lf 1117019159478976536) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14967038163) (lf 1026920777310273590) (lf 14967038163) (lf 14967038163)) (node (lf 3547567) (lf 1130534358286712852) (lf 3547567) (lf 3547567))) (node (node (lf 10537312389) (lf 131950724382784) (lf 7453205266386399789082) (lf 10537312389)) (node (lf 846776247694688404) (lf 8855401011470265925660) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 15772459235) (lf 1117021358502264890) (lf 15772459235) (lf 15772459235)) (node (lf 3391797) (lf 138003609010270) (lf 3391797) (lf 3391797))) (node (node (lf 6375612447) (lf 9060728928) (lf 882793492593016864) (lf 6375612447)) (node (lf 15369543875) (lf 8634040091381441675308) (lf 15369543875) (lf 15369543875)) (node (lf 9224444023324234498250) (lf 1053952271081799752) (lf 9224444023324234498250) (lf 9224444023324234498250)) (node (lf 3342697) (lf 855775197792616456) (lf 3342697) (lf 3342697)))) (node (node (node (lf 1105927) (lf 981870490002604060) (lf 7453223273088327909388) (lf 1105927)) (node (lf 12416508041) (lf 128649974464536) (lf 909823886718713904) (lf 12416508041)) (node (lf 6375989319) (lf 1035926878798266420) (lf 6375989319) (lf 6375989319)) (node (lf 8523800663) (lf 9150621013826612281444) (lf 8523800663) (lf 8523800663))) (node (node (lf 1140957193) (lf 1080963973643681803) (lf 7674755343157132083220) (lf 1140957193)) (node (lf 12819226795) (lf 8486313007608072929308) (lf 12819226795) (lf 12819226795)) (node (lf 6107521051) (lf 9150666024534118629430) (lf 6107521051) (lf 6107521051)) (node (lf 3244303) (lf 1130517866014703642) (lf 3244303) (lf 3244303))) (node (node (lf 963870385950048390) (lf 1026930675263766600) (lf 855780696558796826) (lf 963870385950048390)) (node (lf 7010591510958326464662) (lf 9150611967044938924060) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 129757741858980) (lf 1035945568885194816) (lf 129757741858980) (lf 129757741858980)) (node (lf 3350935) (lf 6272523563778688778248) (lf 3350935) (lf 3350935))) (node (node (lf 87046201075363972919820304) (lf 1117019160485757030) (lf 855780697229885476) (lf 87046201075363972919820304)) (node (lf 47834057990211) (lf 1026915281496997932) (lf 47834057990211) (lf 47834057990211)) (node (lf 62129856929895) (lf 9150666034429723279432) (lf 62129856929895) (lf 62129856929895)) (node (lf 3252619) (lf 7453277314084833198088) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 155659) (lf 94560952975371) (lf 999873890375745544) (lf 155659)) (node (lf 8338730055520019054755) (lf 981870486713761816) (lf 104465954029606) (lf 8338730055520019054755)) (node (lf 12101424440460528091144) (lf 1026919677798334516) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 1080995317913796782) (lf 8634112172065223917654) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1138699) (lf 94564442800139) (lf 1071961174314958860) (lf 1138699)) (node (lf 129204361732267) (lf 1117002666804314136) (lf 936859785516154954) (lf 129204361732267)) (node (lf 14027399313) (lf 1026920777310011446) (lf 14027399313) (lf 14027399313)) (node (lf 2105595) (lf 1130491476527284232) (lf 2105595) (lf 2105595))) (node (node (lf 7674638256168252833928) (lf 126450682773515) (lf 6494019608349008805910) (lf 7674638256168252833928)) (node (lf 1080961229026328720) (lf 1026906483658801180) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 69825498701911) (lf 109959619084346) (lf 69825498701911) (lf 69825498701911)) (node (lf 3277083) (lf 1130525563401519142) (lf 3277083) (lf 3277083))) (node (node (lf 1286173) (lf 117657073336406) (lf 855774099891585056) (lf 1286173)) (node (lf 12819284142) (lf 8855256905078282829868) (lf 12819284142) (lf 12819284142)) (node (lf 135255904018598) (lf 1117018059967332416) (lf 135255904018598) (lf 135255904018598)) (node (lf 3260747) (lf 7231799291609604079624) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1204363) (lf 117656804573208) (lf 666609715362562060) (lf 1204363)) (node (lf 11611185285) (lf 1116987273641295896) (lf 8191264187117543702566) (lf 11611185285)) (node (lf 15772246211) (lf 8855337974269622157364) (lf 15772246211) (lf 15772246211)) (node (lf 1153054011731837104) (lf 9150612001129799385178) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 10537279629) (lf 963869282075574283) (lf 693635711173345300) (lf 10537279629)) (node (lf 1351106279510409228) (lf 119855223881752) (lf 999913479236993104) (lf 1351106279510409228)) (node (lf 14698569875) (lf 8412679167994082541622) (lf 14698569875) (lf 14698569875)) (node (lf 3219847) (lf 1130494775330652172) (lf 3219847) (lf 3219847))) (node (node (lf 12013756563) (lf 117657073008704) (lf 882787995034877974) (lf 12013756563)) (node (lf 169328347742228) (lf 8043681221830785957916) (lf 169328347742228) (lf 169328347742228)) (node (lf 6510338129) (lf 136347495694394) (lf 6510338129) (lf 6510338129)) (node (lf 3260715) (lf 1130517867491098672) (lf 3260715) (lf 3260715))) (node (node (lf 103914386186381) (lf 125353654517856) (lf 7453277327278972731424) (lf 103914386186381)) (node (lf 15235326147) (lf 1116987273641459756) (lf 15235326147) (lf 15235326147)) (node (lf 61030076604459) (lf 8634040106774604464200) (lf 61030076604459) (lf 61030076604459)) (node (lf 3277151) (lf 7231844327605877866504) (lf 3277151) (lf 3277151)))) (node (node (node (lf 4630814725) (lf 9060728856) (lf 7453178237092054122508) (lf 4630814725)) (node (lf 12282290339) (lf 981884780365135896) (lf 909820588183830570) (lf 12282290339)) (node (lf 114362766885004) (lf 1026919677798645812) (lf 114362766885004) (lf 114362766885004)) (node (lf 2056403) (lf 1053968763756265568) (lf 2056403) (lf 2056403))) (node (node (lf 81605370723245044590002182) (lf 100064886784054) (lf 104465953882132) (lf 81605370723245044590002182)) (node (lf 1433647) (lf 128651317035032) (lf 1433647) (lf 1433647)) (node (lf 16577650839) (lf 1116992771199860790) (lf 16577650839) (lf 16577650839)) (node (lf 3227913) (lf 138001461198870) (lf 3227913) (lf 3227913))) (node (node (lf 1237015) (lf 9060728896) (lf 7453223280784909303834) (lf 1237015)) (node (lf 1396146124410372118) (lf 8855419025868775440412) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 15504007363) (lf 963880277192015936) (lf 15504007363) (lf 15504007363)) (node (lf 3522869) (lf 138002265882694) (lf 3522869) (lf 3522869))) (node (node (lf 1318945) (lf 1080989262411497479) (lf 999887084515278880) (lf 1318945)) (node (lf 13490495621) (lf 8412697176895033917484) (lf 13490495621) (lf 13490495621)) (node (lf 9224444022773874507946) (lf 8486529204579442917448) (lf 9224444022773874507946) (lf 9224444022773874507946)) (node (lf 3457387) (lf 8191102041038283653128) (lf 3457387) (lf 3457387)))) (node (node (node (lf 581639) (lf 1035913685262712860) (lf 747674508655378444) (lf 581639)) (node (lf 12416589961) (lf 109955995140120) (lf 8781650074967428808752) (lf 12416589961)) (node (lf 14966989007) (lf 9150666023434607001652) (lf 14966989007) (lf 14966989007)) (node (lf 7986667575) (lf 1053967665586847844) (lf 7986667575) (lf 7986667575))) (node (node (lf 2214731785) (lf 100064014286859) (lf 855768601662275606) (lf 2214731785)) (node (lf 16040583343) (lf 819740897981153308) (lf 16040583343) (lf 16040583343)) (node (lf 122610245066907) (lf 117653516058682) (lf 122610245066907) (lf 122610245066907)) (node (lf 3178773) (lf 138001461280800) (lf 3178773) (lf 3178773))) (node (node (lf 18143619768329) (lf 1117002667811340360) (lf 104465953931290) (lf 18143619768329)) (node (lf 9076653869361651826838) (lf 1035913684658733084) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1892455) (lf 117656200593472) (lf 1892455) (lf 1892455)) (node (lf 3473729) (lf 630578719320277000) (lf 3473729) (lf 3473729))) (node (node (lf 1319068) (lf 126453166358630) (lf 909828290805055524) (lf 1319068)) (node (lf 98530627489893313900199942) (lf 1035922480751755308) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 62129856897071) (lf 8412697199984778100822) (lf 62129856897071) (lf 62129856897071)) (node (lf 3449251) (lf 909828288926007304) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 548883) (lf 100064618266648) (lf 8781559980984648679432) (lf 548883)) (node (lf 29140078338053) (lf 1053928081825431576) (lf 936849888703545382) (lf 29140078338053)) (node (lf 14027399305) (lf 900818886352961588) (lf 14027399305) (lf 14027399305)) (node (lf 1076488969238724782) (lf 9150639020528540401750) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 614411) (lf 1080958477897957420) (lf 1071933684510670860) (lf 614411)) (node (lf 8633859947400709554314) (lf 1026938369496236056) (lf 1071978769453793374) (lf 8633859947400709554314)) (node (lf 6107619411) (lf 1116992771199598646) (lf 6107619411) (lf 6107619411)) (node (lf 2105533) (lf 1130500272620437512) (lf 2105533) (lf 2105533))) (node (node (lf 3422724115) (lf 128652189450298) (lf 7453277321781414592534) (lf 3422724115)) (node (lf 3959873587) (lf 85770363158556) (lf 3959873587) (lf 3959873587)) (node (lf 69825364451415) (lf 1035945568885194810) (lf 69825364451415) (lf 69825364451415)) (node (lf 3178789) (lf 138001461362730) (lf 3178789) (lf 3178789))) (node (node (lf 15944730714125) (lf 1026940571136852058) (lf 7231871362397781671968) (lf 15944730714125)) (node (lf 12819284142) (lf 94564442914860) (lf 12819284142) (lf 12819284142)) (node (lf 6913040457) (lf 1117019159478976576) (lf 6913040457) (lf 6913040457)) (node (lf 3244369) (lf 8191029983444245594120) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1597587) (lf 9060483096) (lf 8781316788803793485836) (lf 1597587)) (node (lf 15369281669) (lf 900818886352863256) (lf 792726997603581994) (lf 15369281669)) (node (lf 8634058124478159274122) (lf 963869282746941492) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1153054011597390000) (lf 9150621008329054142554) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 11610988677) (lf 98962489376779) (lf 828750302298767380) (lf 11610988677)) (node (lf 103915460059301) (lf 131948912312344) (lf 999906875724578884) (lf 103915460059301)) (node (lf 1613973) (lf 9150548930943806783542) (lf 1613973) (lf 1613973)) (node (lf 3285391) (lf 137998105100300) (lf 3285391) (lf 3285391))) (node (node (lf 29138736029715) (lf 125351036977159) (lf 999881586957139990) (lf 29138736029715)) (node (lf 103915996995733) (lf 8855337961075482624028) (lf 103915996995733) (lf 103915996995733)) (node (lf 1585320401457250336) (lf 1080989262411497530) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3440941) (lf 16845832262) (lf 3440941) (lf 3440941))) (node (node (lf 103914386137229) (lf 128652189450336) (lf 909828290536620064) (lf 103914386137229)) (node (lf 1613893) (lf 8412616112101741101100) (lf 1613893) (lf 1613893)) (node (lf 1630361895557480490) (lf 981894676372734024) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3490145) (lf 8191075019440519381000) (lf 3490145) (lf 3490145)))) (node (node (node (lf 13221568645) (lf 85770967138332) (lf 6125039685380314759180) (lf 13221568645)) (node (lf 15503646887) (lf 1080963973643681816) (lf 8781559999676346351658) (lf 15503646887)) (node (lf 1695823) (lf 1116991671688233012) (lf 1695823) (lf 1695823)) (node (lf 1728691) (lf 1080992560946430048) (lf 1728691) (lf 1728691))) (node (node (lf 1695889) (lf 963870385144250422) (lf 936849887495585812) (lf 1695889)) (node (lf 3154468903) (lf 8412490002516081475612) (lf 3154468903) (lf 3154468903)) (node (lf 16711868617) (lf 8855464076158700388406) (lf 16711868617) (lf 16711868617)) (node (lf 3178765) (lf 1130534358420930582) (lf 3178765) (lf 3178765))) (node (node (lf 47832447000599) (lf 963880280480464968) (lf 7453232287984164061210) (lf 47832447000599)) (node (lf 1396180759362191382) (lf 1035913683048071196) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 8634112179769926238370) (lf 1035937872303685696) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3473719) (lf 1130517869235929162) (lf 3473719) (lf 3473719))) (node (node (lf 35736342732825) (lf 1117018059967332363) (lf 8781650066171335786528) (lf 35736342732825)) (node (lf 1876165) (lf 1026915279752134700) (lf 1876165) (lf 1876165)) (node (lf 15906726061) (lf 1026930674659786824) (lf 15906726061) (lf 15906726061)) (node (lf 3309935) (lf 855777396815904776) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1122313) (lf 1116978478823964700) (lf 7453250294686092181516) (lf 1122313)) (node (lf 101166211170440) (lf 125351036977176) (lf 114361961480272) (lf 101166211170440)) (node (lf 16040845519) (lf 963870381587251254) (lf 16040845519) (lf 16040845519)) (node (lf 16577781975) (lf 8855491124144743727206) (lf 16577781975) (lf 16577781975))) (node (node (lf 5436088337) (lf 109960223064122) (lf 6125039690877872898070) (lf 5436088337)) (node (lf 62126769446959) (lf 8043600157037493141532) (lf 62126769446959) (lf 62126769446959)) (node (lf 1126021967331868826) (lf 126450682822714) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3162391) (lf 1130496975964553252) (lf 3162391) (lf 3162391))) (node (node (lf 1269787) (lf 981902372551442443) (lf 909831588668850202) (lf 1269787)) (node (lf 16711622839) (lf 1116978477951549468) (lf 16711622839) (lf 16711622839)) (node (lf 7449927719) (lf 1080983764853276736) (lf 7449927719) (lf 7449927719)) (node (lf 3227973) (lf 6124985639985762959368) (lf 3227973) (lf 3227973))) (node (node (lf 2617548835) (lf 128651317035019) (lf 1071961175925571620) (lf 2617548835)) (node (lf 98531217821735768159698950) (lf 9150666019036560490540) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 69826438291535) (lf 981902374967394390) (lf 69826438291535) (lf 69826438291535)) (node (lf 3219847) (lf 882809989696618504) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1138821) (lf 9328607256) (lf 5903624713299868942348) (lf 1138821)) (node (lf 10773348927599370608674) (lf 810742494416699416) (lf 909831589474156582) (lf 10773348927599370608674)) (node (lf 12175256455500754599946) (lf 1026919677798383668) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 62129856716849) (lf 1026940568519573594) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1663115) (lf 94567329153068) (lf 855766402504769556) (lf 1663115)) (node (lf 1417261) (lf 1117010363385823256) (lf 999906882167226436) (lf 1417261)) (node (lf 1761491) (lf 900819987475267638) (lf 1761491) (lf 1761491)) (node (lf 210015244697710) (lf 137997836664840) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 5570256915) (lf 136347495383051) (lf 909828289865531414) (lf 5570256915)) (node (lf 12148170899) (lf 85768349941788) (lf 12148170899) (lf 12148170899)) (node (lf 105784551419033653416149022) (lf 1026940568519524410) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3211559) (lf 1130517867088445482) (lf 3211559) (lf 3211559))) (node (node (lf 2214830101) (lf 1080983764853276683) (lf 8781397864592202580000) (lf 2214830101)) (node (lf 1597507) (lf 1116987273641410604) (lf 1597507) (lf 1597507)) (node (lf 8121098341) (lf 128651317035072) (lf 8121098341) (lf 8121098341)) (node (lf 3359063) (lf 828747002958528520) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1409359877) (lf 125353654517784) (lf 675616914617319436) (lf 1409359877)) (node (lf 30239724199971) (lf 1035926877187244056) (lf 909828291207708714) (lf 30239724199971)) (node (lf 15906463941) (lf 8855401024664405458996) (lf 15906463941) (lf 15906463941)) (node (lf 811059) (lf 9150666044325327929434) (lf 811059) (lf 811059))) (node (node (lf 139271) (lf 1116991672695062580) (lf 8191075026037589147668) (lf 139271)) (node (lf 103915460010125) (lf 1080989262411497496) (lf 1071967769371164742) (lf 103915460010125)) (node (lf 52232641372183) (lf 8486484158687564480566) (lf 52232641372183) (lf 52232641372183)) (node (lf 3350935) (lf 1130496974890811412) (lf 3350935) (lf 3350935))) (node (node (lf 10182836931262867980292) (lf 128649974513675) (lf 6272613645666841002010) (lf 10182836931262867980292)) (node (lf 103915996881045) (lf 963856088607408156) (lf 103915996881045) (lf 103915996881045)) (node (lf 7181492323) (lf 1080990361923141690) (lf 7181492323) (lf 7181492323)) (node (lf 3244337) (lf 138001864179780) (lf 3244337) (lf 3244337))) (node (node (lf 846763051944411276) (lf 136347495694343) (lf 882809991307231264) (lf 846763051944411276)) (node (lf 13490495683) (lf 900814491930394668) (lf 13490495683) (lf 13490495683)) (node (lf 131407411962059) (lf 9150566955237920948296) (lf 131407411962059) (lf 131407411962059)) (node (lf 3424613) (lf 855774098280972296) (lf 3424613) (lf 3424613)))) (node (node (node (lf 11074183301) (lf 85771235622940) (lf 720652910891106316) (lf 11074183301)) (node (lf 12416508069) (lf 119852807700504) (lf 104465416372272) (lf 12416508069)) (node (lf 7449747535) (lf 9150611980239078457396) (lf 7449747535) (lf 7449747535)) (node (lf 8121147495) (lf 131949851967584) (lf 8121147495) (lf 8121147495))) (node (node (lf 1695879) (lf 100062001020939) (lf 7453367392674450538516) (lf 1695879)) (node (lf 11879702695) (lf 7896017197248293535772) (lf 11879702695) (lf 11879702695)) (node (lf 6376087635) (lf 9150620988537844842550) (lf 6376087635) (lf 6376087635)) (node (lf 3293453) (lf 1130500273828397082) (lf 3293453) (lf 3293453))) (node (node (lf 84023517546408279781031942) (lf 981894679258415176) (lf 7453250302382673575962) (lf 84023517546408279781031942)) (node (lf 105015642841239) (lf 85770363469852) (lf 105015642841239) (lf 105015642841239)) (node (lf 6778560549) (lf 109959619084352) (lf 6778560549) (lf 6778560549)) (node (lf 3391803) (lf 1130534363252768862) (lf 3391803) (lf 3391803))) (node (node (lf 53330676293657) (lf 1053968765970890854) (lf 7453232293481722200100) (lf 53330676293657)) (node (lf 56629748359235) (lf 94566456492076) (lf 56629748359235) (lf 56629748359235)) (node (lf 1941733) (lf 1035937873914544200) (lf 1941733) (lf 1941733)) (node (lf 3391859) (lf 828759097586614280) (lf 3391859) (lf 3391859)))) (node (node (node (lf 79791760533807327459983364) (lf 94561892663307) (lf 7453277316283856453644) (lf 79791760533807327459983364)) (node (lf 32438747504683) (lf 136347495432216) (lf 909834889216999492) (lf 32438747504683)) (node (lf 12396644407632502259728) (lf 1053942375476838454) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2039929) (lf 1080990362862747750) (lf 2039929) (lf 2039929))) (node (node (lf 11879456909) (lf 117653516009483) (lf 7453205264187376533526) (lf 11879456909)) (node (lf 11216124826914795126800) (lf 8855256896282189807644) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 794715) (lf 8456241210) (lf 794715) (lf 794715)) (node (lf 3293463) (lf 1130534359360454692) (lf 3293463) (lf 3293463))) (node (node (lf 85231410240267290920763402) (lf 1035945568885194759) (lf 7453367395972985421850) (lf 85231410240267290920763402)) (node (lf 172627285393450) (lf 9150395803058917769260) (lf 172627285393450) (lf 172627285393450)) (node (lf 61029808365607) (lf 126450683084864) (lf 61029808365607) (lf 61029808365607)) (node (lf 3227975) (lf 7674512142180183867400) (lf 3227975) (lf 3227975))) (node (node (lf 11476967587) (lf 131949851967499) (lf 8781559996377811468324) (lf 11476967587)) (node (lf 40136939708425) (lf 8043600170231632674868) (lf 40136939708425) (lf 40136939708425)) (node (lf 132507192090855) (lf 1080981565830070358) (lf 132507192090855) (lf 132507192090855)) (node (lf 3408255) (lf 999903580008464392) (lf 3408255) (lf 3408255)))))) (node (node (node (node (node (lf 286725) (lf 85770966892568) (lf 8781532959386884407304) (lf 286725)) (node (lf 15235080355) (lf 85765799510040) (lf 8781415882289246978086) (lf 15235080355)) (node (lf 44535120437257) (lf 819754096684089396) (lf 44535120437257) (lf 44535120437257)) (node (lf 131407411994831) (lf 8855464093750886432854) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 13490004101) (lf 963864887586111532) (lf 104463000453132) (lf 13490004101)) (node (lf 90067113590792198824411146) (lf 1035937872303685656) (lf 114361557975110) (lf 90067113590792198824411146)) (node (lf 14027448521) (lf 963870381587300406) (lf 14027448521) (lf 14027448521)) (node (lf 140754200477880) (lf 1130480481410842632) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 11879587985) (lf 6442926091) (lf 855775198732140566) (lf 11879587985)) (node (lf 11879686289) (lf 963856087936090140) (lf 11879686289) (lf 11879686289)) (node (lf 53332690034775) (lf 1053952271081603130) (lf 53332690034775) (lf 53332690034775)) (node (lf 3162395) (lf 137999849930790) (lf 3162395) (lf 3162395))) (node (node (lf 119857237680266) (lf 1117010364661170262) (lf 8781587012478017601562) (lf 119857237680266)) (node (lf 12685058205) (lf 819749696624312364) (lf 12685058205) (lf 12685058205)) (node (lf 1108016365720846502) (lf 1035953265466703936) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3162443) (lf 6272568599774962565128) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1204359) (lf 109960223064088) (lf 828743704692031500) (lf 1204359)) (node (lf 15369281699) (lf 1026915279751708696) (lf 909818389160575014) (lf 15369281699)) (node (lf 14698537163) (lf 900818887963639860) (lf 14698537163) (lf 14698537163)) (node (lf 132507057660081) (lf 119855223930970) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 9887652997286160605194) (lf 98965375156276) (lf 6272586620770541846548) (lf 9887652997286160605194)) (node (lf 1351106279510458404) (lf 1053962166686400536) (lf 936859785918808138) (lf 1351106279510458404)) (node (lf 14430134467) (lf 900819989488533558) (lf 14430134467) (lf 14430134467)) (node (lf 3162371) (lf 1130484879725854732) (lf 3162371) (lf 3162371))) (node (node (lf 10403111059) (lf 109960491499584) (lf 909831588400414742) (lf 10403111059)) (node (lf 169328347856932) (lf 1116978477548437532) (lf 169328347856932) (lf 169328347856932)) (node (lf 14967062734) (lf 125351037239354) (lf 14967062734) (lf 14967062734)) (node (lf 3162411) (lf 1130511270421233712) (lf 3162411) (lf 3162411))) (node (node (lf 103914654638235) (lf 125351037239303) (lf 8781415878990712094752) (lf 103914654638235)) (node (lf 6644392003) (lf 1026915279751872556) (lf 6644392003) (lf 6644392003)) (node (lf 1621361844068057160) (lf 963880277863219272) (lf 1621361844068057160) (lf 1621361844068057160)) (node (lf 3162463) (lf 6125039683181291503624) (lf 3162463) (lf 3162463)))) (node (node (node (lf 4630618117) (lf 131948911722507) (lf 828747003226963980) (lf 4630618117)) (node (lf 10847144912192639614982) (lf 100059450884120) (lf 999903582290165802) (lf 10847144912192639614982)) (node (lf 15906513037) (lf 8855419039062914973748) (lf 15906513037) (lf 15906513037)) (node (lf 2023635) (lf 1080989262411497568) (lf 2023635) (lf 2023635))) (node (node (lf 647179) (lf 100059450884107) (lf 7453250299084138692628) (lf 647179)) (node (lf 8707709976289488486540) (lf 126452293746712) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14430134423) (lf 1035927976699232310) (lf 14430134423) (lf 14430134423)) (node (lf 3383707) (lf 1130494776001740822) (lf 3383707) (lf 3383707))) (node (node (lf 12147990677) (lf 136348502523968) (lf 6272631660065350516762) (lf 12147990677)) (node (lf 846777897163456660) (lf 981870487116922908) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 15369789635) (lf 1117024657037197370) (lf 15369789635) (lf 15369789635)) (node (lf 3424565) (lf 138004682752110) (lf 3424565) (lf 3424565))) (node (node (lf 2080595991) (lf 8456503307) (lf 7453367399271520305184) (lf 2080595991)) (node (lf 15369543875) (lf 8855401020266358947884) (lf 15369543875) (lf 15369543875)) (node (lf 9224444023324234498218) (lf 1080973869248675912) (lf 9224444023324234498218) (lf 9224444023324234498218)) (node (lf 3359083) (lf 7231871349203642138632) (lf 3359083) (lf 3359083)))) (node (node (node (lf 73735) (lf 85768349646859) (lf 6272640659568023879692) (lf 73735)) (node (lf 12416589989) (lf 131948912001048) (lf 7674755358550294872112) (lf 12416589989)) (node (lf 7449731143) (lf 8855491096656953032756) (lf 7449731143) (lf 7449731143)) (node (lf 8523800631) (lf 1035953267077333092) (lf 8523800631) (lf 8523800631))) (node (node (lf 2214731789) (lf 1116992772206690358) (lf 8191264177221939052564) (lf 2214731789)) (node (lf 16040452267) (lf 8855247889082935050268) (lf 16040452267) (lf 16040452267)) (node (lf 52232909840411) (lf 1080963974583681078) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260687) (lf 1130534358689366042) (lf 3260687) (lf 3260687))) (node (node (lf 117659959222406) (lf 1026930675532202056) (lf 7453277323980437848090) (lf 117659959222406)) (node (lf 9076653869361651925158) (lf 1026906485403975708) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 125909249589412) (lf 1053959967663112256) (lf 125909249589412) (lf 125909249589412)) (node (lf 3375425) (lf 6493884492663606050824) (lf 3375425) (lf 3375425))) (node (node (lf 87046201075363972919787536) (lf 1117019159478976523) (lf 792723699068698660) (lf 87046201075363972919787536)) (node (lf 56630151012419) (lf 8634112148975479734316) (lf 56630151012419) (lf 56630151012419)) (node (lf 69826572574827) (lf 1080973870188331080) (lf 69826572574827) (lf 69826572574827)) (node (lf 3375481) (lf 104465953783816) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 286731) (lf 94567328481304) (lf 1071931485487415304) (lf 286731)) (node (lf 1351717) (lf 85768349646872) (lf 882806693175001126) (lf 1351717)) (node (lf 14027399365) (lf 1080962874132086836) (lf 14027399365) (lf 14027399365)) (node (lf 8855513644349823500462) (lf 8855473100950141190230) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 106507) (lf 94567328907308) (lf 882782497476739084) (lf 106507)) (node (lf 129204227498147) (lf 109959619084312) (lf 999910180299456586) (lf 129204227498147)) (node (lf 16174948497) (lf 1035927976698970166) (lf 16174948497) (lf 16174948497)) (node (lf 2056429) (lf 1130493675550572552) (lf 2056429) (lf 2056429))) (node (node (lf 1204243) (lf 126453166161978) (lf 855777397755428886) (lf 1204243)) (node (lf 1466419) (lf 1035913683047759900) (lf 1466419) (lf 1466419)) (node (lf 69825498701903) (lf 981902372551442490) (lf 69825498701903) (lf 69825498701903)) (node (lf 3178785) (lf 1130534359494672422) (lf 3178785) (lf 3178785))) (node (node (lf 18143888236565) (lf 119856096346202) (lf 7453223284083444187168) (lf 18143888236565)) (node (lf 1564854) (lf 9150404810258172526636) (lf 1564854) (lf 1564854)) (node (lf 1108016365720846502) (lf 125352782102592) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3342667) (lf 675614715594063880) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1335435) (lf 117657073008664) (lf 7453151215494289850380) (lf 1335435)) (node (lf 15369347237) (lf 819754091852234776) (lf 8781559997477323096102) (lf 15369347237)) (node (lf 15772377291) (lf 9150485879449511854132) (lf 15772377291) (lf 15772377291)) (node (lf 1085498367919390896) (lf 1026940570264436826) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 11611021453) (lf 963869285632622644) (lf 7453178241490100633620) (lf 11611021453)) (node (lf 97318390292645) (lf 125351037239320) (lf 1071978769856446558) (lf 97318390292645)) (node (lf 1728709) (lf 8486466144289054965814) (lf 1728709) (lf 1728709)) (node (lf 3227907) (lf 1130496974353940492) (lf 3227907) (lf 3227907))) (node (node (lf 14161240211) (lf 119855827861568) (lf 7453367393773962166294) (lf 14161240211)) (node (lf 103916265447603) (lf 900805693824106524) (lf 103916265447603) (lf 103916265447603)) (node (lf 6510338081) (lf 8456503354) (lf 6510338081) (lf 6510338081)) (node (lf 3309867) (lf 1130525564072607792) (lf 3309867) (lf 3309867))) (node (node (lf 88521223348365) (lf 126452897726560) (lf 104465953980448) (lf 88521223348365)) (node (lf 14161633475) (lf 94566456229932) (lf 14161633475) (lf 14161633475)) (node (lf 1630363545429098570) (lf 8855401035659521736776) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3318163) (lf 720650711867850760) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9463472261) (lf 8455913483) (lf 7674539165976971395084) (lf 9463472261)) (node (lf 15503515811) (lf 100062001020952) (lf 1071950177185087530) (lf 15503515811)) (node (lf 129756332376204) (lf 1035926877187604532) (lf 129756332376204) (lf 129756332376204)) (node (lf 2056371) (lf 1080990361923141728) (lf 2056371) (lf 2056371))) (node (node (lf 1187979) (lf 900819990092513334) (lf 882806691967041556) (lf 1187979)) (node (lf 3288719403) (lf 1117024657037197336) (lf 3288719403) (lf 3288719403)) (node (lf 1108007568553951382) (lf 100064014630966) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3260681) (lf 1130514567211335702) (lf 3260681) (lf 3260681))) (node (node (lf 30238247673875) (lf 8456241163) (lf 828753601236353050) (lf 30238247673875)) (node (lf 1396180759362289702) (lf 9150566931048665137180) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 15504007331) (lf 981894675969933376) (lf 15504007331) (lf 15504007331)) (node (lf 3359031) (lf 138002668585030) (lf 3359031) (lf 3359031))) (node (node (lf 53328528793629) (lf 1080989262411497483) (lf 1071944679626948640) (lf 53328528793629)) (node (lf 15369576645) (lf 8486484153190006341676) (lf 15369576645) (lf 15369576645)) (node (lf 16175177963) (lf 8634103157169387765832) (lf 16175177963) (lf 16175177963)) (node (lf 3162479) (lf 8781397851398063046664) (lf 3162479) (lf 3162479)))) (node (node (node (lf 1122439) (lf 1035913685531148316) (lf 7453232280287582666764) (lf 1122439)) (node (lf 828759099600830600) (lf 117653516058648) (lf 107764891713604) (lf 828759099600830600)) (node (lf 16040730831) (lf 1080962875072053300) (lf 16040730831) (lf 16040730831)) (node (lf 16712130791) (lf 9150666049822886068324) (lf 16712130791) (lf 16712130791))) (node (node (lf 3288473609) (lf 100064887291958) (lf 693636810684973078) (lf 3288473609)) (node (lf 8781505959783715651750) (lf 819740898383806492) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 122610245001371) (lf 119852807749690) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195157) (lf 1130517866417356832) (lf 3195157) (lf 3195157))) (node (node (lf 18143619751945) (lf 1117002668079775816) (lf 101165405093914) (lf 18143619751945)) (node (lf 9076653868811560468630) (lf 9150638988642703196188) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7449927779) (lf 119853210615872) (lf 7449927779) (lf 7449927779)) (node (lf 3522881) (lf 7453115184498247565320) (lf 3522881) (lf 3522881))) (node (node (lf 10805805200) (lf 1080992562758418538) (lf 999900283352629284) (lf 10805805200)) (node (lf 98531217785703672605851654) (lf 8855491092258906521644) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 69826438324327) (lf 8486484176279750525014) (lf 69826438324327) (lf 69826438324327)) (node (lf 3506553) (lf 936849886690279432) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 548899) (lf 100064886702104) (lf 8191291192222633558024) (lf 548899)) (node (lf 55528894341157) (lf 1080949679992307736) (lf 999900283486847014) (lf 55528894341157)) (node (lf 114362699776136) (lf 963869282075672628) (lf 114362699776136) (lf 114362699776136)) (node (lf 1974385) (lf 9150666042126304673878) (lf 1974385) (lf 1974385))) (node (node (lf 1155211) (lf 1116987273641295883) (lf 7674755338759085572108) (lf 1155211)) (node (lf 1053937981860438154) (lf 1035945568885194776) (lf 107764890779716) (lf 1053937981860438154)) (node (lf 5839151171) (lf 100064014368822) (lf 5839151171) (lf 5839151171)) (node (lf 1941693) (lf 138001058430984) (lf 1941693) (lf 1941693))) (node (node (lf 5570207763) (lf 131948912001035) (lf 104465953898518) (lf 5570207763)) (node (lf 3959840787) (lf 900805692213428252) (lf 3959840787) (lf 3959840787)) (node (lf 69825364451407) (lf 1117010363385823290) (lf 69825364451407) (lf 69825364451407)) (node (lf 3195173) (lf 1130511270018580522) (lf 3195173) (lf 3195173))) (node (node (lf 1946378261) (lf 1035947770123173978) (lf 747685503771656224) (lf 1946378261)) (node (lf 21475369008) (lf 1035922479140782124) (lf 21475369008) (lf 21475369008)) (node (lf 8121098343) (lf 126452293746752) (lf 8121098343) (lf 8121098343)) (node (lf 3260753) (lf 5903651732698609958920) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1597603) (lf 6442647563) (lf 6272568601973985820684) (lf 1597603)) (node (lf 125905692565637) (lf 963869282075574296) (lf 7453277332776530870314) (lf 125905692565637)) (node (lf 14027415749) (lf 8412679166894570913844) (lf 14027415749) (lf 14027415749)) (node (lf 974947) (lf 1035947769519194202) (lf 974947) (lf 974947))) (node (node (lf 11611119757) (lf 98965375418420) (lf 855771900062990356) (lf 11611119757)) (node (lf 95119232770189) (lf 136347495694360) (lf 1071964470836248644) (lf 95119232770189)) (node (lf 14094467220) (lf 963870384271835190) (lf 14094467220) (lf 14094467220)) (node (lf 3293443) (lf 1130517865075179532) (lf 3293443) (lf 3293443))) (node (node (lf 29139004497941) (lf 125351036977163) (lf 1071939182068809750) (lf 29139004497941)) (node (lf 99517816152213) (lf 9150485866255372320796) (lf 99517816152213) (lf 99517816152213)) (node (lf 1859683) (lf 1117018059967332410) (lf 1859683) (lf 1859683)) (node (lf 3457325) (lf 138002669437008) (lf 3457325) (lf 3457325))) (node (node (lf 720662262378037388) (lf 131950455947360) (lf 936849888300892192) (lf 720662262378037388)) (node (lf 1459205866317692932) (lf 8486403088396713525292) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 131407546245347) (lf 8412697192288196706376) (lf 131407546245347) (lf 131407546245347)) (node (lf 3514795) (lf 6272631650169745866760) (lf 3514795) (lf 3514795)))) (node (node (node (lf 10000375941) (lf 85765799510027) (lf 6272613637970259607564) (lf 10000375941)) (node (lf 127005875298467) (lf 1116992771199516696) (lf 104465954111536) (lf 127005875298467)) (node (lf 5436465227) (lf 98964503003188) (lf 5436465227) (lf 5436465227)) (node (lf 1126035161941164210) (lf 1117021358502264928) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 1433739) (lf 981884780365135883) (lf 999900282278887444) (lf 1433739)) (node (lf 7449468971) (lf 8486276978811053899804) (lf 7449468971) (lf 7449468971)) (node (lf 2040009) (lf 9150611981338590085174) (lf 2040009) (lf 2040009)) (node (lf 3195149) (lf 1130491477735243802) (lf 3195149) (lf 3195149))) (node (node (lf 47832447049751) (lf 963880277192015883) (lf 828755800259641370) (lf 47832447049751)) (node (lf 105015777091751) (lf 1053928081825988636) (lf 105015777091751) (lf 105015777091751)) (node (lf 1876069) (lf 1053952271081603136) (lf 1876069) (lf 1876069)) (node (lf 3506487) (lf 1130525565817438282) (lf 3506487) (lf 3506487))) (node (node (lf 53328528777241) (lf 1117018061242564708) (lf 828753601907441700) (lf 53328528777241)) (node (lf 1613957) (lf 1035922479141093420) (lf 1613957) (lf 1613957)) (node (lf 16175177957) (lf 8634112164368642523208) (lf 16175177957) (lf 16175177957)) (node (lf 3342703) (lf 765686708141637640) (lf 3342703) (lf 3342703)))) (node (node (node (lf 13745036271621) (lf 810742494416699403) (lf 828759097855049740) (lf 13745036271621)) (node (lf 101166882275464) (lf 126450682822680) (lf 122058542874718) (lf 101166882275464)) (node (lf 1712209) (lf 981884780365168694) (lf 1712209) (lf 1712209)) (node (lf 16577781943) (lf 9150639029324633423974) (lf 16577781943) (lf 16577781943))) (node (node (lf 5436219409) (lf 109955995090955) (lf 6493974572352735019030) (lf 5436219409)) (node (lf 35737416605713) (lf 819740900531290140) (lf 35737416605713) (lf 35737416605713)) (node (lf 1126021967331803290) (lf 128649974513722) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3211543) (lf 1130500274499485732) (lf 3211543) (lf 3211543))) (node (node (lf 32437673631771) (lf 117656804655190) (lf 999903581216423962) (lf 32437673631771)) (node (lf 16711622837) (lf 7379508371979579588652) (lf 16711622837) (lf 16711622837)) (node (lf 7986798663) (lf 1117012562409111616) (lf 7986798663) (lf 7986798663)) (node (lf 3342661) (lf 828743704423596040) (lf 3342661) (lf 3342661))) (node (node (lf 2885984291) (lf 128652189614186) (lf 7453367401470543560740) (lf 2885984291)) (node (lf 1646665) (lf 1080958477025542188) (lf 1646665) (lf 1646665)) (node (lf 69826438291503) (lf 1026938369496318038) (lf 69826438291503) (lf 69826438291503)) (node (lf 3416479) (lf 104462732017672) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1204357) (lf 9060220952) (lf 6051198665889813790732) (lf 1204357)) (node (lf 10773348923200854310916) (lf 94561892663320) (lf 999903582021730342) (lf 10773348923200854310916)) (node (lf 12175328513094792527882) (lf 1035926877187342388) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7583965233) (lf 1035947767908532314) (lf 7583965233) (lf 7583965233))) (node (node (lf 1155085) (lf 819754091852234763) (lf 675621312663830548) (lf 1155085)) (node (lf 26941055131685) (lf 117656200593432) (lf 111063425695814) (lf 26941055131685)) (node (lf 1794259) (lf 8412616117599299239990) (lf 1794259) (lf 1794259)) (node (lf 210015244697694) (lf 1130514566271811592) (lf 210015244697694) (lf 210015244697694))) (node (node (lf 10134659219) (lf 136348770959418) (lf 936849887629803542) (lf 10134659219)) (node (lf 12282388643) (lf 1026906483658850332) (lf 12282388643) (lf 12282388643)) (node (lf 105785658228184424395685918) (lf 1035947767908483130) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3227943) (lf 1130525563669954602) (lf 3227943) (lf 3227943))) (node (node (lf 2214830093) (lf 1080983766665396314) (lf 828755800662294560) (lf 2214830093)) (node (lf 4765294659) (lf 94566456180780) (lf 4765294659) (lf 4765294659)) (node (lf 7584129097) (lf 1117024657037197376) (lf 7584129097) (lf 7584129097)) (node (lf 3424599) (lf 855768600722751496) (lf 3424599) (lf 3424599)))) (node (node (node (lf 2483101701) (lf 126452897726488) (lf 7453160222693544607756) (lf 2483101701)) (node (lf 56628540137507) (lf 1053941275965161496) (lf 999900283755282474) (lf 56628540137507)) (node (lf 13624713357) (lf 963869284760207412) (lf 13624713357) (lf 13624713357)) (node (lf 679987) (lf 1080983765792981082) (lf 679987) (lf 679987))) (node (node (lf 253969) (lf 1116991671687872523) (lf 7453223277486374420500) (lf 253969)) (node (lf 130303739076749) (lf 1117018059967332376) (lf 999913472794427462) (lf 130303739076749)) (node (lf 12618104422856248672326) (lf 8855419040162426601526) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3416479) (lf 1130500273425743892) (lf 3416479) (lf 3416479))) (node (node (lf 99516339626131) (lf 128652189450304) (lf 828750302701420570) (lf 99516339626131)) (node (lf 846777897163571364) (lf 8412679153700431380508) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 7181459523) (lf 1117019159478976570) (lf 7181459523) (lf 7181459523)) (node (lf 3309873) (lf 16845881414) (lf 3309873) (lf 3309873))) (node (node (lf 846764701413179532) (lf 136348502524000) (lf 909831589071503392) (lf 846764701413179532)) (node (lf 13490495683) (lf 8043744281021662281772) (lf 13490495683) (lf 13490495683)) (node (lf 131407411962027) (lf 981894678385999944) (lf 131407411962027) (lf 131407411962027)) (node (lf 3457381) (lf 7453223270889304653832) (lf 3457381) (lf 3457381)))) (node (node (node (lf 13221666949) (lf 900805696441352220) (lf 7453205258689818394636) (lf 13221666949)) (node (lf 11208532105) (lf 6442926104) (lf 909831590145245232) (lf 11208532105)) (node (lf 5302214727) (lf 1026919679543509044) (lf 5302214727) (lf 5302214727)) (node (lf 8121147479) (lf 136347898544224) (lf 8121147479) (lf 8121147479))) (node (node (lf 1695919) (lf 1026920777309929483) (lf 909808493555925012) (lf 1695919)) (node (lf 12819243183) (lf 8043591149838238384156) (lf 12819243183) (lf 12819243183)) (node (lf 6376087627) (lf 1035927978309894198) (lf 6376087627) (lf 6376087627)) (node (lf 3326221) (lf 138001461231642) (lf 3326221) (lf 3326221))) (node (node (lf 118209782145171) (lf 109957605818375) (lf 7674611231267590848538) (lf 118209782145171)) (node (lf 105015642742935) (lf 8486529180390187106332) (lf 105015642742935) (lf 105015642742935)) (node (lf 1603336999258325028) (lf 981902372551442496) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3440955) (lf 5460866824533992112136) (lf 3440955) (lf 3440955))) (node (node (lf 53330676293649) (lf 1080990363466727526) (lf 855777398694952996) (lf 53330676293649)) (node (lf 47834058006599) (lf 8486529189186280128556) (lf 47834058006599) (lf 47834058006599)) (node (lf 15906676909) (lf 8855491107652069310536) (lf 15906676909) (lf 15906676909)) (node (lf 3424627) (lf 855780695350837256) (lf 3424627) (lf 3424627)))) (node (node (node (lf 9740205138888510980100) (lf 94567328596012) (lf 104465953816588) (lf 9740205138888510980100)) (node (lf 32438613270563) (lf 8456241176) (lf 936856486981271620) (lf 32438613270563)) (node (lf 12396716465226540187664) (lf 1080963973643714614) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 25233924214) (lf 1117019159881777254) (lf 25233924214) (lf 25233924214))) (node (node (lf 14026940557) (lf 117657073008698) (lf 8191075027137100775446) (lf 14026940557)) (node (lf 11216124835161333678096) (lf 9150404801462079504412) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 745501) (lf 963880277192015930) (lf 745501) (lf 745501)) (node (lf 3326231) (lf 1130496976098770982) (lf 3326231) (lf 3326231))) (node (node (lf 85232590831888008332066826) (lf 1035945571099918422) (lf 909811792090808346) (lf 85232590831888008332066826)) (node (lf 172627285393434) (lf 810742499382820908) (lf 172627285393434) (lf 172627285393434)) (node (lf 61029808136231) (lf 128649974775872) (lf 61029808136231) (lf 61029808136231)) (node (lf 3260743) (lf 8191020976244990836744) (lf 3260743) (lf 3260743))) (node (node (lf 12013838499) (lf 131950724497520) (lf 828755801064947750) (lf 12013838499)) (node (lf 5436416071) (lf 819754094670823476) (lf 5436416071) (lf 5436416071)) (node (lf 132507192090831) (lf 1117010363385905238) (lf 132507192090831) (lf 132507192090831)) (node (lf 3441023) (lf 1071961174046523400) (lf 3441023) (lf 3441023)))))))
set_option maxRecDepth 524288 in
private def p38949 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x25c9ba93a727af4de477553c9a7920e3a9bac1c103863b749ba8ecaa7ab15d412253cd80aa022a9e4ced50d8e4f347968f0127324e1c78881f905b201ac1a482430e3e1ac43728eb1011e4f4c9e480cd01c6039c0f88eeaa7a7119c79453d1821207c29e4c68b27924f3c76e81c925c23cba9e6cf0127324e1c78881f905b201ac1a482430e3e1ac43728eb1011e03ac22e80cd27924f3c76e81c9279a3cba9e7c09926e94f36047845d0e3a1ab43c493cb08e23cac79485ad0746107a9e5c68b0a4d4f2676581c307223bac5fbc0d303e12fbe3448be917de17bc5fb53c7819a1b8435487390c360bf29e2c10f02324d6c76d53c380f600140ac53c18fea1cea9dfc09d277b11ac07053b1a76203329ddc7e50df14ee63448da11b3217bc6c953b78d1e1a3431653b58df24ece3f286e4a7631b9c97f81588e7f1ae439f53af8ae617e2769c1c703923b4a9d6c00907dd4eae04880931db53a8607b80ef1d414ea61e28562a74f3b740e38ecaa74b3b6c0e38ec8a6df025c0d7936ea7471fcc37a4ebb80d23aea9d0c069007e03b40b6939b80f64dc60668f31a6e21b22752c7d30e191b1e36393831e611b1e75286c70d221a3c178937785863cee17283909e430b440358f0f819a1b94358838f0e3e0d241214ef186920e3a76ac2e907212f4e5e9871a9d8b071c0ac4ea5871e0d249cd86c705763cc49d08ea501de019c9bb8ef1056e3c841679365072207a417481af1e1e3b149bd803d0e361aa4364807b1e7605ac1ac8ed4a6f306949ae5377a6ee4e84752537787220ba4787838f27361b1c15d8f31056e3c840fc82cf06924ddc9bc53a184d63cea9cfc7f30e354e763fa8708a7371b1c9c193998d221a3c34482c70596026c1729394a72f0b2c9cac1fd05354e4e3f98778a723116403681c9019a1b8437286a90d621e443be847d0a0e0fb29c6c7f50dc54e0e16f83908d8f1b1c79d537f8e1e078a9aec68b1dfb02640c346c78d8e0e4275dc119019a1b8437186e50d521ab4358870f0e121be40f1817f0a0e056a363c38f01a6035c9c38f210d8e0b7c798829f1dfa0a8475d805901720ba478781f9059a0d241ac8ed504d63a949bb8ef1034a06bc9ae537780d6090c38d86a90d9203bc9bf937702da001403d537780d605b40ac824326c71bec3e98720a6bb3b9c08c81c700d63b141358ea502d600f4077932782b201ec96bc6f517a71fcc3644b7f8fea1bba363c38f264e1a2c3638bd307220ba41c79377270e3c8432786431daa0dac9ae83750cca2f4434e92d3259d1b1e1c79327270e3c849c1839105d20e3c3448bf3173e4ddc9b186c70c9e190c76a836b26ba0dd41b8849517f22dfc32f92cf06264b5c3f387fb0fb54e1e344938581364e129c1d38326ee1a2c76a93871eba0e4406f82e50a563c8425c935da722043c08c935ca5f7027497d53879daa4ddc3458515271a139c773809903164e1c0878f21272301a41c7839106920b34174815d1e1e1bf40fc8243271f1ae4391538d8d161a247ac809d09c23b9c0c58035086a037c1c8538b8ffa1f263fb87c8a7131c8c06686b90dd14dd63459374a70f1a249c2c2e5052d4e0e79d938186b20e3a9bbd37707214dfe34581c103863b9c76a937d81324dd29bdc1f904854dde34580d701be4ddc2938f5ca6f34c9c76a53778d16072c0e48ed51dce4dd6093818aa6e7033439c93718fe61b829b7c05701714db606d8394a6d7034c1ca53698d1a190c9b3c3750d0d4d960698390a6c71a3c325936187aa158a9afc64b0c8609542c3535d9dce4d6e34593598132062a993c3591e751b1e3458bcd17ca2f5428486c71eb91d6617683908d8b1b143ac4207a64e1d6a102c205040e195a9a4c7f926654d1e32d93550ff34d243fc46c7a68e2f8c363933917c94d5e05684528d8f14143f386c70ff22f949aac65b0d3d4c8e991875aa6a70c4c9a8c67f06524d3e3f4934d8fee1d129a5c76b072d4d2636387e70cfd4d1e269933ea68b0e1c34c53438cd20f8c25f534186320d0299fc74707214cf60998328a6771a8c34353398cb619fa99bc20100714cd63638766a667199c34f533183ba0e62997c6c70ece0e62996c39906a24cae3b3874f8ff61d3a3a3c0df0a511b063a383990d821daa994c7f9264f1fec3a1532586220ca23efc15506a11c163ef86408d871b0c38253238ff61f9a990c6c10ea60d423cec7fb0f394c7e98d8656a63b1fb43a3531b806600d42aa531982aa130298bc2e505254c561718294a62717741ea844aa623174c217844aa61f199c1a742b583fa0ad4149530d866e048c0a5530b823e052a984c2fd260f1c6c982c7f30e714c0e037810101154c063bf92ff8fa61bea97ec0d901ba00e2100c1ff0402195a97dc47108694be620a808aa5ef18ac31a82e125eb11d407052f388da148a978c457090107ae08081eaa5df0404037841301154b8e26d92e125c51e9e3f987a6a5db11b424852eb820e0c32974c77925cf1fcc3c852e585c2184a971ce9f09ce3a8a970c46d0a4d104603781050822022a96fc3890d314b761738296a5b7080c14952d98bc21a6296bc53b0c814b5634e92d38fce4b463fd87f8a59f197c33f4185825e0612966c6610cfd4b2e25084a300714b2633f92c78c720c9a957c31506f9487e95792a30afe487a962c20305c60962961c2f9054d) (ReplayFast.packedGroup 6 0x1a4231809505a61a3c346868901e6070c316861b1dae0a7c779826b1d2205b45644f1d81e64f1a788cf090afe3d32785c7f50dad3b5e9b982fc9d5b03dc0748f0b08763ab20e7c6c7039e3b5476b85731e0d3b5e3638575039d3ad63708727019a05ec1454eab80b202e2754c09300d607e43e882890e3a2b5e3fa87288ef34ecc38f46bd80d61f420e7c6c708423b54347868d0c96190c2c786bd039e186c31686b58d124f7c73a41cf839e1af40498ed51e22190c325858f279e1b1c21082d30d1e1a3435a8ed903f21f4438d871d0d521ab439c8729051216b4771843b0c623b9407b861d1e4d1ad63478ad7039e3b54321864b0b1e1b1c210868d0d6a18c430d877897cf179c71b4779816e3ad235ac6bd039e1ad476a8f110c86192c2c793cf0d8e108416980ff08764edc5f3861b1d6a1de45cb4be78d161a242d684e51c612e5e7848e9f0fa203bc9844ad7839e1af404986b51daa190c325858f279e1084363868f0d1a1a2c3448bcf172e2f9c5f68eeb050a16b42f8863101fe10ec7848ee302f605e47908ad701de1de497141cf8d7a024c76a8f110c86192c2c793cf0d8e108416986910d161a249cc8f1303763c7475482a101d22f3c5cb8be715ae0a140bc8ed91dae2f5c0e78f209d53024c7568ea91d561f4407981c127113c76345845508d2119c2938f509e274d940f84eeb8d122f9c5f685e717dd1af676a8f11279e1b1c21082d30d7a3bac77f8f191d26119c0778f131d5e00ec35c84011e3a4f447578edb27563ba49bac1c1032203340518f2b8dc21fcc36a4f138d7a3b547758e931e324dd420083fd1e3a111478b4eeb8d12026c1728297275a4e6235ecf3b0d6a3b54321864b0b1e4f3c36384210d1e1a3476d86bd020a1de430d862d1d693b2e04b804f01713afe3448d410bce34ea75ac68b1c6634f40bc8b688ef301c40458691009e01440de46bd8d8e3c6435a8ed50c86192c2c7807108421a3c34686311e3a18746ec839107f2034c9e68f168d6b1ad41c893811e251ae601d8f4f00fe091436480170d521de41f746b5a79e1ad49cc83f71daa190c325858f0d8e108416986890d721af4795848b1d6a0a845f38bed0bce2fa275acf111d5a3ad474387d108ce3d3a35ec0ef01d23a1c0438eca8d733bac07b80e91d6d1ad61fb8ed50c86192c2c793cf08421b1c35a93ad27564dd435c8ea11dd51ae621d82d30d161a2435e86b901de3a2c74f92e30b5a38c235ec46308ce3d3235ccf110d161a2435c8f071dc23d343e885ad0e3e34ec71886b102f64f2235cc6bd0fa21c8c7a786b91d3e1e0475f46bd8d161a2476c8f090b5a0e8c69d8e3107de05ec3c180cd0d7a1baa7a7c71b0e461aa435c86c90f023d3a9baced5275a3c44321864b0b1e4f3c363842105a63bfc78c8e9308ce03bc9ba843b1e360e8c1f787790f021aa435c86c90e4601fc0038244a7931b9406653758d1e1a343189374a75b025c34482e5052e0e5415b835904dd4dd675082d30d164eac76d8f191e3a3a4c233861d1c6634f40bd8f55819a1b8437286a90d621b243be8f4fa75a01fa35ac3f71daa3c44321864b0b1e4f3c363842105a61a3c346868b0d121ad479584150c62186c4f08e751c6634f473e85f108260e441728edb1e323c5c0bd839f1e9303341f786e51e5b1f943be4f1385ca3c4a795c3f7082a3baa791c7230f5e1e02775c0931e22190c325858f05a61a3c34686311dd63c8c3e8871b0e3e1aa435887390dca3c9c30e8f4f1dca3d6c23381c901993c9e3448e751a7a0a0417e4f2381260b4c3448f0b1db23c3422e861d039239d469e80cd05021ba439f82fc9e2301ac0368f069dd7024c169868b0d123bac22e861d1cea38cc69e828105fa1ce435486e10e3603343e8817b1db13bae3458f0b1e9e1f442338eea8d6b3b5436386b508413bae39186b90f020fbc1f983a309723d54238852a8d6b03dc05e804f012e0b4c3448ecb0d6a105478e8f0b05ca09140f9829a9dbb4e0479c4ecb817a0b4c35a87d127023c0a3e8c1f904891ad607b80f3018602f439186b90f021ad49c08f348d6b0fdc1f7839f082a3bbc9778f4888433b543638f0100d60b649e993c926ea02ec07186b500e23cec78881f90fa2013c2108f2d01ea3bac04583f70aea091439186b90f023ca41f7839f25de3c9a75fc3a307dd10860fc93cf1dba3afc38e87230d5a1ae421087811e5e11b49e9806b0d1610ec795852b09723ca42bf83a307e93afe16c806b27a91f469c0827688434f4c3c4843b1e5616b427384208d6b4dd407180bf27921b1c76a8f0105b201ac7658f3b1e2207e43e88e9501da3bac9bc8ef11dba090c08c87210d6a1bec0ac816b1d7e3bde0d781e88fa33b5436393c91e763c8c7808f1103f24f4c16c806b0d221a3c346864b0c8609ac31685871dee15941618575048a1c7c35887d127ba3cb430c8be90bf24f7e1408d3ca7bb1a24222843b1e4e3cac2ae85ad1cc14f66327864306d60e3a9e5c3a3097a0fd29bad3c9012e3b5478086c727ba3cec788839101be4f2c9ba93d8a79707e416c806b27aa4f3c76e93d305b201ac38f86b10dca03340e493cb1e5d4f76344809101263b74788935b05ca4f6e019829aa7b34f4c16c806b019a1b94358871f274e0d241ca82e51e2207e49ea53a780d61a24121937b03e63c44172829aa6eb)) (q (ReplayFast.packedGroup 6 0x3b0404780e90086028436b86d50fea1fcc371873b0e4e2ea414d80df059a0b9c21a82fd1e8e3d0430e84631e86033497081cb1e892ea6759808f1e4a3c54167828903f207dc7828efb04ba3cca17dc727260a0bea5c5c6910d1e1a2404d8097058e224a488c31726e63b7c3258f3304ce1a3c2b293cf0c9e190c130836f0d122ea44888b8b19a60c24670859f0b3a328c26b8ce292232444178831517320dfa5d4c6890c96099c347856504c2190c5d48d89061236642c8858b1b212e661cb93350eb524463448b9906120c041c88f330d12350c32586430d1e098413385651a6616442c58d3a862f0c5c9c18910862f244418b8edf19ee3cca78bc46d08e2113a67bd3cf05e2193c321868904c20dbc63e8cf7053a3b2c9e783971d9a3c54782876905aa0d2c9a68f1692230c5c9b98c911e4a1a244888cf692274d3c19349119e660bdc179829d1d964f3c344891312223b3478a93a1053e0a847828efb1d6607e4135937705163a64760872b270e05ac3f286cd00f532469b98ede8df71994286869e862f4dcc9d583170eb61fec3b386fb1e4a3ccc1338efb072e324237dd3ab1dbe4f3c766829d1d963c5413e83170eb61fec3a1829f05423acc9bb8ec102221bec9d6c313064d4eae18b875b0ff61d0c14e8349062a4eac9d28ecb1e2a09f478b8f051e664e8612e82611df60a7c7924f1786924e9414e8ecb1e2a024c7998f17053e0a8c7928eb304da3a6407e93cf1d9a0264345868903164de401380351dda070c9d0845501c210d417093999e82118c7a34ecb81321a247654f179e66026414e86891df60c9c13582671d323c9478b8eb305423c540fe82989e2f03bc9c393cf1d9a4ddc760811102d61aa478b9398a7570d2476f93a5a6de0e52765c29900664d6a648c64b0d1e1a242b28c9106e2308410b8d88862f0dfc1c08317062a0c4c13e86fba74a4dcc14e8edf1d324f3c76693ab1d6603e47659377034a3b047768169279e3b3407c8ecb034a3bb40e193771d8201a40ac86f50df61fcc3e986ed0e424e649bd80491e0a097c77d53ab85460a8477d82691e494e9634593731dbe02649e78ecd27563bb40c5937902423acc76080e502d64e929d5d3cf1d9a03b40b693a5a70e019c03d86c90d961fcc3fa871b0dde4dec78293991d660a8c1508efb04b63c929ccc0990d164ddc7608139031a061a9bbc0990d164dda9c3c0990d1600ec01e8eb31d824dde09081a903114dce1c8936f85da0b7c0e74f27862a0dfa790c0fb26dd3c5e37787f50d953c2631a86109dff192c32186891deb162c30a4eeb88de0382774c759039d3b261ac83949d7b03e47654eaf82424d6a750c0711d413ab63ac82f1039d3a861ac81609d0f0c4c7504bef851203349c68728972f1fcc39349e181360b94344829b03e63c823a2c0cd0d7f1de49bd46b58fca1c7a358c7110d5b1f9436646a980d61d12210c069019a4ed40ae41cf9daa1b1c345868908420b4c0e786ad0d523c247638ead013a01a478384671e763bfc049838f06920e4406f8435006a4d6c76c81c70232033437286b10df2057425c84bd0a563c32354c1cf1daa4f6403586bf0d5a073c363842105a63b54347868d0c96190c5f7826b0c5a161c354861b0aea0e441728f1b0d6a2e5a354c26b041e01ac169868b1d0e15d43548eeb0456186c73e89e11c6634f463085f11dae0c4c0bd8ea1864e081c1bf46b98ff61d6a354c5751e763a1c169861b00d639f44f08ac30d6a17c47498f191d921aa40b584031dd23af435c83911d5e034c77b4bef8d5a108476a86c70d221a3c346864b0c8618b42c38bef1e76186c2ba82c31dea1ad47754bef8c961a3c2b286911d423cec161861b17de0a7c1528f191d5e15fc731855d087e3c5a750c6910d1e3c4475093771dd53a8614e829f270e3c6a743c0ef01d23a8421d8e869de7023c15280a48d7f108476a86c70d1e1a3432586430c5a161c79386890c363c1c2b98e748d5b1b1c35685ad0d7e108476a8f268d5b4dcc77986bf00d61b1c231809508420b4c9cc9387275a1ab477481c3019a1b94358871f0d523a4c1358ef50aea07d412246a980d6070c06686e50d621c7c37086a90d9205b403d800727a91ab63638421039e025423186bf1de64dcc9cc93ad27564e1c9e2806b05a63b54347868d0c96190c1c880d301be0e3c1a481e9031a1ab49bc81a31d5e3af41528ef504d618b42c38e930c3615d40b58ac28d5b025434593a51db6033437186e50d5a1ac438486f902fe057427384b90a563c7a9d6d38701c603cc0f88ee8a7574e1c9d681c3274a4eac77453ad80d60b4c9e353aba70e4d6c0908ebd26ba063403582d30d124de41c78eaf0692010c05086d50dae1aa4356871b0e76092417e85e50bd22fca9ccd3731de61afc03586c708c602540e7842105a61a44347829d27323cec161826b1d26186c0778ed703864e949bc8ee8a6e71afc36381cf08423b549b98f3b1d914dce2d68f26a5c71ca47a6d3c105f93c9e347868d0d12192c321862d0b0e186c2ba8e749de73b540e793d898cf014498146bf9daa1afc7814745807a01ea35fc6c71daa108479d8eff0b5a3bcc1c7837506e21a3c34686890c96190c31685870c3639d46a18e8118ce4ee42c98313073239a43b485650d7e083c3a283269de71b1c76a8421039e3cec77f85ad1d8e) (q (ReplayFast.packedGroup 6 0xe541a480d9274e3c02a03c0df01b21004181809100ce1a24a128f15053607f47828f251df60b44a0354278c6a1832a12c47301be1004181809100ce1a24a00d3e1019a1b844cc87f30ada1e44306861708fd4f6606694250dc52f3e04b809d089d0c0e5e7830305ba0e42788c3a328013b760e48f44979f3ccc130830293331b943f2877d27ee3d02181d38306051de63bc80cc932f0b549bd4303813e3b747a1810b132e115418149979dba3d0c085809f132e3d142368302932f3b747a1810b013e0724788830397523cfc75c8f050d16192c32186890afe163c4cb89991c62347c71b80e10bce0b6c7198f1506060a045e74ba98d120b845d44f119dba3d0c782809100ce11ac2378f411e7e4fc475c83a30afe033437287e50efa4f6276ecedd1e0a3c443458527013e024423a84711e7e3ae47a0857f0746509c9fb542f8ef650b63fa87889dbb115422c845d1dba3d4a788cf111e7d50ae08380e0a853041c0f44f5980ce033437087f30d9201fc00393889e23027c04880670d16192c321868908b21004a148edd27e2163c7a28f051d7207242bf80cd1c6e38c437086e50bce1fcc3f287910efa120c28683ed07e60e741d1941b1e223d62a14c40108b2027c04880670d16192c32186891e8a3c140e494291d724fc42c7857f019a38dc71886e10dca179c3f987e50f221df4241850d07e550a622c809f012211cc7a083a3284e15e49fb54278ef650963fa878908393d2e7598f4b1e29508e06a81f0a8431d6475c53b5819a4ed40ad4f098d1a1a3c3448d3b85da3c2204fc09f0d1634ec293541f8d16507a786c0cd0dc21b943f987e50d921df478683eca83f4b847a1541d86be0e52a0dc68b0d12506604e8434a82f1e4423e4d3b813e11c406f84e51a753afe75f8d3ca8270b4c16c8f00a81701cc16e80e0a7671a34347868908ee11747a992e985d63c227abc40708f93c7e30e847e9e1b002403f4ef58af21f4276ec64b0c861a241708ef4813f027c2708f571ea23c7c9748f451e1a3b747694f0d9eba3c3416b84670122019c0fc857f27114ba607280f128153c7e2708f1f1e763d127a5c2db27653c3676a8f0c9e8f0a841434f2f86920e52795c09d0d161a24235810b282610d275cc6c71e8d0a1e01d80a4813f0244033868b0d12027c2708f57013a11cca0684351ea23c7c1ce83a91e9601041fe92e91eb610ec75c80e51e560b3417082eb1e5e3c3415081f9050e01fc9c8c6ad0e553cae04e84730d161a2421a802b1e561842974d39108b203c434486110c2a185c2b6847f25d2503aa0ac0ef08be4fea7abc4e109ca3d5a9fbc45700ce0e8c9fb540f80ce4fde20083ee9d6303bc0728eb0a7e703bc232857927f53cae04e940e813f027c795939185da3d12795c3911e89027e0bc817b0122019c04f847727220b3417082ed05ce4fdc78a93f31e4a039401d82a11e5602829c8c09f08de1a2c34486112722027421a848f282700ac070539189ce34ee1c88f40813f0244345868f0d12504c04e8473086a0e741d48453013e34ec16682ed27ee4e4479f4d3b8d1e1a24a09809d0d1611cc21a83a908a600ac07080fd1a75504e27387591e8150461af858aa81f123c070540d81361a24173829b006e1a2c239843499ef11bc32586430d12026c67b82e71de94e4607884012721501e066803f280d502e75c843b1eb54fde7a28f431d66139c9fb46eb8dd60332a04cf1505ae3d1aa03c6e10fe61b2403f540582d6056aa01c06702da056aa00c5ad08454b9e29892e6a7ff1fcc3c8847ea7fb1ab43ca53fb88063d560338f54a7f31b8406653f788763d029fad3e11e294fce2328f3ea7e33d1c16c8f04a7df15fc3e85389a71209129f6c147096d1f763fb87dd0c814f9e03393e6a7d703b49f4c06701054f9e01f807aa7cb05b407682d1264d4f8e2b68614a737019c9cd53e1859e3c929eec0670082102403e53d988060fba9e1c53109054c9e03393c30f5e1c8c1218013000e4c9a9e1c0670da21bf49e147798ef209229eac2df07294f4e9dd870aa71b0064066938d0d554f363d7872ea72b026c9ca53c785c218529e2c0df09214f0603884cb02c51dd63f28774a77307f416353b7823e3a823c1c7650f054ece04b868905660a5a795cf2b01994eae37180cca5cf033424192e70dc14e86170862aa69f026c67b53359a860e6a358c6b103c14cbe35686d8a60b024c1434cf78d1233da7a6c7fd0ebb1fdc3ae4f318fa61cb278ec79b0eca1b7a755c72f0f5e1b726c8c09701fa0aec7554d438fd61daa67bc20305c60a6a35bc7af0d6d32460668f3100f92ea631286108f471fdc3d1475ba65e1d6a3f5c7ed0fd51ba637480cc97173b7c9e78ecc92231e843db88028e4f05a4194431786260ca20c3c31712224dcc64893cf1d9a1c9c77681c300d23c945c586910d161a240c58187004e00d409081bf17523c5467b8d431e8e364422a8463086a3d026c8c2cf01263c726a1ceed1d9a190c344864d1a7611bc23a8f431e8a3cfc2678531097a37ea69dc68d0d1e1a24070861101fe18d267bcf251e2a0b3c04980f317161a2c34480df086a3d0467b82eb1e0a3aa40fc856d0512182c39486171e9933de7928f15059e024c0798f4708c64f1a5d4c0b71d951c9e5c593cf1d9a01a4792868b0d12062c0c39379006600d4090818d1d66) (ReplayFast.packedGroup 6 0x1c7e08081f08d6f1f943fa87190e3e1cec10f82450837164417e4187a79e34ec0ba8b8b1e0a3bb47928efb038603cc9ad81f505a202540ba8187021e048476080490e464e24122841b0d6d1c8e2bc8f3e8d6f006435b87229d33027c74c4ec3822205a40ac4ebf81321bd274bc09f1d2d3ae603792f89a7701a40358ec697532ea404f8e9904ca3cca5d4cba91dbd33de04d92dc97531b5c345868d0d1e02447a08f051e4a2ea475c939919ee4b84a0f863101ee34ec7618f329a773ae4782864b0c86163c79f8d3b0afe05ec75f4ec3813e3a641358efb03ea0b440358575271133de7618ba98d162ea478280911dba3d1423084e71e66027c74c864b0d1e09ac76884111e7a15a467b8efb1e4a1a44345868f1e2a0b0c14f855d1799104602a84109da33c9404f8e9904d63bec0fa82d100d61a3434786891e8603dc9c4856d1da20b9ca134ed19e4a03dc77d8f15053e187c76b4ec39e8a139c75c8f250c96190c346868f0c5a161c30d94249d6f0b9c30a4eb39ce2164c73e4eb180d6091271cc09b0d221a3c3449397052d324607b845b01991b9e37380cc975311d429349e18c3e11fa4ccc41308951e2607393748deb042c379c46d01c11b5e04f8e9904da3cca21ac30501c1073e3e986f283170b341c8409f813e4dbc1c8809f813e019c34586890f123b7c7928b8b01324f3c0c589e1006600d408781210dae3d0421a8f3f01be1154239846b08e2073c14d94091d723d1404981cb1752033236bc09f17163b7c345809903160484760816b0f1227849c38187012a1b5c782934f1e2a4fd42d68eb90dea4e6c0e58f4508ea4b844cc46f588be3cfa36bc095013e2e2c76f868b0132062c0908ec102d64d740c6878913c24e1c35486cb0fea1b5c37a81c31dda4de40518eb28deb1e24792809f17163b7c345809903160484760816b13c21aa436487f30dea1b841688095021e019c066815b08aa118425c852b1e892ea603386e10dca1fcc3f287910df22f9c7688ba91eb52f9e2008f1e93c303b407793d71d611e2604f818700ce1a2c34487891dbe2e2c75c809903164e1c01a81211d8205ac4f0809305ae16b47a084351e7e1154235847117ce3d0c7a28401039632424f0c1cf05b63c52376c6ed02751e2604f86910d160b841818be71dbe3d0c04c935d0316009c09089e1013e2e2c76f868b0132062c0908ec102d64e1c033845508e611d47a08f451e7e0e8c3c449e193c20382718c0cd27fe1b825f3c09f01da03940788eef1d6e4de47724ba9897a501476149e181fa041c0df4789880212f403e83ed0d7f4e4c364430388de2ea20e7c09f0d161a2476f8f1501324f6c0c5409f813e3ba49c1809f839e03bc79286bf013e073c07883031e861a2c32586430d121e2416e8f2b1d723d0479f85ad0b0a15cc71847898d7e027c0e780e501e20c0c7a18eb31d7210ec7a085ad1e0a3ae4345864b0c861a242c78f3f0afe38c23bec7710ede0e6a35fc1cf01de3c940e780e51e950c0e181846f1752073c0778f248607073c0788f42839f0c0c35f81cf0eb21afe35f8f3e8d8f06340f446bf8d7e115434584650a4e3d1235fc3030d7e073c3ac86bf9e7e38e45f386bf13c2024403386c706061df49a793f5019a1b8c3fa87890dc21fcc36a809f1e863ae47888f4108763d1c7594e39a80e1df25f3c6bf13c20244181877d269e4fd434482eb1e8611bc30a856d27f63cfa3becf3f0d7e278404880670efa4fc406686e50fca1c7c5f38f0527de3ae25f3c6430efa192c2c793f10d7e2784363809f0122019c34586891e0a3c5475c809b0afe38c49c48e3703e6179c14c829d1dad1df635f89e10efa3cfa4f0d41f1db91df63be830327c2024403380cd1e0a1b943f2871f00ce3bd23bec77d19ee3c523bec6bf1e851b1e1818ed3039e3b4c2f194208d7f0c0c346868f08ee1afc22a8459276618d422c845d1ea61a2422a860b0c96190c2c546bf86061afc0e7877c8d7f1b1c23b877d05da0e5435f83571e691afe1818f291e120bb41ca83490122019c23a8f071ea20b440e489e1019a1afc78c477d9e7e1b1e23b8303013e1a2c32586430d1a1a3c344877d0c6238e476a86c70b1e34eca128f010afe2f9c7184e399c721a2c7ac877d25d24d3ca04830328023c92974c47706061a34347877d0c62027c32586430b1e3ae47928d3b8c3a50923bece3908ee0c0c346868f0d1234ec18184771c722664345877d1eb3149c76e49998d1a1a3c34492e88efb38e420083030122019c344899927c2033437086e50fe61f94364877d0e3e3c147ac937b00fe020c2b68349001218541f680db097205540b38ecc93333b4c4cc82d11e09266671c809100ce1a240668f15281a0b9c9f189989da70c0c7924e3988ee0c0c04f868b0d1a1a3c34493a7269e3b4c76a86311e4a504c76e8eb91e2a11c430e8f410b5a38e2a09c303274e4d3c7698ed51e4a5024a00c4010122019c06686e10fe61e4478f8eb89da74e9c06f847528023b74a0e8ed2a803037c1c8847301be1004181809100ce1a24a0093a7280f4d3c78a53d987464f629d3c40108ee0c0c04f864b0c861a3434794070c62163ca098eb9284a18749d38f24a84b1a2c3448e3f1c7217bc71953a780ce3c049d3857f1e9d504e9f894130d8d501e06f8475280e0e4476e540781be0e44a0353a781be)))) (q (q (ReplayFast.packedGroup 6 0xd241ac8ec72216430c7848fcb01de05ac01e8f5980f64b5c7624f57888a48aa7a9c2ed07253d461c780829e9f1d3c3a14f4b8e321caa784c06f01f6025c167826b23ba0a7c0fb80491e120a243958ad70e321cec10f82fd0aba03dc7a3d225082248aa041d25f010649127a1d3711dc93c4678881628333066405046e18d963c2c051436d8db2028a041d21d0dc2020c1a4836c9e830a2439586b5132d0db60fc82d106da0a2415090888dc31b8492f4f3f82da3b12370d245243a0b44370806b01060d240498ec31ff245d48df80ef0faa07043548997224e43649c786e9023e4f04371c6e325513c4633c83669d8703ec0f846e1a4be48740418349248a07e416889970e3a2b5c370828886db1cac35a824286cb0d94324836c9d773c8c1f7448181ee1202754c1c91d750bee16782fa97cf01ac9c4477980d61de23fdc0511d711fde07b8be68feb0254a0a47f385a24fca3f6c06d1e9d1f960788f568fc7116c9e147e1812a3c423edc46127951f660e18ec28faf070ca0147d583864f923e9c459281d0a1e04782868f9f0b54754407f80ce01fa03dc06700f50206033808080fb019c03e424380d6090a052c08f014902a604780a88513024c144417f812205fa1f8c06d07e10fbe03683ee8143023c050441f812a107a1f6c06d07d90fd603683f487e701b41f9424780d6091a125c06b04950926035824882bb01a40ae415b80d2056a0acc06902b1107604a841c8147023c05140a7811e029a145c0930515108e04a84228e0b1fb4382479f8fda1e7a3a9c7ed0ea51c0e3f687028f7b1fb43de47338fee1cca357c7e50d5d1c663f287188de31f9437847b78fe64fe2353c7f30d4d1e1e3f987ce8ee31fcc3c3476f8ee21dba3b1c7710ec51d363b8874c8f6b1edc3da47a18f6e1e823e6c7d90f991e163ec87848f7f1f643df46bb8ff61aea3e3c7fb0f8d1d963b287d68f8b1d943e2479b8eca1e6a3bbc7650eed1ebe3d787d48f871ebc3e147ad8fa61eb2389c7d30e251aae3fa86aa8ee71fd43b947178fea1c5a320c7e30c811e963f086408d771f6c32045038f4a140a00cc6bb00311ace35980188d5f1abc00c46ab8d560062353c6a700310f76076806707b9265e03589969d8b04640348ec482fb07040be4f3d81364c52798c09b262d3cae02e930c856b026c15a45c78d12171a12cc07304b10a6e04d829a8527026c149429581360a5214bc09b052d3ca604d92da8533026c14c44f58d1613d22e5c6890b9513de34584f689f31a2c27c44f38d1613ca0b3c07102cd022e037808a8173025c05c416580e205920b1c07102c5172634485c88b9b1a242e645c58d1217120c2c0990309060e04c8182831302640c444fb8d1613ea5c5c41917153c9602a92ee9e3301cc9624ea3813e3a8a74fc09f1d3d3a7604f8e9c9d37027c74d4e95813e3a52749c09f1d253a4604f8e909d1f027c7474e8d813e3a32744c09f1d113a2e04f8e8a9e2b111c34c4f098c36187c917922b0e370bb477546b180de115407082ed245e119c913408381061ac490e47099e02436217dc2fb05111b8e232929e8d5303cc089816f031e00f435446e18e3649ca358cf0121b245d43848ff924be491403881670d62072426592a88d6300f4077811303f20244168806b09964a7c06692a887bb1ac403d40cd88ca03349c486e10dc61fcc3fa86c90d5601fc1ee80189e0f03bc01e81130d513c167bd81951edd3c0608f816082fb0244089818f02f93bee2a880389deb0104777c4b524953bb6222924a9dd303bc354c6a90ddf1b2c3fa86ef02751cde3ec87369dcb03bc354416180e205823e8c06b0fa21ca62bc92648d6f01ac39586b70e513b7e15090809dbb3b740c8818f205d3b7682f819521753b4e13590649da315e48e44eb585420a7c832472f8a6248b2041c083243a1c2692f870924891c6e14f826b23e51c2693982d104d647cc14f8ea90af24a7a383c5e108951b962bc913087bf4774122c26b2425020e397921d24be45d49228ff9224e020c0b6816b1da246fa041c3df038e03bc0fc809105a201ac04182450dca46fa122c0fb03d1020e12290d900d606340d791bf01061b360e380ef0d9a1f9438886f989fa078a041c0ef00f6010494c8083088a1be49534245823203bc0fc809105a201ac01e86a90d921fcc353871b1d6a006412283e787ce4a7a1efc1c701de07e404882d100d61c1c8df816d07be0634372c6e51d520a2439587290fca1fd436686e3010603341f0929e8dcb03bc168806b012e0a7414f91f300b202e407f92a70e121f9437280cd08b24a7a648d31304711c260b6806b0d9a020c37cc401253d1206648845b0a621b843f9870f0f22079c17c848087bf05b408c81c7012201ac0bf870b0e121f943fa86cd0df21b8c04183df28051c1e383816b1da34364763c1af03d91c1e08c81c701de07e404882d100d61c1c144872b0e521f943fa86cd0df21b8c041815b07bf03341ef929e8e0f03ec0778091012e0a7414f8f2123e6436402c86a901721b240c687f30e0e05fa760c465226134ee1f392648e5f487492f9175248a3fe484482d1012207e4077803b05421cbc1444ba98a4e14a425284f88e1b3cc4386472f8e5e1ebc36e80a497174e0c0c3478f8eca1e3a391c48b08951b5e3f98706830f3ccc36b8ba91e823a64132826b030e) (q (ReplayFast.packedGroup 6 0x265c38e8721273a4bfc0bf815d09b6144c25c852520251e9602b81f901720e3c14e83491e8117ae22a81f9053e1f3c971856d0c2e17aa242c1f900d60b3c0498f0f05ff11648044199a76e015c045826b033210541fb81f90f4a03cc167871d0e4a4e7c56b879b0e720a2414f91fb0c3e12140ee82fe8f4b07e416792e8833309ac07981c103f201ac167809303321ba45f393cd05120a7c3d24199859e07e40cc8289053e440c8fc92dd08ce0d248fe5313853e4c4a9b7c29f25c54bbe0f186b10e2126660ad93d302fd17ee3d785fa8d671154872845d245a43a20bec17d01a603e47bd86b302d23b247c846b381a60e541a4835925ba3e420bec1f9059e1acc0be8289053a0a7c4cc8f7b02d24dba4ccc1cd009e022c75e826b217e06e40b4838722060d640b384d506f105f604b80f3038207e403582cf01261cac56b93cd0d6a4eac121834902fa26647bd81691f2201c40b384cb26e2404c23490149333013c75c417d83f20b3c39586b504860d2403580f30126070456b93ab02fa3dec808816908b63e44420901282fb0b3c39586b50d7a09ac0be87a49083132c0b3417d859e1cac35a86bd03f2090c335872d1d4a1c6407981c100d6024c14f82fb03aa1cec089816902fa01240bf837b043e1abc1a8853909363d5a359c097039a07e403582cf01260664144829d053e26643598fbf00b202e422381b90d2a0e1c977884114f20be4564862d091248b2359c4111d7a09ac8fb818d217e47e40258113073e073e09d81cf0d65266614e81cd13323efc02c80b925c306e434b8695070e4bbc53c82f925c14bbe2e585450aa608e24ccc1cd009e022c75e81b90d2e26620ccc1f9059e4bba066c24503f20b3c0cc80ef019a4e6c9cc905ea7373c4c041539985420a249e686dd050d4e5e03d803b21014e460fc939f26f33cbc121535d81de07e416787cf05124b8c395859925b503360cc80ef048a07e403582cf0126020c761935d019a42ec8da93b726f243f406980d501fe071c08c91d1072a0d244cb871d0e424e3c9ce8ad725fe1ba4144815d08b60a7414f84b923a6463c295833b19224e2626d93889e2b4e3c78a53799d86020c04982cf048a07e40cc80ef26ba03349bc90baa71306340bf5379a76e43f408c81c700ae03bc0fc806b059e024c1c78349132e1c74390938f273a2b5c97f86e90512057422a829d097202e40c6817f09b6144c9bc53878d0a0de2066c06b022600f40b590fd236a0d640b384cb2392474c0e480cca6bb3b0c122808326ba46d49db90fd1de24b729bdc445238d4de629591d2a6bb3b0c0cc8ed1231e016412281f9059e020c85d81131dca00f436486cb273e2e5c5bf824305120d2414e813b031a4dac05c50dd840208e284bc34900fe2f4c4cb4f078d5a01fa76fc0ef1dca01ec02090dc9da303bc167829f25890b16162829f1e0e42fa162c0ef03f20b3c9628289217e1cac3568ee48333091416780831da20b1482f8fb1054203a40cc42c5858a03dc0748f6f212e1044848908103f20b3c1358eb520ca0a24026872b0e32157410f42c583f201ac16780931dbe3dbc15087cf05124b8c2b6872b15ae4f3430b86b50dba090c16283491e023e440e393ab08aa17ae2f5901505da184a76fd35d1dbe4dd43e7535d84d64d72768c2451d863b429bac57925094dc617680e108aa11d437481c920254dbe9c08f90a6271adc1445291873e0fba768cfb126260a7c76887ce9e0b15d47a992908333066498942c59ede3c141628f7aa6bb04040f4818d262f07e475a92e3059e0a243e787a51e8e1adc30f804d212e104484842c580860282160c2c50d2e0b02977d2ef0e554c562458634a5c70b3c9718288a627463c13591b4a61b1ad43ca52f98ba61a62977c6b525d33bc412152e18c6a2b2278ac4650dd13b3e7678f1522714b764cb93631d8948b617680e0a3fb3d4c8fe47a58af247e239dc57921bd0eb63d087a4848b09148cc80f301060eb47e5873b20de0a840c8803b01421b6490986ad245a01ec861816d276e442a39dc73b24254b6e35693e8a5af1ab403d473ba45a430c9db873b22153d5e36286408e7705b4079873b053a0a7c8ee833b19220634366807b008212d491246cd823205b40e086c90dae1b340bf4c9180ae052c05c803301fe324239dc16d00ce03cc0e082cf0126064c96b800700820a24912872b15ae1ab439d93ab27d20bf423c8f56a5af0704079816d02321be603d86c90d9e1b5c38986f902fd4b160fb803f05124e4403d522d81e6063c0b781130ddf00f41efc6ef00f50eb6122919901e60b3c04183ad20de0a840c883df1e8f01140fb8eab81423aac14443ad875a4662358c6f102750eb607981c1075a430c358921285f7024c14f81f705f51ac607c8097059e024c13593b723ba442c14f81f700d20a2456b86b127550eb60799213059e09ac8ee829f03ee0124144872b15ae1c6439d821f05fa15747a3424581060eb41224f5186920d64885816b1d89091683780e905420b3c0498f5123ba4b1486181950086028436c86d50d5a2e5c144800b048a3f2c03d816b2426442c1ac8167099648b491381c908ca1eda7a3c61f1e8d4b160f88109096a11327a8c0e905420b3c0ccc04503ee0a249e686dd03313c263b78398875b3d440418f0924250eae1d683ab0cad3d6e0e487b69e13) (ReplayFast.packedGroup 6 0x45140fc82a101d20a249e686dd07d20a1c7d143e984d607ac8a6818d1e8d04e612282d100d605f40418091019a41d48d280e907d23f6409c848522220d640b384cb24a649340e487f2890b02440e3816b218e4f4483a803b24a212143db86c900fe101c77744859e36115422d8ba924a504e61f48fd9007603a478d82d100f61b2c3688f0b16fe1f0c359911106b24edc0b08167218e00cc00f810f025604a40ca813901420c9414e82a506f2478c33e86710472195c2ab85610a8a492c24284090c2e169a359c03b00f61b24048806b038e3d643db83490d664f4492846b388ba3d4c92a43e981d20b4413581eb23c606340fa82a5008a0afe05086d90dba1c6435a873f043e106c7584245a2aa0914902417d81061ca40be920b22ce48dc7f282bf235a1f4435983e924cd3a861938d3ba69a1da41cb43e98fa203b40e083e900f61b2c5bf8d3b222a4edc8658113031e04ea69dc0911923046464843e980820fa2648c2d503f201ac03d86c9273e1edc3538d3b0d791f460b7816d21964edc88a46b381da070404886b30d92102c9f446b385aa01ac3db845924c90afe8b3923727023b1c88a90cb02d600f404881c7057e0b5435980810dcb1b249cf87d08d6710241f4c44524c50b1607d8490857f03ec04b926701e20b54035807b0d924e443db80db23f105f63948e9f010605f4902915d1fb201ac168809101de1acc86393b72222071c08c8ec7234a05b43ea8349058a49441f491e30676015c9db911101de0b4403586e50d921b2c9d187b70ee6056c64881f3002e001c7509387057d3a8611c84450aae492c20483b899234e7c75883eb24991b969ee8eec87d305b403581f527ce00fc36486cb0d564e8c9cf815b1d620fa492642c5a76e44448ae81c701220b14372473b89f214aa372c16d0f6e1b2477a807a8d674574089803d0d6646940c7816f1dd11ace359925101fe00f48ae811301de0244168806b270244440e3816b1eb23b941a486c927461b5c3db815b09723d4c92a846924a64bcc9c481ee8d6703bc8ae809105a201ac16293812222071c0b58f42858b116492642bf857e0af434c42438e560e3c9dd83491d8905f616280ff1e821ca40418f0f01e605f47d18243215e4edc878816d088a32448be417d858a03fc78780f31e82020c0be873b0d6605b49db805701fe11dc372829d053e02e488181b5088a0cec767912f270e010420490968dcb1b943e743e181e607e403582cf01260a243e7872b15ae1ab49d5807b27d201041f0844525611ace9db80f3088a1acc8978c91a5c24f7239dc1c101e603fc0fc82cf0126025c39d816f02da4284038835902ce132c87390df08ca2f9c2bf871b21d11cee0fc82cf088a1cec76f42c5858a03ec7a0872901064ae46488fa323063a8485793b721e205b49744ea181a60b3c0b792bb1dc9324616280fb25723d04041817d1d424edc648816d227212d4897804101c6034c167840b257601fa648cea11da24394056829d276e034c64891031e5e1f52648c33b19213a860e080e300d60b3c0498ea125d205bc0b690a106b2059c25c90df08b2100478652e981c6034c167840b27d24aee9c886c8a57303348a250e5838203cc0fc806b059e024c14487cf08f21cac56b86ad27564fa41f092ba9d431aa487242c59e821ca40418f0f058a3e8c12190af276e43c4359cef10fa9090e0fc82cf02de00f47728ed10d921b2c8a6939f172e2dfc02c82430d7a0a24145866b053a3a1c18a80b906fe06343af81390ea604441a842c59e1e3d043948e9f010605f4359801f00ae016475082c502de05b48504479859e024c14492e30e562b5c35693ab08f24fa2162ced1058a063c85f46b38d664edc0e080f300d60b3c04992b902da44e4205861f1c62116489852b9a76e03cc768935d053a02e40c681b5257247ec881840b0d9a4fa295cd3b701e60cec97093e927ba102c95c913908921f5434c8349270d4b860fc82cf0e771b249cf92e88d67070407981cd03f20b3c049809725c205bc0b690a100e21acc39d8be6a5c34d7414e80b9031a4b841624f0f9e8207e41678729010603347d1914503d23b1c0c690af270200f4878816b02223b4477286c90d962e5c5bf828b1d0e04e2394c7291e1e482c91b82d5009e03e4045841104d60fdc93191e924ca15740268579073e4dbc35e4f0f8e52013c07c8f0f240a0b44045841104d60fdc92591e3249a01342ae81f50af20e7c758936f8e3a0eee3b983ba9e1f3d04787826b229a45fc14f85790f9d3d0612291548e53020c7a0920b24ce025c03780f923f2459c048923705aa07e49b791ad038203d43948be6a6df03e40f85269897a05728fcc45508ba038417692689e83020c7a0920523f249428fec7b726fd47e607b915d01220b44035804f01f201bc04b808b07ee187c0f891a5038238c422a845d01c20bb492a4f419e1e45548c181f901ee09ac8a6861f26dd3c3e03a817c8f4b04fc11280388e43013c0458415019a03cc0e0824503f20b3c04985eb8bd64dd45f345eba51a1164942448594f20be4564417d819a0914041817d01a603e407f901101e607040fc806b059e024c17f81998dd24e3c9bc417d81060914066817d033203cc0e081f900d60b3c0498f0f090a40449db8f9102323a7c16785eb1f7e0cec3d2818d036a111c34c93870692))) (q (ReplayFast.packedGroup 6 0x324695d80808da303c406086d121a64a3416f80c127221b2401e8081250a0ff4222927c8da30b7c9c886c927021b4401e80811da2324489883fd088a44ba768d381192244e2368cc9121410b160bb872101da46fc0bb872107d6020c93980f1254e4364089803d1da607e405d806b058a016c94c840901021b24353839f253d0b1604f80c101c6111c16286d103661a6431480b706191b4606080e301720a7422286cd0aba4a62162c0df05c20c1495585750d7a0b149c783f70da20202384c16309a2022a0bbc08302ee1c24768923d22ba3ba486393b722220b7c13391e3007e3b7a764c2df1d913ba68ae82df1dd24e048884ee9807a3b7e7978f589da305dc9224b978c8a1a1a09cc139048d1c6e18c833e8e1305dc0418fd9057f09b491e417787d6020c39082bf02ed1be622d87b6857f0afc37c82df05aa4e4436493968df30b7c13382d525764f9c03d803b20c90afe15f86c9273e3bc44cb42bfa7ce01ec9f480410df2102c15f46f984ce47dc205844523f505de8ba83eb010605dc07e8107211246fc0c882d5048647cc13392728c4700ec20383e58dc201f21eec05d023e0cec0a541778e420fac16a81f901060f741f29089007601ec36486cb172e3c2c145817701450f9637682d503f23b4479090d9022600f403d86c90d962e5c5bf828b02ee04ea1eec08307d61c841f283dd211200ec03d86c90d964e7c785899706921c6c38443dd81060fac39083e507ba49ca1f3c2e1061a1764311869887bb0b5476883e7237e053417886f921b2015c05c818d07ba3b7c7694ee58ba6172a76fc2d503f24f9c364939f172e265c35e828b0cd60dec1a8932b072d0f761ee8267007e47ca37cc113007a063c37c43e785aa07e4049806b1e424364089803d00f61b249cf87b70d4e0f9c35e471b832a028a1f2d1270e3649cc08c83e51da7099c8f943e585aa07e4049806b007e4f9c36493a30f6e1a9c0ad83e5253d3b4614e82bb258a47ca390c08327061c82767cf9127023fb2762c1910486099c7df4eb58a8a158a755c1c1038e43f20ccc2d503f2024c035819899230b7c1c6834925b91f4637e938f132d1cbe13691708e53189435b47219ff2020c13692728e37071c89346ed838246fa1f5c08322aa02a47e586ed20de1c6c072803b07d5189e31486270d311c6e0c6819128524662376c08301fa025c0548fcb22aa481437691990e36487416f8721008200f491284b521851c8607681c100ce024403d86c90d9e1ab49d1871303c61c848858f2f1e7d1c8603880e108aa4f2416b922f08f20914397922a8e3703b407e818d031e364486191dd00ae02e414e92c505ae48743ac922e8ddb484c39080a91f964554041871b035e430c089803d0dda45549d1921d05be3d441c64721831a1c6e04180fd03d102a605492128dcb0b7c37a46dd8bb21a62366c1f705123d2c10f46b78c261844359c54b0b951aa61cf83ec8bd717fc07040a984da020e054808324b112162328be689031d94392447980e21c6a041c0a9010648f21f4ceb1002e0fba1f0c2d10aea186c2fc424585da4bd20f5c5450b9504e679183f2819b152c2c54083815245c412281f905a2020c1508289279a1b7407480cd0322029a041c0a922e202a484080cd038203cc049824505a201ac054808302723fb40f5816f02da434c88e811f02c24f041a4928f07bf265c78a928483d707040f583df223a03cc0fc82d100d60f84946844524fa010403d86c9273e265c35e83491e090f8608f80f3012611e424093c1251d0f7e0f580f307be034c1f0807b008212d493e43e185a24aea1efc1eb00ae070407983df07c20a7405c818d088a1b349ee927c87bf03cc94690e5053a02e40c686cd27d2100494242bfa4fa111494641eb8d52434a0bec1f9012610542f5413981f21c84054c08302fa04e49059167246e41f404880a9235a070407382bf1fca1f4401d81eb21964edc648911483d71f440f542bfa0fa482c16a9167235a0644073824304d647a2121c2a31e8d02a691b916720fa02a47f280e50076090c86584b524c60b5420486e500fd090e0f5816b270244520f5c195022600ec07283de815348dc0fc82d520fa09ac0f591e9031a01141518289279a1b74054413982fa020c12282d1027203cc121915d209a07e415082890e561ab415f90af276e43c41f48fa3007605b403d43e981e645740fc82d1209a0a84144826b229a011435b42bf81e6066c02183e88487090c15f9075090a05bc0b690c7276e4442242c03b032203cc1f5c6e100f50bee189837c857f0b440fc82bf0076121215fc6a9205e4edc16880f30122070481f8119057e010484886a9096a40ba15fc16d00d601ec36493a3273e1edc3eb86bd07d6424a121c0f3048641d47ec819104d60afc02291e2857f0b4413591e303ea0a9415f4243848607e407982d105f61acc7b742fb83f203cc16882fb0d670a840c88289279a1b7405342fb9da603cc10782fb03aa4c5a121c0f3039a090c3598eab0e524edc81f819104d64c5a755cf6f1f22010c9db8f7a848707e407982d1048609ac75a93170f9e06442bc90928e530b4476e87291da6010c13590be84873dbc150824305111ca614f8f47009240ba359c1f901e60b442428f6f1da607e41689312890b03cc0c883e985423aaa09cc24505a205f409c915d209a) (q (ReplayFast.packedGroup 6 0x3c8679087c0a4cf08ac1a3526581b2035c04e809b0c8a19bc9265263813a026427b52598cde1a1a92ad255131e14344d252558a0e14544e45253933e16744ca52518bae1a62926c5cb0b9a173c309524b8bfa18b2854d0b521520644813523d8f7e1d2291bc22f058148ae18881370651489604b80990379482e98e93aca3cb0a8c14f9078a1671fa49a693aca14f418415091e4a0af0a0404d90a720ae06440ca90b2a0af429c04b809b2046063c82b520581ae02741ca8186a3f719b43ef51f993421ca604e80990e5147de2ed82c6a3db0a041c185b123d31f343b050a7812e026c04c9043227a066c853472188be1c828e8c0970132459e82d9166a2bb19848e8505ba2ba42dc0ca905aa3bb1d743a851d3a6421ffa8b3d1672281471e8e38350a3a30d4433f91c78d8a1fc28dac491089d46b62f39178a34b027404c9199894a13e28c7cf4f06a1460e3308315265945f604b8099037545c601681608e0b1c143ff5167a156066c824515d831e0644814463b8a12240a25fc6370c7612fa105c2090416195a8aac463074615fc1fa514d936250628a2c09508c21eda89dc6630d3910f621e8698a2730b6c157913783fa0a4a898c37b0fb944be1cc87690ed64d343f592c8a24f014c045511d8bb218b288ac5a10b3a37626e8c5970b36164c6e851118a76157a776ceed2599111e22383eca217042407d903086ab44dc2ba9108869b0d3431c8354a207139c20e50f19d4a1b6c05150e98d621b62873d2d70db143962ee8562a1bf174c2e350d3825a4d62865c6ab0d95431e03493b4a187018401c50bf8a9a42ee33b8656a15f03540698610a143119c2b983eea12f049c0b2509186320e1c1a05081a63a1daa787c2810bce49224f5c0b7037d279e115833e9363129427a49818bce1a72486c9b1121a3c3c4f389eb0122024c1c08763100a1bec2698980a0fb1a8c36e506f8a6e16d2832c5cf0d31417e23a8612a09b1a8c34c503f8bae18d2790c74d064d13ae28a84ea9e1f3c3c3f4875d1e41405624f84b69e433c84486501187aa12da7f2c679099d3f2e33c83689f7f0c441a84fa386320d0a7b7c42f09f13d661ea85689ea313e47a5c12103053d1e3af931d062d3d0e28284f49e83179c2d94f3f8a8a1712790c09101260e0278dc42f09e53c5634b86950c553c3e99c89ea9e1b1dcc3c94f058fd219fa77acef506513bee0a284b69def15242a380389deb18e433f4ef1893e13ca777c67f1ddb350c1cc4ee9828e0d1276fc2f905513b7639b87609da70c4c1c14ed183fa0a52767c09501263b12764c7eb0cfd3b1629d85b49d830b941ca4eab80d61e04796938f2792003c7584c91812a118c3db4745812e03ec070472f8d2e112a390c3a308061afe1f786bf00fd1b8e08486f28da301a425e87db26020572314c04101de102403f45218a961712242c04107fa0fbc223c6bf00f90fae093816087bf1484162c4a509e50afe093818283d7178422841998a9618420bec619275d02a60968182810717440f54081853e07dc97140778106020403b82bf1fb205dc8d2816f02da48f48639111276e491203bc081010602a40be80e30e4203b4078807701ca07c48e8905f236a066402b8447013e0b54133918f058a06d434c86290d0a1a92162c0b9053a1114366855d238d06662429381237d05f6040817d058a06648a2816f02da45c485790f1276e45d20ccc2c502fa02a416a806b0126020404186d119221b8c7628199023e4edc0b0928f236a0d240e283de83333aac16f83eb02da44ec760819887d70b540fc809307d51b8e0418081015205f416286d11d921b8a376c0b703751b8e37682d500d6024c397811f02c20d2437187449d930b140418081015205f47628c90819b184c06686109d8f154c77d4ec5813e11b45d44c91a7061b4437682d503f201ac049872f023e05841a493c1254e4aa422d86e9271e4a7c2bc824a8e5f46fc0b691268e53127c27c46d18e52121476486d08e53434c0b791b48da343640b791be890b121487e816f214112160b5816d21750bfe2aa865682fb02a40408083058a05f47d884851fda3e8c17f82d503823fe439782df088e066422a86d1202a119c80446d185be1ca217fcfed20220b5417f80fd0e5d0bfe16a86d103820bfc397cec51edd0bfe74f82d503f201ac04982ff27561ba456b938f05120a7405c81b507ce3ac42ba90148da3015c02e8f6f0da23efa242cfb11ef605a47678ff887d747248e98579039212120bec08304da45c404180a902060fac136805101160b540be46d18322090a1f5c72f04d2040c16a826d0da23b741f546d185aa013c045817da36a07040be43eba102090c8f640a9810202a47e582c5233205bc0b692132186442c9db921c858b020c0bbc10703e103061c3833e8103020c1f5817701c6030416286d11fb203b407291a520ea3bdc04091e304ce48f2040d0c7007a07d492684030af202045e98eb08da3020c15f82c582ee030407183eb01061c8407680f101ca0b148a29183209a1b4477b90ae8da300f48ba82df272245fc364808107fa11148be42c582ee1c8407280ed01c60b140f8905e858b05dc39080f101da030407183eb01060b143688ef723a246d4133918f007e3242368c2c502ee1c840768ec7237d0b160bb872107d6020c36882c499230b7c648840926f5) (ReplayFast.packedGroup 6 0x52c7b6818d0356023c073804701460a4c7d086d51fae046436b82d502fe144c3c447d180de4f3c7d780731f921f44310900f0aea24e23e8c06f1d3a4f3c7d786990fa2134c4bb882c927301cc2c48939135d3f1e1fb80dd01a21244039807100de11941fd8fc71f1a4f3c0e584bd0af23eb49bf8fe10c4a1624803943f135d4dfe2bc82d101e63aac1fa8011002e4dfaa24c4d9288f127425b52b390763dd403792b2a8833dd441d806f2007400c800840520154ace3d08fea93a74e444e950e180e619d42c5500387fe400a84fc3fb1f1920ee204883a9efb1b2403d484588164aca41dcf75080649ec038912d107605b4a20483b81b620ec4248375071a4a5a41dc59b0b46168441f884510763dee2eb92989eeb12d48708703213e100c037846500e601c40328f7d1ee23dd421b8f7b074615e43ed877b285a107426d84e727fe3dca870c3ff213f01bc84f84b521c2102c7bc544585024abaa1ac0710ca21914267541f8bd244ea84fc7030a0a10dc25a84af09e6427a9fcc5071311427e038909f00de3de49e790b902da20c441a850910994fd67bb90d108024352015c0dd01b600aca0d8391030d4e46013801b070a0e240a54f7f83f22f9a74fc2d50d792e2e13d92ae93a7034400d943493972e2c74f47b3a36e10048d947a187f63fa2381c703103e26fc1fb84d90b3616844d7941f13511dfe3f4934d26491c0e037942913a6207c3818f7d0f423dfa006c77f1e5a4bfc9e4800d02b51e861fb806f09b2508424e84b7086e3dec03780731eea3de486d857913962792381d3f5103e274ca1483f701ba0344039806f0f421c0c8058feb09224f3425a84d927221ecc9fc47d180e601bc7e480711f1e036c013801b00520ce40a58379071206ac1a482931f423f5c3e89312a72301bc06e80d107ee402c24893cd09b212d4039806f1f921ecc2ba900e8f43274ca14881f0e061e849c8943f8bc601cc2b993f98b1224e641f81dd12714e461fb80dd01a201bc9c88491287d4e461fb881f00de12d426c900720064fd440f93cd0f65401e1fd90068f67037406d807300de009c00d80290c4a188434c833902960e249fc867904e608e49c885630a8a18523d0c06f13a60fec25a8fe88e0714d43d987eb0e0605cc424867f0b36196441f85a10f41510e2a185649397166c2d089caa87f12d4801c3fb200550f664886c8a56b140443949d393a650fc1fb881f00e210242019443096a136495a912d099205b49c8943ca87f274c2018409287e510e25a9441a79e4712a1fc409103e01c425a912d02da21242cd883e93a7100c4e950e3a69a0cb286dc3a308be03742b685290a4e12e426d940307e9274e40f80dd00e2427c871840921b6274c2c68529283e4f3c85c816d287b2124a1dc5a11075274e2ca859b07aa274a2c6c9e50b420f544e545898b1a19142c45439a23205b48d8543787fa49faa1ac1b5017150ce3138276a863102c7f5542f833643a2825d04b2286065482e504b8336063c82554298816504aa13c07121f650960b590b8a8431274808541f8cea4e42a0ec65b0d35505621785c4a8270ffc03780db07223fdaa07c4ef0a4d50260f88faea80f178405b8452a80b07d49bf5403a85e1072a00c3a308394ffe0139358a7f30ce41bc53f581ba01bc34585271d454fce06881f1216943a687480a2a7e34f6c7f553ef8d820c5a9f2c06f07fe3faa35fc017000e1afa9f1c07100de0ffc7c753e18bae158a85ac07100de42d29edc401080e49ea9ebc6c927260fb29e5c3ff08164032960c40125113a861888ea0890b0e7c24241998b1606642c6481f81ba4f0c40f50b5a13642d47bb807100de43c60b48f88a16b01c484d806f1f51426e85a816d02de426a85ad0b502d643e2802d0f102fd207e40f84d72796134c03793cf258240347da9231096a40141fd939aa5834b040b691cd080625540aa8375119d4f2e40f8071279e4f2c89093d382da46e29e7c0d103e14f3606e80d10bb212429e5c06f1fe14b06038913521fe100c9cd523180e201bc7ca8fb502d23dfa914d2c1245215cc91852c18af215d4960481f903e4edc06e80db072649dc9e1c4d30a514ede06d807300e20e441b2481f903e21329dad33327670e5c9d7c76f1009207e039806f06ee0dd4408881f102a0c44333869f0ffa20149a6876f064e4e9c1cb49eb871227aa9d3c20f05e209ca9cdc961104e0774492497792ee077449447a1a72220ea3abc7a10ead4e66038806f22363fac0b691b2a72f01cc038831906d54e4603993898a86162a9a1c669075a4d0a9c3c6cf0efe10041f6800900f94e062e085c30b094dfe1688be68fdb1fb4758532d838e4cb29bdd32b07314de6328865504194dd616c8eb09e0f11f47838794a6e3013c07c808aa6df10741db87750f1517362a585cca6bb181c2a58584a64303540698614a62f044c0ca817e89db13b49ac5313838e04640ae52f580d2072c37452e9894e18ce1d8865684970b54125462f8c5e1a4c31952e183523d2a1efc42707bd26660e38119031e05a44cc52dd896a114a964c7c70e854b1620c85aea57701c40b1802d01c14ae624e92ab8cf2195a953c5af27161a6a94fc42f08a14a662a18562a51f0c740a18344a51b05040df43d38712178405b82c687830f041e980388d67027404d86b2a4fb3f0c90783fd2421))))) (q (q (q (ReplayFast.packedGroup 6 0x13aa770c5d92629188e07586228fc703d43f147e188be1f823edc06d0fb51e2622b87889db7010c7f0428781ca0a1a76cc091012a3b8c77080931db64d3c76c940d1dce192c3218f6c9e7f174479f4f2985c63ca27eec05904713f4e1d484b69f773e244854f938afe1fb27c4c09101263b4a7c2c47505ce03827b6c57f0b1e24327b4c21705551afe35f82469e7b194c2c54f2f8a8a17442b24f0d81de1fb274ec65506d5376e23982e70b82183a3f6c6bf0fd9092e0fc824a9baf16742cb8d309ba319a432f86651cfd37362cf85990b463992648c9771bba17946f149778bd2179c6eb486d8b22167c2ce8dda908b374c6e88dcc89db04bc2764835893e13d23fcc65707561f662a780388f130e8420e460d84063cf2305c12f09e24d622c6c04d080a15741dc451388e2503a1d3c5d30aa210b42e2436d83f6096215cc60b01be18320acc05b017102961db8f0d08f901960488119038e4e32014c57f26e9006e038806f014a006c0148403279e3e0a014c01b0806144c052807100de01947b0819b039a00a400d813307ee037406881bf28523e4c9e6849100de01c40398f851d121a6431085890af221b2032c06f014a01c400d806527c63e4a032c06f00e2111484f402980360fec9e7807100de029400d851301b601cc032802908063e147c181591f1a504c7c98445086e3d847c8804308be0e8c7f086d50ee2107420f84db0b524ffc7c0878905aa0a6c7c3415981b601c403780290126023c7c382b91ec102961d38513003602941b6816900de4f3c0ac436d814a006c28983f706da04cca23436d86da1362052d429014a006c289807300de1fe43ec816b106a21149e78fa70af21632422c16b07ee01cc037858912ee211422193cf1f6525de06e80d100de4f3c7d98621092121160b58835095e01c4037884512ee133c9e78fb3086e436c7d8497787ee05ac41a84d8927313d4a0c48458056034433b936d108a07a49a28378908b01bc7d5483580de4f3c1ba936d1f551f6600d87d909a60db61b6881e8ff3144c09983f702d21fe426c8849284250ea3fcc7f90a5e207a3fcc51302d220d23ecc84907aa50ea3d0c7f90d350ae615c82928e071c7475846fd833a078a377c5fd0b111af62778188855f070c07990c6847b3cbc3bc415987f63eb2052c0a50a2604cc9f940a580de0e9c05293e51fdd029603783a700361e84289806f00e20e9c7c4811100e63f0c74b801b07ee03740688065088a3da402184371fda117c1d1849102b23ea405286f7047a071c7ce897728650296047807300de3f0c06d8065005250b478586ab2566107c0fa8fd30b523eec14a829d055e02940748fdc847b0e9c037851300e23e2400d811101ba056c25c84bd0a523fc20acc043011e04440e18fe101ce1b6436a93bb0d5e1edc11e8158874f100c00d436d897a20b21a5c1cb097a056a00dd3cf00350af617c839a856b102442242b184ce15920d9c1b30d31006e37e851300360ac401e905d01ca0ad41b6905d01ca04cca13834a856b0634825802703050ac62058409239611148e2401b85620ad400d86fd0a2601c4899811102de03b437742b58036144c013818d031e0ac40c191808563102c37e401b8036070c37e851300e205bc076803d081244b403d84450d9640f47858fe080371bf428983f701ba03449e6849100360ac415a82bc869700f496b42bd82de03b401e806f1d3a019434c86270c42102403d86c90d963c2c7f0907b212a423c16884371922424a15ac0dd01a20fdc24893cd088a10ec0b780ed007a01bc74e80650d32188415e82d908124ac4a1e807a85631bf42898073056241b4222840924450ac60388073221204440b780ed007a50ba00dc6fd0812006c37e851302de03b401e8073056241b48738fe08563006c37e851302de03b401e807b0d963c2c7f082b1211e10dc1a542b181b601cc037802905260ad41588272869705bc076803d00e2019403d86c90d964e8c9cf8f0b1fc240f4849907302221f5c3ec82d525661af41a59145092e0e9c9a1401b8dfa144c0b780ed007a01c4222843b003601ec3658b7f081244b4088813a857b102495b401b81a2063400d80b9031e05bc076803d00e601c4032802705720af40c1917f2296456c8bd915321de0e849f3811125661b2a37ec06f00e23e3c2898703279e3ebc0e1811102d2056c37e873f0dee0fdc49c9429201524e60378faf01ba0344248861712723f8c021804b1eda11148004fe39e1601bc0388f8f022201cc7e480651fc23db4222900108763f8c8048fd707424aca7f1c0d1003602e414e807300de3f241598fe305a203cc17e4fe183363f8249ccf0b00de01c47c78faf022201cc7e4813301b60194014818d13d6401c7b6844508764004804804b074224e4959c09303f21aaa803c0431fc3039c0514fc784ce3e862a18f798bb215927bac6f10e1525de01381a7030524e61498fd69077010c073942e90630f542b187d18ca212da381c513097201bc0388f8f07ee034426c881f0e06402ca0481690a6220d2381c4b900de136440f850500e23e3c09993cf1f5e05a441a85071062127c2798437096d144e1fb80dd01b60344039807100de0194013801b00521c0c7ba883b288212449e692b31f8e3a748008f8f1f923de40e593cf1f5e1f4425c84d90d0a1a6419c89d32722) (q (ReplayFast.packedGroup 6 0x31b2abcc6672af1190610b866728d65504188874d09ba190234dc66512221a6aabcc5e72aef0be49d95575a75e1a72ab9d44f26d90cae10b832b222155c633a86570fb315343ec47238bb20f24391551b8a9e546aab7c4a12acd55b696885150d3d55ae33281552666244648884c0aa8f1bec9f3d3e70ffd3c8679091108c7b1ef498e832d064e04cc31e9547096d55a69659567878612daab2c225046200e2ab1c67704aa55862a6858aaabf122caaec5d908a5556e3998768aab3129c2a694a0aaaf129c85f55559e3a11f2aa9c5d908a13c163308f04aaa30e646a192ceaa97199c3368e0086e70dccaa554818bce5202aa7c6e70f5a1472a8fc0b3037d45ee8bd951f1cb955360ba81b8aa97051c1a0554985f2544aaa3c3b50abd5516284850d1be1550e27e8e3eaa834ccc9948632952314242868a90a9bf1424a6f526d8bce0be49364801900254fe29d85b0aa7b13f4715553ba67a1f72a9cc4fd18314206998908106511c069a68700a6ff121c9bf553783ba289aa9ac0d50a514b5696a867eaa670774512553188ea148aa97c12b02c954b61198566aa57129c32b552980b606f2a93c5e726d954963318daaaa47191c27c552185ee0bcc373477d8efa2012a8fc5e51ca554762f386670d35546e127858aaa33150c2b355178cee162aa8ac5d70ad5544e0ee839aaa23175ca32550f80aa09ca85dc5432175543611a856aaa17177401180b307b2509aa84c3110cc20d3aa83c46d084e112aa82c4710a5146d604b809d019e03648da5503a832113a413c01b104d540627e8aaaa9ff196c330865d19bd53f60b18364a9f715241138568a9f3050425b54f78a7a17942d854f58b46166463154f38b1616141298610987f53cc6258507187d53ce2868509186553c62d18c2aa9df033c0f8917ca9db03542914ec383723b0c0de5427a84e1142a75c2f9072d53a632f86611955539e1d98038a9cb196c9a8541d8bce5072a71c25d0d0d538633b82550a86161a99ec4930c7e4cf2a6fc50d1abd53762eb904ca7674ecc34e54db84ae162aa6cc5dd25ad4cf699e84b6a9af177494cc3d52531535675e8416a9a7534c2ce85a31b9d534e73485a11bbd534617c82171d41533e02b80b8a99b178c31654cb8a022dbaa09c509282553262808aeaa56304dc0ea92b0a98f1a8c302858905ba18b2a62c2630b11530e33b854f0cad530671684fd1c9152fe02b80fd017152f628a85091bfd52eea5d8e2509fe2d6aa5dc4fd0a022d3aa5cc0b307ae114aa5bc1a9096d52d662184fd18992b7e56f8ae109fe310256fc4fd0a022b7aa59ccc509fa32eaa58c4fd16a12c7609990e296372c6c27e8b1ca95f14bc1cc54ad9d7a114aa55c5151bed52a66c194a78a022c9aa52c549044e1592a51c1dd1431528633a8656a47b48f4888549f8cee09541b7549d98aa526e2808ae8a93311cc317549781e65012a4ad2cd1dda1f9c2979132a92707641cc5491893e523e030948d80ba12da9c5c5ef28c24e2c89d548b8bae51a2a39c2f128e55226a30938b0bde198c34d4f0586221f7478252c7a63a4b1a3e1c7c30f01521e286869aa90b0c2c31a548398ba1654631523da47a0cb29d0d3a10c6952069d9936ca78f4f1c31a547f8cee0daaa3ec54328f719dca2c5479842e244e48992cca8ef0c2c07054758d464d9aa39c1cd073510d61858434a8e307640ea8a38a6cf19cc9b3546f842e2e0aa36c2f10c5d51ae10b863386220c9a1d7c3af0c6551a6351862aa8cf510c2c4825b0c5d51961079442a8c7085c19654618a7a17bc2d7545f8d0e0984316545d88e60382a2ac31128a90cae91e832aa8b70bc4161545984aa162aa26c3092899515e1d88554a8ab083c1935453861218d2a28c6750b09513e7848804a89b08bc161544b8cb6198c732544180362582489c311122518c61768630a87f127ca0c543d88d61242a1dc31706520c4463d543383b20754557542f89fa2a8a871d0e30cfd50a60a08038a84f506423584529fa7027401c814b1fa5424e8498b1e942b076450a54138a1a37b2a07c1d51dd950362ce859f1bc150261eb8efaa7ff1d7c9f3c65b1d914f96090814aa7c7006c4b64925803624929e6c3c9029612da9cacde71cfa16547385391806600d414d80df28314e1e7a6869ea6ff12340705375a66a19fa9b6c6670d394d26099817503794d161d89418a62b402c17d4207840e0bea974d3290d394b5e1e59298a56f049c0c452b382121242958c6c12649488e2398610a3cb4ba4a0c51818a8645fe33785849bb3179c2f78dd8a2f7179c2f78e4ea1c7438c3f4515b8952195a8a9c5151bf13f96254815f1fc938ee71d8e56a29742041cd4e3b8a1238ea8a2c509243d44ce96893329c6303dc7184ed39da6081c9d6497792ee377a896c06108a50f361e684528eff1dfc96648018f9a200434e511583b23bb2884c3d9046e15a2877c48b0796105a873c59b1c85436e3ae92ae9153006c45450a7845e15aa84fd395059542561178564a127075c53a485f8036217a847c1dd140941b610182e30535417618382caa07b3c9c805cf4d0d393c1e0788f06a00f199c9a447a584621e92800c0f1270d3f8e8f290a68da3072c368417d88ce05f23fdc1050ff51fde22e87f69de701147794fe180d64aca7b6c59322293b9e07580a29dc70b7ca1544eb892a) (ReplayFast.packedGroup 6 0x7740ec8a0a94df29bc0eb8b18ad075a0c6c28a7f03ae2ca2b41d68316ba075455c568383ba076450d50bd8ba242f2b40c06900d60d4a381cfe10e05579e9dd86af092e579ab3fc11f02c959f622b847eacf7018411c4b9786ee08ccb3d833f0d2e1a545cb8564acf7192432986870d261592b39c14721211c16382869ea73b1a2c82647a98a3a05fc9ce87a886e70c641b9565b84aa19dcb2cc54b0b0d594e21984f2aca31ae41bf558580c257a29dec6672ba53c361688f0ca3a7199c8e993328213026408493bca60b0e8c22f806d012a071c37593ab0f1e2b5c785841d260a05e40534f1f81ee3c7a00cc78300311bce082806f0de54fce22f83a307d949a608981c102fd48c60e59268a12b17542a29094a17b15142e34a01acd21da24b9c2f12b09255611c8272929b03bc03f494787924cf247dc65f26a522f60999014915722f44558961259e1fc43b79547109a4cc44a648ab917a22ac4a381331312196c9a988fa928f006c4aa896109fa25cc48dc49f2cc522f645e8985103e59644b048bd92c2006cb2d9673117a2584b3d8a00917b22f4b3980dd0a52258448d9653128d428e038923121fe42f40b690a2a1ff05ac0b790fe928f2584068807103e2251c91881dd217a05ac87f491b92c2207cb28837527e522f64b088bd2cb2594a45ec13312c2207c50088bd12360c5c3a192d10df559ee45e9679862259de0aa96758cca474c37d567392c22124b2e881eace314044b0565980365962494c4d112513bbe32c8eeeacdf122c1e48416acdb083c139566b8222126426053d3a2424f4c7f84ebb88ce07d475d56698eba5996189837ea6a30c4cb329350accf0c5cb32c1332cc70f2425b48538a02214ab30c1751e4d597e21c8416934725844d1850d0a1225cab2ec84d0a1a20b2b2dc81f2cb3135cb2bc9550a1a25c2b2ac3cf27c1594e500850d13095946468850d11d5510600d83d521df164c4b249c582d20e624dfd211097a485a4dbc07300e226be329864506d526a69a68313267a1aea4b0c07312c226bc2c485e3288227144df4961a88226fc00d896100de164c2cb89a921de26da4e2d2d51389432e865807ea883135ca20564f862a0d3ab26c6772a2e194c1b7559f8a8601ccacf564b8bbe1f442b456498bae4b5ab23c20b053540060b49000ac0f173cb035645816e07aab21c5d72a1944262f09108ac83177c8534f598bba3d62779c0e91de54a7e2e9929eab63177cad853b180d24ec2996c1c126593aa60488ea8801b01a40064ebb8afe3aec01450018386579a3ebc407008201f2223c16d2002100497f87d7002a0014223514ba2960c5ab1fc309045609e2b1ec0510115279e1c289e6ac77158ca5283c0ac730e1496c5637870a1a62b1ac1091dd558ce1c492d8ac6304dc9a8562f85c250aa9e3d3c70c5558b62849332ac1f175cb078387046615943298ee8ac1f58642eb94a507aa4ea42b58563041e19443298645096e0504b15803900e2036c1c896252c1d58ae04b809d08a158a604c809d09f1589e34a8634ac4b0da412e836eab8356e4ae0562389fa3722acbc099012e033cacb562186265772b0fc3050c0a18bab0ec6470c9204c29d4c5472751586e14082faac33175cb0bc3db2a195856329864506d1584e9ce86caac23160c32b560f91524f8c00d8913119d580e24f84a326b156c62a482290ac9564e1909358a97b52f4ad88e24aa57129c1d952e98cf254aa6e8cdd12b2504fe1c381bf037604fcb0150f1a5d24eb284dc28107010a9e14082a69f53426c7d490f11eed4b2696485b0ac1b31942cd8c30ac170f542295609853e0e5ab03c5fd0b8d581614f82faa2b719d48ad5603813200e2b00cf290b1157fe34a81bea6434c8431755fd9fc648cc83882a523bd57a604e95e8abf71a543165499a8323ab624494989d2b3a547568186abf311b429455f7850216d2afac6470b1556560c09594abe70b6c14b52ab894a4aaaaf8c2db05c2171aaf7c28106f957b603085629dcf011c77355eb83fa0a62757c1bb1d5e06faaf4c3a90071579e088815aabcb0b9414d55e3ab8a2df2af0d41b030d577e0b1836aabbb1b0419355dbaa0a13e2aecc2ed0c29570eae18bf8abaf199c7df55bf8a8a175c79f85cb03fa56faaeac31925553c4678883648f671ecc7d455d38c663d3c7df51c78cb6471c99c55d18502566aae7c6772b72195aae6c03d00f9572e3e385b0ab930dacae3c12b0cad5716608828118d1570e74182811a9550c61ff9430ab8319e48ad55bf8b96180414955bd86360c7401c55b9863e56e2addc4cd098e195aadcc321007156de30a862eab6b18b4ad9c759030d4b5632d92d48f43196c3d055b18a1a37caad7c18109f156b634f8f4d07014fe66a285ef1a7d268e4e293f9134556ae33c84a90642195aad4c0b7089d402e805838095232a4455085151525569e55695a58a0e2a7a350c37d1e9a1a82ad1c7530ffd5676339959cab43048c0928656ab3f19bc2c5559d86420d9aacdc20727595666189831118f1565e0f881b6ab2b12b427a55938cba3842ac8c22f0591563e21c8698ab1b3534642815514d9562e32d865f1c3156262c9859d18c1561e5f5821718c55616107826eab0714ec2d7558184ee449c138557f8b2a39eaab6c6652ad94c6628a9318aafb559419f5319892a4c62abdcbf5042e))) (q (ReplayFast.packedGroup 6 0x1dc0a6837b0e0627a412c87171f0e1efe04b809b2d4e09ac7b8471786f61c0c4f480d7005e0964136838d2d4d1c0e016816106f6212c474809d012e15b47c3871705e209a4131826d24e6252c48f92bd24e2445c83f920d23d60e8c0a787028e2f0dec4eb8f871e7a27ec2b688e9013a025c04d80991f220a74160891f041e09ac12f822b062a49cc46083270e9249c48b6923b241a1efc272871722221f3a7c8c097013622644a582f92466495c1358fe29f0f035c1ca4f3d813644fc474809714063cf4131825f1ee30b04afe88989e7b199c4f9853b0b12178c48f936d062a1ff43ae87c90fba3c9cac184e5092658a44d04eb98c923cf21bdc01d019e0dea4d6d01f0aba40aa470c09d0132548a1bdc4d70115053603b814d28ea4d9c349837a8aef26b427e899486f7027404b844f082a46d20a6c9d7029a27ec2c889e90cee0954125414d9406027404d814d0b9e44fc2e489e90bc6198c425894b13860774aba414d80ee280c06c80d7013627ccb75891f029a0dc418c89e711320a041bd825513d215c630a84e98bde49221bdc319005a3c420a6c09b123e025c00e802f029a08e413485db058e1a5475c8634829b025c04d814d06120b020a6c09b11325a7414091de80ef01dc0a680d901ae027404d837b13d20e447fc94750c263dc44ee93670d2617221bdc077029a5bb42bb85730ae22384501891f01b2035c04e809b01320e447ea8ff91f3e3ffc89d837b0c2a1ff47c087dd0ca213a47b789a091c351d406b839101b2184c7ff4077829a5bb47c6857900ee23844ee80d7072a086a470c09d01363e1a03bc9ed11c2199c06b802f04b2036404e8097011a026c04c85e30c2a16a403b845f072a24ecaba8f6b1f3e3f540e080e705aa3dfa7c6c0d7005e09641ca8fc49f0f174c2e44f8181b2035c04e809b2499086e06b80d9013616a430a821b1ee33f542d68ffe843702747fc414d81ae086c0a68677072905360a68f710497036406b8198829b3e04b79824b029a086cb7680d71f0e1944267839528ea027404c89a1130e12f480984e51f493e1e2c58f718436035c7b84f818436035c04e809909f2191c328858b1ee309541ca424b84963d8639496f28e2f0e8c22f83fb28060fba1afc19103c5092e10d809d013602641258f9b1fb23e1c7ed84e706bd092e38b821b005a092c0b0809d06b23fb21afc0d7072a036406b809d013219dc1ac835f0b12545c066865109f64cec4d0424badda15b47b084db043615b4b76802d01323dc43c0938f049605827b8c3a308be15b401683f5097205941ac92551fe1092e1a4835f04963e642738fcc9ec30e8c22f802d083a1e2c79683f50f1b12e40b147178ada5bb404e809701323e047b08f951f22139c23281c9074610743c5878d1e5a3a941f7931707f63dc425a8f8c84375bb410d871722e25bc2b79c0d90a4d5bc62b6809d01323fe47cf96f11f163ef47fe56f1813a036401895e101322ea27dec3a308be139ca0187da9e47035c0678097013609e4164830c8e2f19bc1ba8fd0843715b4b7680d901ae033c04e809b043619dc12a95170ca60dbc7fc8fd51f8a4aec22f83a31d3e12e4791421b9fce15b4b768379013a3fe41d1845f01363f5404b8f6b11d20c948b8884b1f1605541fa877b0f021c5c9c78e9f1f8a09741308fbd1fc601140fb821aaddf19dc7e8c2551f6f162c32983668e070b540fc80450e05225644a89ef050224627b2cf651f6e0a947e856ed9fee5bae06b8390add3275c2ca859112de27ecb73c09d012e122c2ec844eadcb403c2ba8fc8a0135b5404d8fd7013a402480785ad13e646044ee56e38d2a1a5ca2956e1806e00d4191504d8bb641323e8c3d50fa23d62b6fc03509565b760c184f8adb75b6c68d850116115b6e27f84fd16152d465a885011c4d5b6658d850109fe35bab6bc3c3085607aab6ac09b013a020ab69c38504560b0aabad57507315b463328155072e48bc3b54a0194020e62b67c101224d5b362828f1aad97562462c859718b55b262778522848f07d41234f239e460fd23ebc0f10fad5b1e2cb8abcad8b290c10b8abeab4f03f40df4a919522569c55c56c38cee0dba1c1c31305020e0ab60c5d50a96171a86dd0db0ed1516e957839704f6516ab5fc36b2b924ae40b153618bba4d82b5ec22f2d77177c2b255c1ab8200e2b17c4752c5d5ae61bc8270ad6f03bc07980f71f65079629881e4ad6b1a5c0dd56b38b3a2d7ab54c68b0d31244633289110d3d4bbe08881c325dd581eaf083a9030d44fe2a59606a08f5aa489f9046ad63117478f56af8bba15aa092c121024a13d238dc3710e355ab62fe8520ad57026c1739634ad53066c82356a7a4e215e49064eb9820a014c75c56a585a25a1e2bc9686ad4719d4a8d956100713e4e2338f92ad43039403f569f85ce0a6a95ecb99255d48be3a9879f06a2489e31f84c2a17342e49138573245d42e62bc8575257942b681690b9032242b2823d059031e411a89fc195227d5a764eb8899042e2302b4dc2ed0c215a66019814aad2f56840a5569584160a4ab49c5790fd9426601d807c9ee742640b68f72a087024c0489042ad2305a481347778eee1b7ab47cb5514260774590568d947228dc2868a44ad172ce4597850916595a260938162a617014498556879d560fbcb42c011002e2f9a537c50d14de) (q (ReplayFast.packedGroup 6 0xaa629e809701360aa483987310ae6572a274c0770d6e27a4b6a89f301b2035c274485d8e0601dc35b807501b2035c067809b13f6217444c830d05f222844f4859113ae5b544f9860f0bca22ec91c48a1803a00bc33b82552712255242ec0770d6e27ec381885d13ae16444f482552a2e1944b14889d934213f44e1485d8bbe08bc0a69443101d214674381932bb920be2f082c89047025c04d91f68e0701dc35b807510961c0c00e802d02960584067837903d23ea2381c0770d6e212c016816101ae0de4381838d102746bc0b691168e070de44a588c111d2212c01681611f0e1c0c0d89117101705ac8664703a44a247c099892d14051ade01686b702c21c0c06b80cf003a02641c68813029607a441190ed23a205ac4054823813242aa409c0d70d6e0e34411802d02c21c0c04b809911c606dc09987292de6134c40988ef131a21440aa90ec904700b435b81610e0601d404b80991046238c0db81331199208e41188a7019e00b400e8099029607a442e81371ee6429240bd1730af2454235bc703013e01d406c80d7013a026c04c867326ce0dd4a3a96eb1fa21a4c34a86b71e462ea42e484f7105e205c4f691ad13b920be04c899f13fe26ec2849176902f164440b88c5124627dc4ed83130a7a179411791ed1139205e04c85e922f11c0e06b809701321c0c471917d036e1a540999367071a1ca4b7984d3119a204c47788c510a226344918315062e19b40aa918e9027204c0168161103a232447f89451205204e01681611142204c4198817105e0c5c28a91330e85228645788a111b223549f7851502da44aa457c92d11622514457492d8cce0c5c9f7874302da1d3c7df48cd914e208c46688f312a20c4c18b8f4f0cce0d4426981551259238e06781f0856b100c15a4703819e07a400e802d0296036406b80cf11c61c0c26992ba8e071ca404b809909ae3d844c3880b0e0620aa4c3c09d02d605bc87f90fd21f6139c4c348e3803a00b40a580d7005a266c0b0838d11c5266e1ba96eb2199261e201895c91c7025c82d90b7213a05b4405488f819e06340ea813703d242da381c4030e050a162ba85792aea05b4892424b80ce027404b808d01360264900915120d64874883921b23b207dc072803b0232100c1d190ca843719bc99d824a80ef086c03b828526ce51d434991b5079658aa443c9030502266a38bc88f09fa222a31dc7170aea15cc901428580ee18ec0a682852daa036406b89f313d22264274c91f0502185406b809b14060e442744717a49e15e4903463b910e01dc10d8717050a203c184889913d25b544f9809b04b609a431d88bb8502247a44ac579201d221e03b821b050a203c2eb887b87aa15aa407c71713d2035c067830d13f6177c11785990ad60f2c4b7471781ae033c04b809b26ce51d434986952b220c32142c21b28fa01da10dc0772daa036406b828504361c5c13482631f4218442c447178a86035c1c696bd01ae033c1868fa104ce3f9a31dcfd70af23f0210dcf8700ee0a1438b96d501b2035c30a863b0436402238bc0970136203c2ef96bd045e09b432282c90d2a1a1c38b480f84d209b406b80cf061a175c2b2864526761c5e06b838d005e0964b5389e88e07412c85642859f0e0a121bdcf6506f63d8c14f8f6686f70a841518fb8850b01dcb6a809d012e026c04c837b0e0627cc8b8891f1fee3e7c7ea8f6b1ff23f7c7c5828305020a1407493048e0701dc1bd96d501b2035c38186150c761c5c35185d70c5918ee06b80772daa036430a802f04b218ecb72471781ae036430a89e313da27742f38ffe8e075b5406c80d7230218442eb86a30ae1086e03b96d50436277431dc5791f1915c62a1866f0b16538ca21437b86f615c431d87032daa027404d8099112a1c5c4078b97110e09ac43d868724e622ec4708281116213948ac487b841e21ec7434887812e026cafe487b8cce0274107826b04be5504ae9927124e65a9c7de480fadaa025c04d88e3050241c491982a523be09ac91d47178ae218ec38b814d10f51c5e381889522e2053440788e10d0e177438b480f819e0074b79888b011613544078887128b055428a912a912b23bc44a814d11392256b6a89f7012e026c14092af20e248cc3af82a5263a477c319823311891c0e90296d501b2035c04e8097013600bc04c86930d2a1a8c1638ba90c2213dc8c08259112a27fc44e89f705f21c0a44ac8951106223c44891451115225604d889513c613a44f7488381360be47879261136a14244cd463b8ae24814b6a80d901ae027404b809b0132245444186930d2a1a8c1638ba91212248c308891910fe13dc31d926c910705342b8887f1106175c48c82f9119245c40678097003a026c92b826b0116135440e88ff02aa440488682a32071220e06b802f0e2e1a1c33782592d4e243a38bc0cf003a1c5a2b8c8f3029a17742b847bf84ca162a2b8c8832daa24fc06c80d7013a026c2b886a312a2251435b8f0e8ae35b5449f88830502033c00e85710e2f09ac04584130ad515c649f80d901ae026c34389510cde15c449d437badaa27cc06b809b005e252c0a6889906f6096412f8fa113f60be448f8703850248ca1bdc14d11325b544f988e901361efc4f485430b12162c8b8891f0bc619d418a82811406261c921910f097a1a820a6c097013648da03bc0d7005e) (ReplayFast.packedGroup 6 0x267e31284909337152c2e08586931f40bc4c6c5c1053503be07980ef130f407438f8f5e92df12f41f9495da04a256e13090268d7f100c2bc86be8b4b40ac1cf85a492ab098c0be902492a3099481347878c3a03dc16682e905ca40848118787203e3a7c98388c4928b1874718493f8252571a49dcbd300fd24b67a990349107072c0e488829247116c97349198b821cea48ac5a90535005600a801702b64d8c758487fa2aa21fc487c88f205d240e037810301c123fe0c6818291e711bc29448ef8756430a474d02706b64062471c4cb2d11220e441901891c300fc39046f388ca1bcc81948d981e201fa46ad02504da409a466c0f70c3e120a464c40107f23d7c792902a918b0a7c17e47c386b6409a2d2c573205626b41fd90a10f8616923f0c3a30fc21e2c79690a107f6100c81584111ebd22ee1ab90269163024c7bf4787914e1e1a457c0170051229e07b82d908023e4a450c29f0f9d1bce22f8459205e40c404e86f2911f10dc81547879ebe1d06135902689031204758417d8ae60ffc22c817d07de3cb43a0417d87fe11640be87418f2a3c7a0bec0170012187416980f70e820bf414e857307fe116435686b500fe3ac47af902104be407c14f90230c1a16a40be87870f223c7a3a0c3ff08b2223c3a04891a04a0b4c07b84011f264084448889384ba409a448d0250802116407b901f007e01fc369888f8f363c7a443c887203a40a4445d36b03e1221e0e0888387d6406a43fc57f073e119c1fa48719e8e5992055c389015606fa437c30b0c6a041413c486b8bb60c24b694869a08e42a21b6c36d04f121969668cd890c350e47f4485d84960b22417cf1d08fd205e337880f8bfa59623e2d0c7001a1cc600a83ec8e2f1c9c1cc47038a4e1ca407046b7820a58f2295c52b0c7711b49e145ff984e0c5c68045cd8cca54922d3c1dd27dd14ae2e786a30c5617fc9d086350a563d84a3b4577a02e100c95f452b8a56207c282896100e2006c4b896570a12133c252895a8a57207c28286470ce23c6c4d144e9893a5282272c2172ba10f763b783968553095413b40658bba1392012c8e300ca009209fd2cd26464aba012c025012e00c400e802f0e520f74154813f10ca13f443442a9916213f445b406585525b9c03284e90e522572274c4fd12c50196154832511c6019404b802d003a02642d084e90e52052cb5a84e50aed13a604b8099036e169c43585d709c90f7628084ff131d0aa6471806507ba168c2cb82a90a56025c04c84e88a5714ac2d3c4ff0a021ca44c7452b90c2536443742a980ca0f742d1859d11c6259c39482a9012e026427f886b2d6a0f24b1544e9ad6a13961ea962a87bb238c394899f012e026427f88712d6a06dc25a962a8553494c032424b803a00bc1254285870e051c912427fa89e4cca125c3090471086e34a94ee829b0c2431640778baa1aca032c14d0436092c4a5814d0436019412589e92dd201dc0a680650436092c4e1891f06e20c644f3889913d201d4067809b0aae5b5411989f304f2030414082f1101e21d40f782a90c2e07642d384032345092e18c837101b2035c067867326ce51d4b7583690d264aec26a91b4843701940a680d7005e09641c6821b123e243c1bb96a684370534032807700ea086c4a5827f1275086e03280d7005e09640a6917100ee01d404c838d043609fc474866b102e0f7442584e504960a1450144e5829a033c04b8099067607c40db905b10e90f7606b838d013a1394939427f81ae0e34017825901b2033c04e809b01320ddc13a82770456205c18686a30d0e19c493288e10a56185485c863b243e139c443888a8437035c0a6838d00ca00bc12c807700ea033c4f4837704ea09dc13f822b11220c3414086a313ba49943434065829a01dc04f807501b2035c04e80990ada01941bb866f04361a1c12a83930d261a5435191710d662ea4791861129e613dc115825b0ca2133c1ee891513ee24fc449888313dd0f761ee88f311fe248c484891910fe143493643dd81ae0e4c13f82810e2d09fe04b809b09d101962b6814d00ee01d404b809b123e0f74032858904fa09fc44c8f870b9a27cc14084e989d241c22e6c09d01361732274c03b01ca027404d92450e42490a13fc097013608ac4f38261058109f632486530b09019603b8075029a0f7404b809b00ca0e14115882e80cb45c4474891f00ce035c067809d012e026c04c88991f0e252c27489fb061a0be48b2923324ba41e492f911304fe09f422f83a301ca00ec03244e98bc6026c89f89f314060a049578f4d26d90f7648f8371063209544f385892a2e09dc13a88990bc614dc2a582f1041e27cc15382812b961cc20a6c0770d6e252c38180770d6e230403a80970136217427483090bb6208c0a682c10d2a0e244eb863507ba27a42ca848b12dd0f7643a80d70cee095475c8277072258941ee888f109513a642e870300ee1adc460809b113213a433b8255227e4e244f9969d2ba2247a274c0770d6e22644f484e900ee1adc44c885d1182027400e809b005e275cb4e82390b2a14e43e289f30b9e280c2e485e3123e198c03380d7013a025c046809b01320c4c1c8913b23be41848f8914923e61ff413f80e500760e8c3ee811d21951f1603b86b71132027404d8099123e0a048a391e309cb13948fc45a78076169cb5087c50da5)))) (q (q (ReplayFast.packedGroup 6 0x40640e5902d097a057480d812f025a062c08780331d4e48c437f878304fa108404980950022408c81783f50ada41b412c85c306c2195a13ed02d12aa40d42b9827c8b7b09942018f5e847b1bcc812902d110e40d42bf823d0b7a1cec13e48878de6409405f9019039640b425e818b021e0b844aa87e108421cee1a4873a8fc300cc0498095131e408a3e9c57f08451bce07785bd817e40640e5902d097a062c01984230afe40d42de8093012a408c81786d185ce26322dec0bf2032062c0e5902d097a043c2de842088473aacb4283f482bb05743689035017e40640e38091205a062c0878027005a0b844aa842301c2240c083810b1ebe4074818816d08b24ec42dec3490b79108e3689035017e40640e38091205a01a40c5845508e611d423786eb205e40cc8188783074612f41ff83ec82bb0574814834908460e520aed02508460574810902d017e4064013802d0fa6115422c86f301c2442c7af87d520391f4e81280ef0da240d405f9019038e0244816818b021e108425c84bd20661f0e23a85288dd3136ca76442388461b460ae9021017e40640e3902d031615fc23386d10dd240a2368c6d10e770e3481446d1a05a119c0ae90210afe02fc80c81c70122062c1a4877904fb40b405f9019021e009c01680e3130e0384818846d08d640cc368902e82bb40b405f9019021e009c016803304fa0574071898701de40c481282dd281626d437a825908d640d48198349205e15cc368415d82ea09f439d80bf2032071c048902d0316057481a902704ca3d7c2b993fa82bb024405f9019038e062c034817504fa1cec37392ff205a043c01982eb04b20d24918903308ea057239dd02d017e009c016803308aa119c232903520660bac12c80e1064204c425684a929d909f60ba80bf04fa1f0c818817520520ba439d80bf2032071c816810f004e00b4237963501c240744f481050d923d7c9d1816d13d91f0e12a817520520ba439d80bf2032071c048902d03162384496473b817e255413ed61d04fa161432881308dd30b7c1729025204603bc45846e592a240822decf53205113ee013802d0dca40a223cc629205505ee4ad9020817f05ec05f8423a06a0d661769028817f05ec05f9025047b0b7c81440bf82f602fc81081d385d240a205fc0ef03a640cc23480bf00d6049c80d809103164f2479686e9271e40b42bf80290ef2005c1a483f50972059a0e9c7e101de02fc093901b0122062c816857f09f502fe0bd80df01a6049c80d812b0316009c01680bf03920704819901d2052091438f8ee305d240d47af9025204240b47c988a707fa40c481584cb086e1cea0bdd02d02f640d4016802703a6038407190290f864084093901b0122062c2bf846706b240740e0823c86b3038c38f910b051723247c98f5e82f700b401381d301c2038c81487c3204201ac093901b012204ac094818b1d4e1f4c2d485bd205e11e41ac89ef0cae16fc1ca9023069207e44cb871d0d6a2b5ca1693c9051605ec211435986b240a223ccea7025204ac81487d30b7a40bc2b68479205916f62de83590cad1f4e016802703a6038407190290f8640840c595d90c2215b430b902d091e0e54818834908b20ffc23f930d049111e6016802703a6038407190290f864084093901b0316117c23c90330fa6070480e871f221623243f68f5e8fa7024427dc7790692210223cc091039208f21acc3630729074e816847920621f0c81081d306b2408c22a806b024e406c048818b09f640d423a8473206640bc0e484e727b113ee0fc8455024e406c0c5801f005215fc39288b10f0607243e99033074611c4817447983a60d64811845501aa40a43e19021024e406c0c5802d08f211b48169035206615fc0e488b083a71f0c093812b130e2554818846d08d613ec0e98f5f0f1f03b49e8901c83a7406c4c3903108d640bc236903309ce40d438f81b70b121c7c80e9021205a15fc5a581d315490d66814878f204e0d64443478f88aa1f0c810806b024e406c048818b003e1ba49e486eb271e3cb43c78915206a27dc235902d206215fc45787d388aa03541f787d307ee022c7af49f7824e406c3e1902100660a6c81784550122062c03586eb0f1e16a481683a3083d245622a803308ea11cc8169033205e139c1d18914884716a421183a3205927be81684592062123c3094955804e00b4071898701c211bc81847e188ce40b23e1c7c30fc1238623389551ebe10042b98f548fc340b4753812b025200cc12c89d7206a15b4093901b031627bc4a88f5f0fc227dc0e4903308e211b4817903111c222423f0c4670066261c818846b08da40bc81983a309ce100c1f787e10ef6408ca168915922a108a4fbcea713ae25447af903508ce15b404893fa93df3a9c0958129006609644eb9035004e00b407089ef1ebe2554082903093df00b401380e101c63a9c0958129006609644eb903508ce15b4093901b0122062c9fd802d004e03840e0901d221650ac44849ed869627b40ad415da46205744f6d033097214a24f4d0312216041480e8f5f02da100c9f448e1a05a096412d856d298a407c4708f5e93c7174c29049dd82ba4c049f949d78b0258420c5c18b2051270e23985bd229926ee44383592051248e0e28922936b0b8477549ad81260a7c76b400d801a0fb24c3c0f101ea261a4d1c3f90d51) (q (ReplayFast.packedGroup 6 0x186430d926a8e43141c70c470d9bde143470f46f99c46551471f46f587921362379ca8109fa2a0a372c3c908a51b8eb4484d90ce60da235fc2d5116116f60ba84f90b5b10649c545a5862258c22b4c68b2c6d147e2ef856889f704cc9a94479870e3ba222ac0f31dad108e9578f2705121c340bf4421862a05548e343f59e864d1a1f8d3390fe24b543b785e328da0e5a1f4c40f096d0e561408c7886c310bc7724295a56a258207fc0b901a603fc988829486b355a401c42e98d260b8e22582d188a20abe07f80b8848f1784ad4423d8ca619141b341fb8bbe08bca21418b81e60ba20c1c0f50df105f626384cd040905ee4228f6d10da3792097c05b2bd103be15c861308e6172a064c42913c502ae0c180ab1e6100168149365000902fe36980298f36278200bc5310a3d0016002902c80131e5423e4005817e001406480290f1a0022002c2af1ebe005c077800520420b442bc8394801300a4038812f08be0024817412f802e001481082d101de1082004c17b20620abc7af93bf00120ff44474009802e001481082d1055e3d7c0778f93206a0b9c2bc90231d3e1c949cf87830d920fc4004894c805305ec8188017000a408416882af1ebe03bc80c80290ada05f481a839508ca40cc097817b27a240c20bec017000a408480c817b20620b4407784670fa612e425e95f9206500a680c8017000a408416882af1ebe03bc0338029206a15fc23387d3121a2f9c3bc87b7000e05547be4029a03205ec8188017000a408416882af1ebe0bc42bc8403121a3c343fa87f3205e40cc097817d20463a7c9cf86c9005105f6b558ddb12d21884770417b802e001481082d1055e3d7c077840108b25a4a002c01705e20abc7af800505d640d40bd9031112240b20bdc00505c6408c1759035002e03bc1578f5f0c36224c80f8081031616b439e902f0d5a00a621b8478800b01cc0029031277e40bc8168005206201cc014903308da00940704029800a40c40398017055e3d7c01280e108de40d42b982d30fea05ec813400580e6005c1578f5f004a102c070823d205a05f481a81fb08ea11cc12c9033205e0d2401488e9097a27749f980050f061b4c01f423da05a15b41578f5f0816005c30f817d206a11d42399033205e4fdc79687950fc607c480e418b859e23120bdc9bb0396406200bc017204900fe20088d8802f05ec00b85792059005e1578f5f031601cc11e9021205a100c1239029204e099c80f803f00fe1b2400b892c848f062c1578f5f205a100c0399021047a0d24123901f04ce409a123c247007e24ea0c5c17b06b240d401282af1ebe0b641b080e1031640b4233839486c30b641578f5f08aa0d84816839588061fb21b0c2af047a3d7a1acc025055e3d7c0ae82e1206203844c3845508e640b481793f70f024e3c390803f203e096c81082af1ebe1cec35f42e985a64f22157c8d5055e40c4082802500de0ba481a846f06b20382174d02d055e40c430d874108221692157c6e505d24064157902d05a211641ff8579119a1e5479686b507d10ba616880ef0e3e40740e1902d08b20ffcb4342af8e3e407405f8531278240ca101c45907f24a420fdd03508ea40cc036898708aa07ec101901f20460b3c157861f13590abe4418029839623a200bd39f272600a400b90a0851715142b4423d930e1e3c818418b9ebe03bc812898720620b8416e82db206a408481185751d3e1c943c1902d03160e8c1cf890e83a71754165418b880642820aec10b136904be80e8f5f02da030c06480cb025e01cc81090291ea60d24993412f804a04bc17086f4825f4094814901d1ebe04bc810835911760e52097c3590e761f5205fd02d02ba406c05f846508be40cc289902e817f057480d80bf2032062c0878027005a04bc81982e906c20a2c81a87e108ea03840e9903122163afc082901d204a3d7c0b682ae83a70d840979033047a0ba40e99021205a02fc80c818b07ea40740e184218af2108a1fad02d03a64084464802d004e0a2c81a812f206658bc812871f1ebe15e4786428b86c204bc819802702ba406c1fa90251d7e40c481681d3204215fc11e82e9017e40640c584230386407438f828a87eb40b40e990210afe04bc8198361047a0ba405f90190316009c01684230386407438f86e31ebe229c818436185d2074c810902d06b240d42bf902905be0b9481290230f0e3a7c81887250f0621fa174c12f20660ba44c380ef206213ec81242e9a05a02fc80c84b903a640840979033004e00b417481c3203a1c7c3e18f5f206a1d1c3719031114e4094a11942a85d3074c81082e9069240a4816857903a640840c588b11d82408a174d02d0972074c81082e906c240d43f085790316074c3bc902086c30ba40e99021205a062c2bf8779025e40cc0ae901b004e00b404a902f08e213bca7680e085d304bc819815d2036037c17480952d9240ba174c1d3204202fc80c806903164f2435a82e9206a0b9c4cb902285d340b40c5857f0491074e0e98391205109f623896c8847b009c01680e3130e03842369030825f08f4810812f01de2572097c15d203640a413e8349006608f481082e904b23a9c097812d13ae3b048118093206a15b405f9019039640b425e80690316043c01390c70dd623843c1903112de1f6c2de902f2d22042480e427d847a408481482e9017e) (ReplayFast.packedGroup 6 0x16845974f6b832e0e24b6d49dd888a2772318c39105be18c277ad1d110e92bb613d96c094370a342e449998ca61944487c15f0261240e304852091c3088c116803887eb0e643b4876b269a1fac77a41978712134c1c283f50cf223844818197122a065c48183850712134c1fa867911c23dac7c6850115dd065e48183850712134c1fa867911c2243c0cb8fbf19e1243e48183850712134c1fa86791f8a23820cbc19716163e3457b4197ab32065c63c92b114bd065e0cb831727de1d0c0c99650832f06740cb8a0092070e141c484d307ea19e447086751206394c268859b1b95240e1c2838909b6134c1fa86590cf22384a6489030a022ca2481c4b90a022c54580831326a62bb4776899922b923867eb88e118aa2d6c6c18ccd25622ada470d49b294e136c25c850111c2240c58943f587ea134c1c483851fae134450d890f2d0614046978d85157204dc9f74a1b96ba2bac58a8b2914362ce42d3813328424012487c50118ad0fd648784d307120fd47ca94a891c32c4c57488e115fd3e5634883850712134c7e884a509ea14148cc962909b612e47b382951e9e10bc7ca8c5516b62adc7cdc1371f3d3e5620c850115d228645b7831311c24204a448aff02662dac3e98e9d1fa656e40984f6b8a022c0a1fac4a507ea243e1c481751f7a14147a58fdb1ff2134c1c48385121e14047ca838527ce3daa7cacf9b09a2508468085a11f29243e4878ae116163e6e9aa8f4d2cc9243e48784d128423e6c2d08b1e921f243c7aa8a04921f243c26894211f3616845864ff99fb60e247a58ff909a2508459c90058b422d9a7fcc50109a250847f1cdcb0b42392a7edc38902ea134c1c28fd129525274b328a010ebe4c7418b819d29462d6a7ecc0b500c53f5e5ba85011cbd3f466968fcd8a022c4a7e2cbff1f1a302a7cacd271f2a392a7e0d32325993efe7c68c8a95db140457686610cfe1fa43ae8fbf2cca2c527dfc5011e4e52545814aed95da3e54580414d8d2a1a5c0a64fbd894a0e2415f84ce9f7349d492b861d24f13e96627850115c93e7e0ea93ee9f372ce458b8b371efa31427ccc1d92ae93e569ff96649f23313457181d918393e3633393470cfe14143f489b10eba5982470c31511c24cca7c3cd8b1eff3d547384b57a19a46bc0b491169567170c32b4a15942a35fc5ab81d5156529ee55a8a7b03b2285a7beca09162e07745974f73841e3a1a7b8c18f07313db611795149ed74d5462b4f6789960afc4d84f658c92193c32a96469ec704a40b24f618cc2196c65b4f5fa97a39021afc1c106bd3d560ee8c5093870ec44e1496f88ca25ba7a9c665290d3d3e21596de9e871944afa4f3d88be50024cfc10b133d2a062f08a80934711644d145698bc215a23c6c6750f193cc607290989e4700ecb504f1f8cea558278ec18f24d1374633e8dd09d6b174475a4f098b9e5ab2775c08f20853ba634486430c96162c15c4ee386425722757c6911d5d3b8633293189d571a2c9554dd18cb63742753c5df28993a7618f94c29b4b175ca334d439b4a36fc2868db486db0db413b4c6b80ba4cda1afc0e706bd31a60fe8f3098430b9c2e08ed09647191c74e4a79a7e24a1a51fc14502821f6250aca1503ae07745914a15942a29e22c1cc210b0631a46358a3f18a30e646a19338947f314461081dd147d37be2ed92de8b0730846288a3f03ba31ac26985829bb717741ea93a927c219442a484b7281250a26e6c3d52c8130ee3a9834e97df12742674bd382aa2f4a5f3c1fd2d3d160e6108c51289e160a5e9c3152ce92f261c4904c972f0c548fd4b838cca0e5c9d7869e8c1f094412a860e95af04ccaa64aa58a863d62540c3cb214d27fe175827693ef0754aa849ef89421d1cab349ed87aa3dea4f4c9e91cf617bc74049e98bce17a473b45e59cfe3a142f28e829027204c7f3499f88de267a4f0c54b0a9e0a6a4eed69f058126ee2a296552c1d26d62e585c505ce184a4d6c09317dd265e11d82f104e1263e0aa8352931b0554380498784764c3a4aed193220a05b47e14373870e0dca4add32b069d0a2e2e8828a92ab0c543ee495188b211fa4a6cb8326ce2f223bbc047076e1ddc051493b86c219447b7492d8cb6438a48ad339268e1fc42978f08921f240c9a348e1a3a61ff4402934d0eba1dbc47083169207141429789b111d305d450048e1873226641bf48d5a1664ce2466c4191de1160e37d8c3a864709542c189d7040a0c8a464c59f0b3a37a2462c145096a539a223c459088d22ee0e181e291631d1c2aa931b0042052a457c6a30299229e24f842f1ea212da07fc54506c21774145929f03fa016415b80fe91270f2cb57477988e21de2448c5e72a7d223e68081dd19d5221e2309102807f00fc22c93d69107017402c81bc83df033c0f7487f850253da436c5b123d20df2422c12103111c0609b81710e024c923f9d4bd1cbd05ee0bd8dcd0fe616842cd8e628fe737343f98e6e8feb174ca0a47f38aae3734abf43a7806e0a4c14c82e7074d1fb602380e7032240123f0c68920c90f06b1d94a51dee0f04a8647db8c664ca49b645eb8c0217aa3eac5670ad6194c34b83448fa70f5c25b47c383aa04dc8a5478f84aa16223c6c54d0b091e1e32d8e268f030e14115871a8ef30ea4a0c4747806a008c0a54741813a01cc175945c8e77027423880e08e4b))) (q (ReplayFast.packedGroup 6 0x4c0a980d103e200ac00d806f08b20e6cb5b96a481b7201c0cc885906e23bb446840cb88b20fb2061c523097a428a039c4d1103d00ae009829500362164068807300de25840f881dd232e3e9c0b590b10056466c25a919500820e7c01f84b900e3051c455402b81a207c4039806f1f4e465c403881f105a006c207919500820e7c01586cb0ee6122c33e83b90b2625944ef402b81a207c4039881f081e46540378fa7052a006c01580db1e4618a482a919113a6189c21d96450619004e03980710026034442a81f121e9004e42c88490272030c0658853104e0a540c6801b10be1fa43f7934d0d8605c401e807f0d921b2c9cf8b7f04923ac400981f50c6604f242fc82d100e207c96784d112fd04e64298827100e066400d80d100e221540f890fb1e1a43dc13390f303ea217c96792cd0271217e99a885890ab212442c485390b22124068807100de07c47c1482790b2209c424c1dd12c1209e06880710af207c487d4807903e20b40cc885901a201cc0388807104e2124268897312c207c44c2837103ba239c0aa90f50af243ea413c81f10e60662403c87313c90a5640f84d1103e135c14a881f12e606641b8896110a659c442c896110c6201c0aa81dd2306215240fc19900362164413881f06e20ddc467896d11d6503c42f48eb8332006c40f8377105a25a40a388ea915311e4426c655096d207e416801b12d222a440f884d0266006c4b6865d0cfe1fa49a688f5275a083c3e8801b21dd23ae00d896d09b21274a2084b6909b006c4168969103e25b432e867f0fd24d34454831711e920b60cc884d105a4f8c1bb881e90e70ddc497482d92c21344426819911561404416837710e6051cb31484d909a006c03985890bc623ac87094350a0a1e84268897091d701cc2c485e325aa2622426c01b109a41dc4b8484d80e616242f18859259e1fc43b787e70f3a1d3c32f856d0036036c038806f25aa213484e839311d605548fd8f8b069a449431f84c108ca3c341cb509d83320dc44b9509983ba14d283bc0730b1241962f192d49ddf48842bc92a49647582495749b787120b0a4b5c2f91d4125962ce859113c920b6328864700e6162a408c389016e1784165419992ca134406881f112c225ac0cc8849105a22ac96783250fd220443ae8815136e051c1c381b9103305d47938818936f25ac4b08501100d20460388073136e2c8c01588112baa20b4aa3884c92d725ac4b2897389a222aa4b5c0d103e225940cc885901ba01c403790b5273213440a3896103ba43e44b58985097a14a49e9496b92c2077477688531dde4e5a4b2c19910b2006c9f1896b076a2594830885f104e07544b98eed119d259642c88a903324f8c00d939b12e625944675061828e0e1c82dc4b70caa0d024b9c9b7003601cc1cc876b0fd6545c33f865d12d125ae9e7896b104e12d4038806f10c125ae038806f1f52209a4b2c6610cfe1fa49a6807300de0c44193897326e906669db8198903f134c455419981b60344038806f0726066426a8961103e59740f888128333036c1c9801b033201cc4b2959f20b506660398199003625ac35186870cde416eb5389688333185c0cc801b0b2225a20ccc0dd01b601cc3378198925f13544554929879e3ad2492c7f50ca23c6a42cc92510b224a44b08925097222ac0a384fd123624ba42cd67110b1413602f9528830b127c0c2479f9b92167c72d44bf8f3e12fa825c5c50b960b9cb4a42e585ca3d92823c31506262ffa418c5dd1061410e1e590e4a07f178c3ed4027806a009c80487a50e3540e672282811a4d40d65a38b3d0a2a2d72383c7071d7940ce83682c2a047351c2cf8d0a987f534c735940d1d011f1661f9023188103a6074908301ee41da074c0e901d6496a008d3a5030d00363e280110019119e23383f29ec3197c7b05031a59612da4dac39f13693d2697495c087770eec3bd49b580da119c7a444ab8d16195c241c4ad095600e222ec45d0c3a120a481c545120626d2144c1f905aa0a22817cf1d2c2601ea405c80b1fcd40b61c29266a05745ec72a50299e524e141b35027895a04c27c2c09b1f093d6e0488f5aa04b11040d9502398ae145461a5021a956392a80fc5090a0e36ca80ed2cd25a64db24a2c45d1289406e73f8e8520331644739407b807a03b40b7807aa027024c16793c893d3042c24845e593d21792807c093011e41ca804c3712121401632a84a10946559423c4ff98c92194c2c34159889e05642254fdb841e4eb27ebc4950a0e4d0a7e9c3c902f5277634a869713b9256e4ad839893333bf44cc49dd861208bc79789dd0c593e5627f8c469f1b07640bc8b2c9ed7140451c49dd8d2a1a5c11790a7207e56c44ee41978f0e065c1c484d329752cb63ad8f268f0f065c7c68fd31ed62cb4280935309fe1e1a596cb2d07123e547e98f8d1ed60c5c3a687f1032e0e2499c84fd16a12cb60cb83891fae140426884fd16593f5e0cb838909a22cbc27f8db49fa7065c1c4838515bd3f1623784909f1b065c1c283891f1a2b7a7dfd5b90072154c95c4f8d87123e340cb96d89f1b13447c64fbd8a124d1a7cac5a10b362d4c0fd8b549f1b065c1c48f8d1f2a3ef47aa94b09f7b0e247ca8f8d032e3e7e27e8a0c9f2b14047c6c19707123e3455084ff141d3e361c48133026e127425b8f8d07aa2d4a7c6c389026e) (q (ReplayFast.packedGroup 6 0x2c34038859d16e601c42ce80271cba38646378d4911f604cc48d9542a2071fa43f383c9135125963448964877b0ef42255009828600e27bfcb1f09fe35c269dcd3b27592b560ba966880e301c46bd80711c8e43f4725425784ae545a3d2c181204d009e33b838706320094804802706e21c6c12a87a506d63c7c0b1407180e2362c7bf8abc80e32b544c28070a073050401c4dd78d16524486e40718b2e2b5481c8dd718b2361c55d81dd00e2380c33e84d102f501c62cb865f259e4dd43f482f105f24d340388bde92c3258425b50ed91f613f4099891b1ae142760a0801280e301c49d650398b46440c81c909d21da43fa881c67d1192354c880cf55150943fe0ee83990ed61fac96784d11c1543b687681dd213943f699c87f10ede4b5487dc61b072d43b696a93390c364cd284ecb0d158141962f1878ea0732c346c7502989a25a227a1c50116c52c36832878e95ab3d0c81c8b63161a2d4c5b085a30b2e2cc45af8677163e427418c83710f022b54814828103da28440ee919ea13b2d4c57184fd07922d24268849f167e427425b5039a072140472385971c8540e687d8f430cfa168c81c90ed1b9e23246a9865b0bce3e6281cc6771e8614046938d7b21fa313418c83710f022f54814903903da2abc0ea919ea1fb0c4c2688df70cbe58c455750fb8a02391a87bc2550cee0c641b3839105da1e3a87ac11f06d5430e77195dea0ab093411282749e8719f4861817b21da3d0c2d190549e8719dc2a582550b0e178c73887a10a0a14247158f431e3543b66e085a31c8d430e86190eca1df14343d050ed96a613fc1e488a71c39430e28084fd0792229c5a444a7894e23ba858c42d05d1401e0b492ee960b083c3ed4973927e12da4b8c5ff1b9225c42ff8dc91bd2356c6858ca51ba62c144b94db5ac5a14243fe827f276a55043ae81df01024aba4b9cc2f09fa36f485a852f276a5504178820f102225ca582d0b10bff17fc80390c326724d1c58287e90fce1fc43ae90ad0ede3c9cb4581791a9e524c6da50c39a1a357459c92cd1dda1fa43ae81931e4d401e6538af1190a31440ea8a48960b33ac58291151a0117fe86190ed21de17fc6a89339200e1f9c28490ad1a9d43ce6a185090a2a369a754c285127d17fe18a818d259a3144754915d0fd207340b48f55269a1d742ff837f070e051caa650efa18633ac52c888f1dd943b66ae8dcb1dda077454750e1885e4662754c315259a401c80e8c5122ba1fa43f884690eba1dbc957837f072e0b3c75450cb87121bb2861cca7190a32747aa8a48a173055418a90b923f542ae28a8495215542b696886b9215a4cca85cc75123a61d74856c505215942de0aa851523a542c66ad8147070e342c6528de90cce42c424f84b7216a07340df81b9087e05d47788f270a0a4e1a85ac27f165a42ce2828175106942c66f48dbd1ab632945468dc903ba142413f47579dc21d5c5cb50adacc220d2855c7050ab65502576caed05f53aa60798ea8a1530a0444846bf862a196c80e92cd1dda1fa43f387f1200e07143ae874f0ede11a4957834f072e03cc35f43dd85f20f72464cdd51192379a852c6070c120382851c20b05311c060ea8700962f140458b50a18a02309a541c5011505427609988fa931b075c4c65077893a23ba82ac501166140c60688364a00b2bc42808c9c9f7f2c142808d00826304c47d3c7d300713e2e4b88dc89f0b0c0418380e09f0703540f44f49a6b206f2786cd511def13f46a74ec7878600e275fc633264a083c0998b7e9d770af4758c63d0ed5376e0ee937b172d31ae42f836a96ff27aca39881092e725cc6174629871218a251fc27513be09c24f2c27504e201544efc1030115274eb448ec293130fac7614985828e40224bfc65128f525ce10b8bba92e3140459b4013802640c24b6c0131f09120e009848292d3004c7a4496580263efa4b0c01318d524fe009900491c3004c470492f802628fa47ac0131bb510d60098434918b004c462473b80261cea3ecc0130fb123be00995708bd7004c2f548eb80264efa097c013025d239e00988ee91a3004cac2415d80260572467c01324590d660098358915f004cae748ab80263bda381c0130e0522a600996a28213004c08443c180260f02439c0132bd1218e00995bc90bf004cadc485980264dfa42ac0132ac91fe600987f890a7004ca15474580261d123d2c0130f49091600982449093004c75f483f80264bda070c01301c100e60098038905b004c9654827870e1f8240fc28110d920661cb827b05e20f4a40ad4751701201ea3a8c728c53178405b82c88a4702dc0de44ab8bc60fb62ed88ae877357c41dbc0fd06190e6e33a84d8852b004c24196530071092632b819980263b1a0a9c0132af904f600982252aca154425541398baa1a6206ed2cf1b45036e08f816281a324fc0b140c3873e0eda039c39f1d7501c6107881080df21341a2402b828e22a200dc5ef1001004e0cc8807105a004c41f865d0cfe1fa43ae829500360e1c1b88815028e2064761401b92e6207a009c81f09a2006c42c896103ba03440f88013052a207c06e88ab00e20fa406d802b093e030a00dc85912c2077406881f10026201c14a8073115601c406d92cf0fde1ed401584bd003614d2015c06f284a3eba00dc80712c221640ee80731156036c96787f10ede) (ReplayFast.packedGroup 6 0x43f48774f55991a331466c8f5514a143f677686bf03ba2982877cd7b0d7e349a876cba71b12511467950bb95f214046624e6d8cb61a726efd01d1bbe4d1a5f2ce6d17ca34e4753c281027d377e2f98dd1a59a1fc43b7901d08d23bb41cb81c508a936e606982532b0130b6079954e97c3168c2d080270cfa30fc66a8be1288a34d2586c7d90b0d180e301858892ff097c135836a925b150c0128b0d0ac508d62a382348fab158487643cb93ba3a9a11ac3c521c9009e01382350faa0f3c27d947d0796165c6278501229a2b921e5c0270faa0f3c27d83cb046a24b48a68ae6925b140462947d5846a0f2c01387d50f4253842f1892d0b4630c487e8c14925b4b5463747d586e208cc7d184b509f51e863d0859729e11e86616859b18c113ee11987d4846b009c11a84fb28fa374458e44fb804e0f5411a84fb0b46165c0138eb5125a36ac6e88ddd19221e8428a8db9202a04cc9a98d04925b009c11a84fb0b460f2c12a94e112fe443477490bb096e083c187813329ca438c32f8db2846b13ec2d18597004e08d42688ddd07aa009ca2396af0266083c49644fb804e13ec6ddc3d51d6913ee0138dbb079613ecac58b1d912620c41078b1c9b7736ec1ea80269b7713ec1e590ef0b36377c6d78de70bde4ce43d087e90a0a14543e48dbb1de21064a3050ef879613ecac590ef228a009c8a88b691a13177441896af0282258227dc4d1004e13ec2cd865d07aa0f2c24e84b702664d4c68444fb804e0f541e591451cfa196c24e84faa2a304dc8a3d0e3041e5aba877d1450796451c5688ac915862a6c2f790ef1569453601285dd229320c40a083c0a28f13441e58ac30b362a2a8a2d47d004d44be24184f2846b19e47f24227846a089c01c47d5804a159c3ea85498a8e152448d510d8a8619dc01285652a321a3c586c3db078e536c5864fc5a15e3f124b0d3a9004a158c328864b0c8a25827f2c54328b10f2e7f283cb004d429e34485452b550f2e1e585d7091653644498eb52c32429c8869103004a23d2886c5d708a5440e05c8d9126414406b4781d503b22ac2876c4af0cad439e222862e9fcb439c33e80272c1e175c01284d927520f5441896af0ac6017410785491156246c7f28505268e5a0c876912f2c1943fea838528a1ef123c24480e0a1db365c2cd8d5ca1cf27b40134c51a636568246ad3390fe21dbc3f4875d11aa58141cb49f79b0e166c6a949478b42439a0edd4d508a502062f192c480e34c6cad5402780e2185c4a380270b3643b47258d7b1b8227dc4c28c4d155e13446fb92cf0fd21fc43ae876f1a4e2354628839725aa0bec0ed85ef010127de4a390ed004e166c6e08d7b16a62abc26889f71bed43b6013865d0b36251c8768dd50cfe1fa49a6850116ce261462f84fd1c5e127cb338d38a1db251c87690f72a8e43fa87bd0ed004e166c4a384d1220143b6013859b128e354c67984d11ac644348768985183943b62cd90ed1aa52cfe2808b3ea0cb54d40ac4027928e009c73380271b0e390c719cf551575251e8328593004e01c44a38d7d1ca623ee32d92d50cfe178c3f8876f11f60e5a4a3d0650b26009c87b8d4109a2374433f87e9128e31941b896730a022db24a3d34d128e38ca87bc9150b26009c67a90f7183e0dc4b398501164143de32d88d52672156c8815065804e164c2d08d551b8637747aa8a86a06b166c7335021a0423872804c8b12d2d3bee24f8f509b3b1a2c24f86569aff1a5cb134d678792004a586c82d115d2c2609b9034960f1a5cafd4acd832e0b2248dc1492011233658385151611009e12a858900e218140138255119a246c1c884cb2d85246e12a8eb8919b09540138f1f00e2180c77d849d0c0a180c12a8f1f0cee00947f288a901c210d4042878f12c209ca3c7c0612a1d0fd660485a11819009e33e802709b1037661885a118bd009e58680dd004e0fd462b402781ba009ca6483f586e243da013d5630cee00940138d4909fa312c345849f123624bc32b40dd87ea03748a2878f20ca358c2d08d4c8f1f35ec2d08d5081bb0fd4038867704aa203c06e8acd1ac635846b393390fd21f243c785e30f42560c28288cd29bd2b3606e83f500e219dc12a880f20ca35ec6bf93390fd21f9c3e4878f0bc655b43d095831ade141446640dd87ea19f4038867704aa203c6ce8d6d1b1e2b3406e43f58cfa0fd426c5065a6721f9c968906487eb2c341fa48fb85e223ea832d0651ea543fe7aa8a9487eb01c433b8255101e43fc1fa8e011cb24b3c566c78f0fd2178c3e491472b050fd65668a9f03ba0fd409984fd123637d2566c67704aa203c96787e90fe21f243b79331159a1e3c29d85e30b5e451e20c8722a1ff392c87f8ac0a28b35742d08d8e9baf127c6eb51258a022c62886c501163d23ee245862e91931cf417e407180e216742d088fb1b8e356403885a10cfa23242ce8f55151523ee26888faa21713fc6904e33a69a0c4c9d6855b0fb923ee038859d0b2623ec727850100e2164c2ce88fb16d201c42c9859d11f6383c7198e4e89f712dc27d8d3c9c6701c471989852b1138ce03885930b3a13f4719865f0cfa05ec24f93511a79441e23a82e101c123ee038859d0b4223ec6e3867d1b5e551c46448fb80e2167447d91071bfa167455a89f71b01441e28088fa9df74dccaf04d498caa217c1e88efa91f7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16742cb84fb142e2f941e486610cfe1fbc36187e70f3a4b441fb855b09fa2cfc0aa801902661dfc0b885830a5e507462f401982aa13f433084b7202a124ca5a8e29132626442608f050986244c3bf850b0a8214fc1f78049026a006259fcc3717da37b22adc6610cfe1f9c6268df70622156a50bc0dd09a20374012893f00de167427d89a90cc24b343f392d1142e2d4c5b08b6715c7179c7a94a178a0239144c08e4a93532cfc6fb455b8e9e47ea27dc0dd09f6453457142c38d261a54161406f80de03740138b490ab6338466a853b09a2197c50b8c050cfe1fa43f383c9135231fa2adc0dd09a203741e4866100de19fc3f786c30fce1e743a787e9269a285c5a48c070efe244c99e81331e0a40542ad953d1c8d301e03786611482314c61e84fd02aa311c80a813302e214bc260863f23f5285e01280dd142e24fe0a3893f2cc52d265f08a1689f703741e784fa942f01bc5a48b2500de009c57e8a1716b207747764be589a203725b4cd8b0b26364a5a4c06f004e2d24330806f01ba13445b4867f0fde1b0c2808d811bfa07540aa817109fe0f2409990151c452da6037850115692d26665850115f92c765b485972d652b8e5a4806f01ba009c5f285970b3a2b8c58e94d91f492c76268802729b2197458e4be58792301c5f28c5317b2083c10b88931c8d2da65b4859316c531f60138cd50b26336a5f2cbe5180e244c6294be5980e332a5a4c0dd150203740138be50b3a2b8e1e484d115c631346628b5329d216945574ae389fa14045a48ae317da2be25f2c06f01ba0f2426880270cbe01bc013867f0fd24d345f28c071996395462983110a7654ea603c4fd0a022d3457e8ae717db4054099877e97cb3d0c723465f8cbe19846594b91804a191c1dfd51b105901ce1888c7e80df0374039806f077e0c24435848b180e1c8a1dfc0dd00e601bc012867d004e176c1848b912dc618d45f68be5045a088c63e868d077e4c6c26883c90cf656840094b9189160372037c0730bb6037496b80270612122c26883c92dc618bc7b094070bc607b45c8822b00de04cc1c789cf00ea19fc3f786c325aa5a0c0b991bd231a15745604c838a022ae25c8c0dd091601cc1848723004a176c1e48453016a18bc2f18419280e009c2688f612dc64b5c33e867f0fd21f245c8820f04463e4400995830266438c2c143bf829600e41df801298fb122c123830907a6301e3178ead1d6d2fcea09902097db0c242ed81fb045e2f96b5c8f1905852ebe8b692731fce49dc8d790cd173f139c8174b91a0665ae24e7d03304e51e862c98a948cbb19744e7407381ba1e8403985d7004a59541e796170e1b1944a7c88aa83bf1c34284915280e7077c5c8802701ba0e3c96a85e307ee122c1e4862f082e09b41348263241a49bc938807323d52e465cf80271722164c5f68e791d4e35025cfc02719b2164c66f4b9197ca336202cc05922052e1e0548f4b068125ce0a3838720c20d044b0c3d1077e218a0efc7a101ba00941e481df072b051c4b941df81ba1c8c20c802709a23d84b24856d0c2e19fc3f4934d0f920e544b08be5170e2ebc5f98bdd03be2e7a5c3cb9128f23b141408c1292c3009c06e83952c92122c2688f610cfa19fc3f392d10fd21d741bc838f07920fc4876927524de1a7c2ae852d1226306a1cac4d11ec219fc3f4934d2c92258424584d11ec219f433f87e725a20de4b0f8297071e49d491d869f0a5a33241ca8b869723160c10b8913275a31f21e6c0b3079925866038c83275a2e4410b8cd88f4303740edc48b0bb20f240ed40dd92c2037433e817b0f422f7e11989cd87aa5aba4b0c02712c217fa40fc315103d25863d080dd17be25842cd85a1004e19f4b0789cc97bf009c1c285db10d608ac1848f1907eb0fd416549cf8cbe198465749618b3616843d080dd139e17641ea88312a2a050c4b04b5fa1422b6a3d0c3c701ba19f42d0859b16be1e8462c960f0b363e925afc59b0b46168406e8bdf1cc62d7c5f0c3d51a112f7e06e8b5f17be166c2d080270cfa583c66886610cfe1fa49a6859b0b42009c668830928aa20425efcb5f004a23d42cd85a101ba009c4e6c9cd19a12d7e5af80dd17be19841ea88310266451a5efc59b004e2bec2808cc696bf03742d0859b139f2d7c2808946939b166c2d080dd17be39847538d308f0f41dc26c40dd81ba0f1e01385fe81bb0f1c0fd83c701ba168c2d080271cd2362c66a89cd139e0a746ef8e70878f535c3c34283878e0c6c48d41dfa59a1fc43b787e70e9e198409f8eed2c9e0e5c1418e9f03be4c223c3c0dd0b42168c0138cd50cc219fc3f4875d17c1037687781fb21de037411590ef01ba0e142ed830910d60b2c83683f5a6e209ca15ac2b520050536a188fef08064a1a06ed0ef004e16841c783f51ec219fc3f4934d029a083c3c385e325aa336431980dc8f0f162412e825f24e2100c7f3414d804e3d8433f87f10ede1fa43ae85db029a178c96a8d8f19b234e43c3838928b5053618485db029a0b0c6dcd06d0b111e1e0138d8f1fc62d9c88a8cd887eb168487783090bb619f40138787093a19d41c783791eaa3ccc6dc86612c8e19fc16387e726e21d3c13b823b2a120d3c18a83f49f230e3c33e81ed06f23d548d789131f2143f671785071c1543bea6b85a10ada009c7aa866117ca19fc3f4875d21da) (ReplayFast.packedGroup 6 0x2c3477d8ba9231e386e8c1927688730c0411282311f9e55bc1808233044a08c488a90211f9e20b425a8e1b0c8619141cd817b0d021a6421c8a78873719bc1cd4e1b896a0c0419b8233044a08c488a90211f9e20b41c781ed1c3605ec2698e9910260ebc53c8efb2bf240e65488ffd253a0ff49514e1ba072386a88acfcf0f1b00d40b044c3803232444b84301867e0a0c18d928f09860d1c0a483011fd242bc18d878d01a6096451f478d81520e3c08181050caa1e34a9a914d1f733ee437c927686030cfc18d928f09860d1c780830120430e3c0f6881315050c061a3833f04f2195425a86530602109621289e8860312d453c42838d120a0c4f3822b0caa1924218963f06013df60f68f7c88633fa49b8810301a64452180c28313ce0c6c81681491f9e175411586892c6e1a9451f8301132609e2180c31b06020c1c21882589efb5a2c7be91c0886744fc2fe960085070a0c11882251f9e10cc2e79020a16329d455f83f11581408634483c321621a62219c283044a08c47e7882d204208cc11284331fd2034c2a8915a886710ccab750cd806a45b2219c38f006a05942a8868903da0cdc21986570312149426c866f219a2a448bb91c114f62d4c2c8819314254336337852523064f4a810c283044a08c41198fcf2ade3f3c2a8882d0d120cdc86686570ce205ea7e4d10114ed0a0e19f83471f920a0c1454fc9867e0d1c18d891b0ca6192432a86892042173c7e4518f82c2149c5f75021867e0d1c18d81492042034c149918ea0430cfc1a3831b123610cc1c79021232214948d1ca9124ed465e35291958d124be2810d1911fd20cfc1a3831b123610cc0f6967f0a4a4f4c26c86f9204210c6852870d1ff21a4c21851918d12134c35292f8886710cc77d518f8ca64544431518d9e9e1ca401c4eb39d66165c2ce8e66a307408437c51798aa2454280fd139203d45ce14980eea2db10ccb6e51658caa258425b515b852645424b4cf8112d145562a88dd925fa184a8a9c027297545462168ee4a29b576c27a5147906a52ea8a2c4fd1cb543f6724850116c9408681081df0b22504c87e41df83be38dc2838e10a0433d7c2c890209ebf077c7294e1b9d2e195a212c42507651fcea5e87f31ebe141c70d511585820b2c2ea96469017202c88b510d97c6167c5fa5023a04634da881c68f2c0e114a879c6b32199150604b809d019e03642a050ef8ba646d40cc50ed803252ea871c4b5072a0d12847c43f058e170c9c84ff59fea423c1fe840725413fd694d8ff508024a5a866c6890a963e7a85fc5cf0c693e7e8ad84a70071283e7cf8a0ea1771a242a584e889830a140a384c0a143189c13c50939a6a39c455e8cd50842381a847cff707f23fea825caff0a023332819d08f1f853246567859f157d25de64889769f9f218c8194fc9885a412a44ac8950aea15e49454895a42215cc90c4521912a3f242b98fce88634294129852108620382847d21108024852077c0ef0b8d0b9e1738292a03f376497280ef0aa24bf26ecc5c70b9202740cc48958aea2252541ca831411350e8798d43203e372a002c03d00760012648cc911bb1417612e858a9fd3449c0458149068d10e621c83b294f329e47f494371fdd415625a84c187861302390c4bd25151be639086f8a073194c2a6854f2067246c1a0502fa7be2fa26eccdd91bcd1be66fe8e5d0a2a1be2390d5450e421be27f4d3db07f23fa2801d2c125253f8ea658e5692ef25dc6f1470d8cde0ddc343406580ca0f543864fa59e9e217a7cad0bf0fb222ba1fac5db07e93e4e408862905b6591a231cec52a7e0e84231936e9f231bd480a43f5861209541fa4f71acca3dc418b4f63841e0aaa7b0caf709fe32e27a1c7d107aa56c411b80129d6f140457342c98136025c164485d8bb6026c04b885d058d3a9e7ca8ae682af055c1a844c189820d0273cc20f112539a60ea8b24915705140a088aa9cc71f447ac8145028201944554e61a80e21cc123403f873e00fa72ac7272bad39162808e4a9c531a94b1c4ddf85ba0962684cea927d9147e2ef822f0a3e592ca7d8547028a40e25acc19d057915267ac80650a921f42592cb2503ba2d625a9cb532866424c6bd44c18caa1302664c37120a9117607b845c802f116c00b41e581ea0792223c0ed088d32ce1ae8f62918b12c4462411b8236579a48cc475123125161698944980f19b491747a983921ea201fc401007d169633085a4830707140c14017838a005a5f6c2d91f2507960e281e497cb0594251c4a3096d2d4e58f8a1103ba2d4a5b0d471211e2b825a8c5e1015e41725a4c023016a017ca13429b85960b24180829a872b19541ca4b3fad3e162250bc9cf13274dc416549918caa128c2508855068525ceaf98270927f0a144b984d8805700ac4b08478917b1a2c8d284a511dd1fbe18c867706e209541b5815f2aae21523bccb5109fa13fc5ae455b830e1de4267454189221132285c34309f71954ab384c08987246c42a834689830c6c48d87d310c50e5618d831d06621f4cab38038826b055491391fa81bb0a1449f406fab46260200cc4fb004e0374037859d003204d460084d1195a4b3c3f494b3269a127c1e484b7026650ea09ac0dd00de006401283c9072a167401390ba803313ec037859d01ba285c1e48019155e28ec27e877f117a2a8a00cc0dd00de)) (q (ReplayFast.packedGroup 6 0x5f60b2825b00360e3c1c382e7057e00644114165896a006c0778385070e076c21c801900361a540778697067a21bc1c381ed0292050cb57825b071e1a4451f808b04f220e40be84d302ca408415a86251026377c2668a152d0617bc7e444cda37a10247d5417d871e25c426c817d10262b142ca8abe8873006c1c38149070a1a540778697067a21bc05c814304b6076c51f808b1e3209e46ec899f2ab910d67b384cd23c9096e12d83c900361a54386838501de10cc00c838f070e10e400d8695070a03bc12d83870d2e0cf40a4886f0172557a19ac0550115096e077801b0d2a1a5c19a825b0667015420894850115096e00d83350cf60e1c1c7838501de10cc00c86950e1a208c26c86910d2e142c112823106663e7c12d862d0b0209da12dc25b0c0610d2285c01b0d2a1c3419a867b070e0e3c1c280ef08660064411850a8cf7006c19e805f0286279412780251d8d0cd600d86950e1a0e14077843300320e3c1c383350873208c15f433580361a5438680ef070e1a4434b8335067a050c0a4886f01160c743c340ef88720f24077443981de135c1c787bd08721ef433d82e785ce12dc1128231066d19ee00d87bd01de0cd4348869709a205240a184b10cf6195c4b0c5530b6d1ef600d83850f7a258418082be92c3006c34b86b30f7a258411282310025258617387bd80360e140778697067a0e1c3de8ebd109b105422947bd84f209d416e8e1a8e5f57c41864611875e00e22dfc3a700710b46168872e891f0fac42088348603006406b80d90c210b9e4268342857f264425b40ef80360e141c386910d2a1a5c077820f067a08941198231066646d417382bf0e1a0a641c7956f002620b42aa83b50cae19640f6848f0b7e0c02247c2b9091d16fe0f687bd0f764b442df8a152d06260434f869d0a5e40aa2dfc5bf23411ef688885950b3e39d215fc01b070a03bc11982e7044a006434b91b5066608c419e820f070e55bc009882d076a43b45f982bf026205d4714875f0ec61ef44028961135239cc37d8e489c530064714850117b634b466694451cad38a65b78b1321362b6215fc2bf22992fce1c78f6703da2d5c26146f99a6e0a045f142e780361a5c1c280ef044a0b9c1188233071e0e1c19b817b09a613ec29282330ef21be493b44fb885e3c6cafc906485cf0ccc1188225070a1a5434b870d21e6152c173842f0a4a08cc4b88697236a08c4112833d071e0e1c009843709f61fcc3bc85a117e513ee95683ff254503be00d80ef06861a5c8da84fa8a933e0c95942eba87a1142077c2eb1c52006c1c78385070e1a5c0a4814303da59fc077854910262a0c25a81ed2cfe0e3c4098ff52bf23d2c41a90388a933af435b808b0a92113c06a9535078612cc7a5893881df03bc51f45499d7a1adc22940ef9e3203ba175ce290a92134c0bd40ef8d2e43bc6ec82eb01dd38a600d86950e1a136400d86950e1a30ea70dd4bf061a042c2294c3b866a42ec61d45b7833216dc04d8dd89877006419a83850d2213a40a481430a9e1f642a692fd01ae1842218c38f0861280e8578c3a8c23184450146f98df2077c2c88bf29407026c1c789f31132247c5018f0f13f5377e95284031ffd32469fc8d4a8b7f16542cf902f1ce90886a118528843b15d42b9921a800f08740038220898315441d3c3a722a1006e00d84c120c2006a2dbc2b9033216fc2db80d722a930ee170830c9753199c34e8c3b0ffd2c366ee8de90b2637520efc1df1ebd15de9e5857693cf39bc739941f1cc925868888c3e907309e46ef827485cf174c77282e70b89208e0f78ef48f1b3acc80d4741959629a45678a2d1e1e2b4a253c1d703aa360a1a3c591159d0d061c781ed06010cde3288f8110590c065a991ae8037006c18083370456076a19bc01b066e0d040a184d70d4a0c041188225231a4654876433780360cdc4b0841306390cde180833720b50cfe55b81d914f90c761c7831c86030cfc18d8653068e006c26b84b52a5a129c180830910d6208c138891b20da10b439144a7867e193c00d8741082a428413c810b094d1d061a384b50f1a3af4aae8740906739442808b6a8e83006c3c680891d7a0d1c26884b5067e195441982630152453441c8741089920e6292838f1f7120ce19f801b0f1a022426886551d7209c418680a901be45342948e1a8f1b0d1c00d84b5082d129e13a827905ba0c32247c97724f110962128c9088730ae400c84318bca49e2212c5a30b422af200dc01b019e5bac7f4831d8e5245c40f68813107213f4419401b803640b44f3831b1236193c11586550c9210c4b1f831d096a10e42698165204229e44f3864f0456195432484312c7e194c21282788873279c180c64f1c510a0e50c8501156d006e21c822504623f3cab78439044a08c47e78035060212d400d8ebd0172123c0b08a792041006e21c8337044a08c47e7823306020a0c0f68b0d0d6e2e1c3c6801b20fa136200dc035071e006426984a7102628b45348ad3157e2b2c562828100352e1e1c78e98961b0c0425a955c88730c041a384b508723fa49b881052ab9006e331801a88730cfc1a384b50c9e4284aae94bf04f10c0621c8fe9170e0c0411282311f9e0a0c082825f26e220b4119956f215e035400c8337161a0e6c5d49535229a386e1c78e1a9753134c2649146961b00d41c79103075e) (q (ReplayFast.packedGroup 6 0x3d6a19ccc79120a241c6e842bf9b0a33c4645865b255e074e764875e80ef006c1bb82bf000e00ac435827b061208ac0e9807706720cee6a58ad319d207743ad92ae867302dc7e6833103ba0e643b487670eba4b4495783810df613f46608cb502ea4382198ca1914ae436ca494077992a368c67d8667255e1d8c402962d0d3e1a7403b8d76857f00ac003886b061208ac0e9827b016e0afc19896831dda14045804331a68e4b5499c85050bc61fc4492876f073207740ec8a0e857f0cc415f8cfd192e3f041be4331a68e4b5499c85050a12178c3f489250eba33bc9578c88865f17f40e8c54b28a1037608c87a8805700ac06e801b000e0ddc0e8843312e20cbc2ca8ac51b2a337473f8e5103ba199c27e827f2aea01dc71a432f9cca2afc66b8e731b1a392469b866b03ba0c54185d5750aea256a0e8c1d1000e10cc185848b29fe19fc3f8876f0b260cbc1cb839905e218bc2f192d5158e0774729432fa9fe19fc3f4875d1afa323c67a84fd255e3c9c6b9831b84f605d449d430b83a2006c1bb85a112e1074600d8007086653fc1bb8f5503a2122c33f90b10fce4b441858eed07e20774725430b9af6363c9a392d52c5a14142f189251ae1074600d800708660ddc4b889470b3627dc7198e668057001c0ed830b00360ddc4b8831b065e00ac2ca8832823b129c08e81dd16b500ae01581d1094a5b32197c01b06ee52ec18dc31b061653fc00d837712e219fc3f387f10ede16845a98f5507320c7667990ad1b1d0c6e00d837712e20c6c00d83770b010c6e5a98f551dda3dfa185c433000d07465a98cd71ce609fc6c6411d94fa129c593410d8bb2122c372402b96a6392466b8e731b1a3824286827e800f2f7c00d837700560c2c00c85e5000e3a0473d8ce51d0a351c29e938b0cc644ec3fe875d12aa3c9c24984e30b7a38f2003c01b06ee00ac3c6802b0616006400d83770bca0e3c15c810d063608ac8fa829d064a0c740038591003217945628cdd065e199caba827b03aa18a45b54007803217944f38e6b1cca512c69b8abf19ae001c3fe853d271655d438a875d12aa07540e88f270dae138c08e817e863b0ddc18e431b80320c6a197ccdd1cee199c400430b8056043400d837706160c6c1c2919686370c6c5678d9f19ca351c72d84d11bb6385a18dc31b203239fa18dc31d06360cbc2c88cdd17d60c5417c8397276a1da43b3875d215a0dfc2708e34865f164469f431b93ce0c6c5f1431d9b2a16446c6431b87ba2012185c01b06ee00ac086830b0b2e164c268909286171e341858d3d19b61afc6c9430b8b3a2aec6688d310842134470143018bea3b5a15fccfd062a325a03bc5050bc62492015c01b06ee01dc00c838f057e00ac3528300860b41b459f4301870a15a496c85250fe63d1215fc4d1021900ae00d837700ee0c040158231044a0cec6b3810c8057006c1bb8077021a0c04015801b06ee01dc00c8301071e043415f824f04ca3a6426886a5060a3e44a5d43058672246c25a84b10d321534b2f83b2857f01dc0868eb9057e0d1434b83051d7a104c426430584e6280c2c442bf80ee006400d8377021a3d2c25884d1229a52ea044c5011cb501de15f810d011208ac1c2807722ca0d12044c2bf021a0f242e984b70d66191c1828609214a21640448416860b152c86f82ef9e52161a173d2bd2db50afe00d833906ee465a0e9c38503a50a162f0829a84b73d2c41a416595962b3c2f38ad2821b006c1bb810d02f5056619f8a18821b006c086826b04ca056475c847882b3006c1bb810d12e24dc40ac86970d220cbc1c2833909b20e6c24e90bb09d212dc00c83010a6e015420887f92976113c2479027083205d471487610f9a30fc88695f72045056600d8377021a09ac1328971071e4a3c0b283450caa0c6c26c8f1f02b2208c01c817d80aa12da0b2d28f071e4dc402883310d6e022c06780d50fb2440c27484d8821b006c1bb838f12e204341c381471312059400c83770d4a0e1c74c8699050a34240a390e32c721124af581bf03e242bc3a08c3f2046443414090c5221e05ac7ea4165870e465a0acc4250b4616847c38e46821b006c1bb8971071e07b40868691065e0e1419c84d90736127485d80190986428c0ac848f2975056661f9023221a0a0486291a102d2443a086c01b06ee136424e839b03da25c41c786a5232a006474c86992c720c04851815920960e54a2484e9068a110c224853704ce0974876810d07be038417785e3187e408c40f910c82b312741c78c3b0662050c0a4919506023a644774131abe62c1a077d62b057d006e0be83c901de05941a1817d04b6006c1c78385070e1a5434b834126760ccc0f682e70a160c141858d91044a1334098902114120fac8b34131871e07b418e86490ce212bcab786970c0604c40ac85131092113a0acc38f02b210dc77891a282b31a5434b8f1502b215dc2398a9109f64f1a301c3eb22ce284c2ca8a10899b07b45ab83eb1082123c8b38f7d029a10dc5d74341803603bc0b2834312e205f41eb956f04b60e3c1c386950d2e07b4199831d10c6136426683410b2a168456244cd8d222d5c26683eb099656ec21b89c31e2916062d094ba868708cc7bc86530685142e1a1831b107113365ab83eb10822eba21cc8e706850b9e31689ff06d905f6077816502fa0ad699d8647096d) (ReplayFast.packedGroup 6 0x13f457a4073862601ca21cd00706a101de03b913e886b1fa43f8934d0eba1dbc7b84425900a4db2210c2550aa90fc62e7924a87bb164c2ce96cb18fa51e45f4439b8cfa2c342d09034868317441a041358cda04d21bbc14111890c8e003832286e3001cb5c411b80d2046a1b3c00721b90d167659694868703d44914295a4c60a521a0c0df12050cfe0e087ec81bb11a406e433d8d161ca424f88ae867721cc89743398ca222ac25b4337803e05147a442ff8946058a174c103059505e60bc8c4685a349c493a84011fcd0afe16a86cc84933cbc00c423d8d120922118c3af2c8905261d5814883d307a432b42258332174cb1541e9841a20b20a4c20105fd01de13d813e80373ad400c400780ee134c00383710632006c12a81e900ee19d41b396eb00360c6433a837104aa0d9ca3f937302be052483b41e9803601dc33a800706320dc412a836726e61e0419d909126823e8c34b822504621fbc87980cf10ea226448f89f303d2415a03bc01b00ee0ddc386866f0d2a001c18c825528fe4d040a9c11f2bbd01de00d807702a6001c12a831928fe08ae0b19689095a45320edc61b054d054e03b893f0735050e7ab8b968037006c269801b02860dcc0034143800e054c00d867306321e041bb81430292577c12693670d1a12d417441538036001c339837726821a5434340efa1ee18d2038cad90a022f6a02cc483085613e427981a92bf2113a00dc01b130a001a00dc0ef047a01c400d8025000e054c0a481db04a22f7c1b8878121ee01620edc0070cf22f7c2ec831906e21e041b3836b26ca5bac05c805920aa4dcc244843508a1054e0a48143000e19e45ef878103b6176418c83710d220b44115802f02a5006e0388149028608f4003867906320dc419d833700362272038c23d000e19e418c837106764d047d18071288e1a44112833908725bac411423d800e1e04077813d83b61362077c0ef000e0dc40a4813d044a0cf41cd8f4f0e523f3a119cf5d0d3104f6077813d000e0c641b8878107363d3c394891b049a08f413840ef800e0dc47d182331fa603ba09ec0070ba60afc09e868906324ae40a1814912c104f600385d30d120c641b88fa3027a08941188969133216da15fc3430ba6001c1b887810286052419f89610682089415f4343800e0dc437a80ee85d31a4c174962b0c2103be9a0869701dd0cce19982728523097c1a2808a8183033c045401b8036127c39490cd02862154060407180360c6475584a50d163e8c1128233027a01c4a2b96dc827b006c8d28fa3046219e418c8291027a09440af83911f950cde0cc833682a7006c0a986b706850cde34496bf0cae093419b43d1849a09448b943a78df239aa1cdc33b297502260448b70872b0f4480a42afa84e015c15780b9089603549a243858cee09544074343999200e202cc34302860524b3986790bb20c640a9803707860b44aae80590e350d169b2836682a719e418c803902a6093434a863106cd0d0eab793411f461a44038885485a305240a182d086830cfc1a042918462089434483190cf225a41b583670aa2057cb75885481833e8c0a1814903320c64060849f219a246c126820d05220e447884341833216fa19fd6eb1f02058cb0a423dabe64e0c11e820c8677009c0034339933256aa198ce1b04f10b4634886970456155401c8657096658aa15fc71b0d2e3e8c0a4967306320e9c48d824d041a28fc14883c91c3609c2115c69707860ebc16841519e4e0c6c957414f96d216742cb8d8680ef0dc4003cbdf000d00ae17894cc800f006c1bb802b0032001c15f80771cbe0cec13d886b2b8501de15f801b06ee00ac00c800700ee395c6968ccd137a392455b89c10cce0c540a78bdb10d609ec95792bd10021d7c3b087630eba17cc2f887530f9a20143b491fb06a23b14999839902a2137c616414f862a199ca2282810ebe1d843b192bd10021d4c3e6880505ee0bcc2f891fb06a23b14999815109be553a03bc2bf00360ddc0158007067201dc11583850612176c43582cb04f602dc00c833103ba0e643b4875d255e140457f407786720afc00d83770056006419f807703ba0e643b487670eba1f2496886fb029e338c66b8b8f196a14ec140909b0b6a05d427e8419233233020a7c1dd07321d9c96886fb0ed61d4c3b4875d031a199c18a8b2d04fe4abcb27962d26da0d440ba932d0a0a053c0bf870b0d6a3a7c2f78e3b1362385203bc01b06ee00ac00c82bf06720cfc565884b145a2afc52b853b05020c5443695010bde051c75483951f22123ca04807715890cfe00c850116de286457f8ad903ba1d6ca224339857e006c1bb802b003229a464081dd04fe140427e85050a1a2c4cab98d232b2a345c64884a502c219d426742bf80360ddc0158019000e366c15f8bad04560c2440894a8857f32546d18d8314fa33ec18a96771ad6363427e8d77094a14ec4a5828110da52a42f78147072a123c6ca940900ef1e9445e402b800e00ac435827b053a006c1bb861700ee0afc72f8d2d199a26f46c18ab71382199c9578315257a1d7c3b1875d0ea620143b4964f06a24ccc9b6839905b205442348454857f01dc003802b10d609ec15f8d2f027e333a15fc007005621ac13d8077057e0a7430b934725aa4ce423487e90fe21d743b78399072e03cc16982fd0e720ce409f838111b6)))) (q (q (ReplayFast.packedGroup 6 0x94613793830aed03a6339822b06ca0dac054933f09e902160f6806309b215a4339803328ea14944f787d3007256749b2839101be0bb424880851a86197a031c06328ea1362031c06304aa13643398251049a17843438695066203a4131825f13250cc62f084d90ce60cc40a28141096a00e473093d10c210cc605b8695037a55bc1b095930d6503a626c86730d0e1a541288331096a12c419b80db06d23cac07443698bc20954128827916a2267c47582eb00ae0acc0a585c90d990cde26c86730bc2114c02b814b023e56841c89614866309544f781ed04a209341b0852506622d4c19b814d099a08b41b48012899b09540f6824d06c214941988251099a20b42578fd8899b05345a981ed0fa612dc1b4c85f088a1acc43485952d1d0cde0f6833686c313643398361093e1b347d343378a4a0cc46a18ff121ae05bc37940e987220da2042c52503da1ecc9fa9683010a1f145488a6f161102168018ff080c7136433986870d26018c9b8808501d2090e38f95fe810b018c9b884d90ce61a1c349808501d31adc96e408580c64dc426c86730d0e1a4c12680e90026114c04282ea81d3095426c89ef00c64dc412f82630ce61a1c3498251049a015420884af0072217c22780e90d9a195c2d485c304850cc68c191b8848707b4359886904862d4cb4785910b2a2cd2031c4d90ce61a1c3498251049a018c19884cf096a09e4186810b26ad0cc633986870d2a0cdc266406384a2093433986870d26018c26784b50661018e33986870d2609544f781ed049a018c26f8dd71fba59ec32883d1284d018e339825504a2093413c830d01fa042ca9a8063029a0f5c2578039021e1b341b08d431fe2435c8dc816f0db9090e8d4918b233e416416782428dbb435c842883b2371184e23786128d9b0c8498f46b5974e54dc5ea46b387221b8a33dd5eb12e5018e03180128cbf3fc48dc9217252a4a240768bec8c875b145164631a422119490b42d58a4a0ae44bb8d43252907e60fc82d5135918461c480b72c8a01640dd9593075d16f61c492df2d5216f2160c8e1058112a619084a88c13175ca528f2f214e56fc4688eb48c07217c3ea42a3854648d22ffcc1d03ba28ea2f9c6731fc917c633984d3006615a411c967b29190cde33984d31bae00cc11c8fdd066d17aeaf8901e82a719dc0a945bf8cee44fc794880e8b7b149475145b79dc600e22c0c145209a12da2bbd59d29f90e560a28394889b1a2c12a844d2d1245342b4c6730ca21954861444d84aa51fc1b287591ff1112680a849f2812050401c842b00b23bc427c84492bf211321b0c49f06c23c6c7b786532d124cfc1b4454d8ce609542a585870c121a241c89030885b10b4b22450b98da164463144ff977a085c61844fb842e2f5a1b0cf1b0fea0d84a9a896c89d3127c8a644df8fa60d9a267c05d0471054e0a9947e899b09d413c825109670c3497595a6895312a4487448d8136025c16343dd93c241b4a8b41df9d72239a09cc689027102c60588336810f45e41e1842d056e1142019c033063e0934aef407380e6021c0ef8073029e006418483d3048e170431740878916021a1dec5d3085a0ef20efc00700e6006433e85a10b2617fc268848f06f210cc292838f03be49da1bbd34d0eba05421b8c0b322590a3e1478628810f16842ff407380e619f40a784b3003101ce00c85a10bfe123c00c85570cfa053c2e9800707ba152c1bc85a10bfe167401284d10792197c246867f0e5e1fa49a68087041e001c0398c4718a63ef463740878792152c1b88279049e021c009814106ee130e21680388967174c34486a525bd088e111822d213a2382039c073064d129e9978f22891b12349ab4425884a022a251c1452a3d06e623c81b888931124a5b4479ac0612da0aec15d2446091a212c10526ad0b9e321869882f34a7c9ac4151862e2b5cb32414f800e0b9c0bc84790cc2167400c8425029e152c2518151094e12cc27f8e3e8967164c35f44a78b3a442a0a8c54b094e3e6c0a88ad0894f4ac453344a399f2368427f8d750fea0d842f1827b2629053e17384790b2616742ab814f1cfa1afc69e42e788f216842ff80190916128c2fe854b227e18bc3fa827b05e20b9cb6c44a38b4217fc00c842508f2164c25184b3094e130c71b8f8d1ca5130e2c984ff292a387a253cd1f09fa34a2251c59309fe12cc6b944798b26167423c84a6884b05e423c83110cc216842ab85ff0b3a00642518b1d16e62c442a58151169a13448558b4482a3054421287f48947164c2ce85a9091612cc25185fd227e0cbc317827b05e22c6c95e8b15119a4ed2251cb6d16962c3c5908db516a911e62c9859d094611e46498c7f1f36295223cc5a10bfe0064391842f08f1128e00c8b0115fa2bec2fe854b0fea2bdc7de8af482f316742d085930bfe129c251801902f23a9c00c85a10bfe05e42c9848b098613342fe913f03a218bc13d87c505e24af49da8c12899b13fc62244c3aa72306a0bcc59d085e12ccac4817918de278c212c7630bc61092259c42f0e45129e00c8c05180617f42a587f515bd128e00c8ae715ca0cbc5758add2a8e2b820bccc0f02a205e479343df8d12065c36e80af885e1ca42e984a507be3c6c251844f015e1c0c2f58a1a8947174c3108a1b21ed11e67b0850108f1123e21785d309a20f2487f8ef088f3) (q (ReplayFast.packedGroup 6 0x184630889128c6f0a042f3837d10da1d8c31b880513010a9e153920b0e69120e24195af007112b60c084ad1edd177e2f3881107a6083c13d889110024b1c3e542e18a76200431c886c82bb1334170815c899b20445f383d28493083c1244449841e25aa216c43f09f10f162248a7a851f13347e442298bbe1c740a083c50a8a4424b6a8229051e00e21e2c3c508591c762ef96d51e85177e05b83890bbe56c4117829a8df31be469f41bd837a04cc18b8743269a1ae43b4881905f506f605b838913d606f40e688e88df31be438e93ad269a1c8238ec71d05f61d74390c7690e42394238ec20f0e5e09ec14f8beb0c520c9438e472f864a36541cb8d3b0ed24d343ae831705f604cc13d820f0e3a18a4ac387d11cc91c866ca933115891c766ca8c6316d63e6c562471b816e1c6c3b4934d0eba0c5c9a496648e370e641cb81cd05e21bb440881751ee51c568a4960e8df3001c63146b3a52a1c84891467d98a616446264379800e1acc33e837904ba1c5444986f88e2b135c33e47038bb626da359c67d04ca59ba33ec37904ba001c33e8c2318c630bc63894f52906198c6368f2f2c1e160c57485ef1f32315233ec26104ba001c1ba87150cfa1c0c35947158476001c4e686a309a61c546188c2b17f628d400a8155069a1b14402871a8e2b1a8c26987150b2a317c51d8c01186e0f8c0aa8c070ffe1c6e89d85e30bde18b42e785828e2b134c6018c65147a30e40aa834d0d8a201437d8c4e8e071c0c615859118511c0e2cf859918b11ace62d87030d651c3660d8c5305f22dea381c59f0b2a318237cc50b18b91bd660f8a3d03ba313a33ec25d13990de6003867d004e0de2379c0212d31098e379826311291bce2b98ff28dc7136c29243d9841e265a1e3c6b3078e3792145c3d90516542a103c207062d1ace3598a8a8dbb199c1a795a326651b3618890808d67371c6f38d590c0307742f8c5c90b9b134c00a45c9a89e1bea00ac6b3002a35322bbc28125920c5a00ac0151b65150e79f948b086e3ad200accff002a17342a18da9062615dc878869d041e1ff4402875d0ede08dc1be8397165609ec178829f1762177c4db45778a8636a400a8dab0bc617a42f78daf1b5a151485e827b2b36083c7bc4543802a36ac6d985cd19fe35342c98db10b2236bc3518543042e57448788d3b1b5a178c1b2c2f106c9150e00a8dab0b2236bc5d880151b5636cc67f8d4d0b2636c4a3a85db07da32642f187db26da083c3fe88050eba1dbc11b945b07122caa00acd4d0c02150c2e4857712b2005464c800704aa17c200ac5c91b5e150c6d98da90aee178c2b6895712a60054359c007184900569b688050ede1ffc3a987fd269a1f6c18893252bae0e5c1cc821304324c3c39381c32002044417a86f7002a1aaa300c5430b9236bc6d4859d1b6117262bb85fd0b92180418485770c0a18046d3850116560e2405b907d0cbf38e41e946018a8636cc6d485770bc62ec40038c25042e18043ed8c988c03001c2a1857712b209540138db128ea17c61ba8ee900c5150ea3e81fb176227b46d78d4d1932150c7ac82f9000e30941078ea08aef15dc3008daf1e1217c46d284371ef517c62f88db11b5201cc3008daf070a15da300c5f11b6218042ce8da88c0353840038c2519320c4430087e9269a0c9c308c20f154918062f88db1267236ca2f8c5770bd7152c8bf45778aee172600c8db08aef36b40038c250ada25646d985c91b5214ec2bb8daf0bce17c410c85eb19320c44333952700de20043fe8e9f269a1f243ee871d264a560c1d281171fc117c66d98007184a25643ed8c990bd70dd49af80628aef17246d48007184a0fb45d882170aed17266d9866f1b5a001c612854303f653842c38bb1193208ec188930f00de1d446d7934d0c66083c10b8fa11b5115de5d88dad2ba233fa037c66700de0d3a1c5cbfb042e2e02060c01d018106c60d8838a846f1dbc3a687631ee108a611b822900710016002807c8ad314345c1454da27218b226fc09305ae26d2267cdc103ba354a266d68f2202075c6be444da17e56da224cb2503ae39a46c043b39b162d8c0ec8e4686d30f0c1d94361804e01ca0bccfed1fe2139c7ce401f86d207f4af58007052644e43008b0713760d84b3d8fdd003e05e444143698d4607f414991392bd618041b2c5cf0c59077e0ef83fb08123eba1b0c1fd000e08e21a0c083068244da19bc00706f10cc6516828114d10c1e0cb82cb0c4e27a2176c4570fc90b561fc895084eb4e8c9c984bd08ca1cc41a5426f808201f43eb80ed233509468d5911302da3f7a0efd1c508063eb20a9c40b07fe3fda0a6c177037d03a6a1192b2810b1d1c0a5885f21e9018e03184d9010a1534b77844d01d23ae40a940e9a6ce1a4c33980330ad212dc4f281df006a4e0c13b958126e2104406a9502810b018c26c8085029a094402880e884a34dc426c867304861a1a0a6c08509b219cc031814d261601443a38c6a829b13642b484b700aa03a604593650aed021603184d90ce600cca3a808501d212d417681450282577c32984492c661a4c13b8275060e0aec2f582eb029a0b52074c673006615a425b80e90712274c1b289af06d63b8c761933f2706564c77888d104dd03a62f88250810b018c26c85690ce603a4042874705da09d44708f2b21e90bb63398033099e) (ReplayFast.packedGroup 6 0x464c3c392150a62116c3d480e3011e11f43c987910f2e3c2c389802903ca028c00080450076060c8eb8fc304d2482417980a6805302a486081ff2326005c0c68191005102a63c39215007e485c0ff91930a62116c3d480e30086066caaa80a2802f00fc004865509b613d400b818d0152002200bc03f002e07f490840178156464c0239069007e005c90b40ab808e41a43c39215007e485c22d80090f52038c29881c5241a02ac88280ad241e02fc28e87ab2776400439840bf807e26fa056d5551dcd011e0048047241a02ae094835d02c1011e3c39215007e485c07d91930a6203e4071910512ba22ec38886ad098900fe00487a90f0e00fc0ff9193031602ac90781031f86034413786c90dae011c8a78107025e02fa023c0ab241e1ea43c381ff020603447e1826f0d921dc40568009242a04b40c486bd008d04be055920f0f521e1c0ff810301a23f0c13786c90ee202b48c98009242a0644097914f242604b40c484db0f11040e05681ff2326002407c906902060644054914e820f53b490684db196605fc08c9104815b0634055920f0f0e48540838fc301a2188c0569068820f0634081c0ab241e1ea43c39215020603e490490691dce1b7c3cd96b124321d6490640ab801200fc0ff919303161e1c90a80e301563f0c08180f9241241a4047921100da1164104816b096a43040db8043020e028436a87b708ba48320b5c1ff232602ac7e180f920d20824209803f00121ea49068cb3220a05ac504420983361cc20c5c1c3241a32cc882412f8336107a055c1ff23260a1c88281c300ea034403380090f0e4854071921108b20d0c07e9209094e1ab480991ff041202ac04a80912426453c096812e8157002403a81ff232648441a180fd2412019c143910503861e1c90a845901c6034425386ad202647fc104803f0caa48340c5921905ca246409692e101550a1e01f800919664832068c1ff007e002432986491e0603444ae41ff81a603543a2906902023f0c067885324120024143829d054a0a848eb91ff03fe0a4a023c4db008d041e00486490caa034c14e82a10689011e3c49212807f00fc9088447241e03e483480470f0e485425c89a30ef650b47858106807f12e4223920f0f0e48547e19211008200fa223c787242a111c22c9210868b0d148ff44c59f86129e3d493ea888f12e43c39215241a132c88284a71f86111c7899192894f05ac90887a901c6040c08092092326070c006845d859e3cec8ff416b82d6040422e919282d73f0c0b5873088bb05a43984447888e484222bc4572425107e3c690c0820f03e4834810123263b6c86080e30146107c0c6819109b600a6422914e801300243c3921501c64844083906908ba040c0809209232600a490780470c3e0b543ca87931e5a50b478589a3083e12e4374436b83221dda014c45d0206482408390690f0e485490884590f52038c1b591d71de600a436f436b88ba00243d48f032a6a104c26484cb098a0dac32b856109a625c222ec10720d248447e18787242a11643d480e308ba3c8a233c4b91345117601d86cb0da63c2c3cd80a30a0211f21a1d0691f861e1c90a84590f52038c1a1879508fa1e1c2999214883f038c76d80a31e7a1eca083c0090f5203e407d8fc32326041c9f58787242a484422c87a901c61b4c3cd841f08fd111e25c84cb088e441220fc0fd24121e1c30f9214820f464c3ad8fc2817f1fb483440098f0e485406a80d3242e116c0048531232604043a281071f8641a490487a90f0e485407180bf1e4507f690b81fd2426034c06a8787242a14c48c9874520d2023c0808fc300ce041c904845b0f52107c14e82a50542475c8ff8c211da248642d482d30c3a25143fb85110bf61e6220fc0d301aa1e1c90a853123261d1483481011f860a1e3d484a7050d07f63c392150a62464c083920901a603543a2906902023f0c22d87a9074607f414386d90daa3cb43b893f30a0e10720fec7a901a60a7415282a123ae47fc76885a9083e1f943c54009a42e48443f690690012464c00bc1010f790026047806d0f0e485422d87a901c6117400b8787242a116c3d480091f86040c90482cf23fe1f543ca87931e5a50b478581fd24260e8c9f98887083a12f48a784db26fa44120fecef323ae07f436840098f0e485422d87a901c600241a1c075039a1ea43c392151e5a1ab4798895d02de430406d84b9134612d49074017a4320d0c90481031f86041c8c9806d0f521e1c90a87410fde1f8c3ca87910d5a119c3d38f310bee005c4ae816f09721ce23f7c3432412041c8c981031f861e1c90a845b0f52038c2f6800908cf1ea479686ad08ce25bc79884b9220a05bc39c4741a326023c3c3921508b61ea4071845d8306505a1a1c08f00da1e1c90a845b0f52038c169861d08ba0d0c3c9879123263c2c3db8f5b0202072c8a78fc3220a00ec3a047ed81fa03e413b47e58d5a3c8a15bc2b718d11f563d48787242a038c23e47bd9f8600ec3c3921508b61ea478347b3a1821e3490947a98f0e48541ff92108f4b453c47191048f1b06340c8914f02421af23c3c10b020a09da3c0c1c50386485c88284cb11e51d6e4ae816f09961ce23a0c12711fe028a39cc0db21811cc625a90c08e5f464c7e1895d02de3c048604721841e3cba098ccf702611c76750802b0fb518e633585e92765))) (q (ReplayFast.packedGroup 6 0x417c90c40758082001490992110746117c3bd804fa85a001490986e30839010690880052426005c02790c0801b48440029213002e43041fb8041001a013e25c84cb27e6013c882404187ee001490992110746117c00b90c1007e00242078413242a3f0c07a803d00fa0094364939307de2254122920c801b0014909921108be01b404a803f0012483c006846d082a3f0c076848527ba009444a86c90f02029c3db400da41e0014909921501ea484400682d50f2a1e4c796942d04061e2444a84db2a61003601280090c3e186490491072431001600290690082464c00b90c1033604a403f4005a422005c8608041232600148a7818f0382024403a843b242a027401f8009001a029e16680e0808b170467b400d88b201b407a853323f90016022807508764854002920f07f21164020919301ea027401f800901c20b3413e84b9099644140e1800c808b10ec90a8005241e0fe422c8041232603d400b90c1007e485c02281c50a62078c23e818f0f2a453c7968103134501d621d9215000a483c1fc84590082464c07a8017218200fc2388427242e01140e2853103c611f40c6818f0f22453c13a92b72209013e9809000808b48443878045007e001490787110d5a1f5c7e19217002e09d4023c0752209011600280bf241d0106020906908764854908803f000a483c0238fc30fae1b4c3cd86c927261ab40788067014e080c02291052d12453c048804f0392541490b404f88b20014907809d00124f2416680e108e648642f682d4808b11640538045007e001490780471f861f5c36493a30d5a03c403380090696485c13e873b229e0b3404881c72791011600b90c1021e04440224047808241a4002920f013a0024027808b07ee48441cf845901ee011c1f740a7800a483c01f80ab0d921f5c0538fc2815712e4002920f2726268c90840a789720014907921101ee268a020c005002e511c0028017218201048a7819500fe029c93e8017000a4304020914f032a01fc0538fc3241e012c05540a7882a029c26c4041800a483c00b90c1007e5a24882811104fa485c9088631069612f437f878307f61aa2002c017218200fc21f90690082484421b921500fe03ac0cd81952326453c7928fc3206600143649689220a09d413e921680ff030c0b18017218205ac08891050226453c087807f242a00fc00482692412187c893968902c213540138ace82c7005c860816b02224414089914f02c640a44f2416ba42a03ac00b90c1008600fc8744163a42a005c8608043007e483c77386d91e5a1bc409d8017218204440899105229e5a242339210815700fc055407fa422185c90a80172182010c22c8163241e0fe403f41638186002404240c3802e4304021803f1f8640cc05540418972027401f800900820fdc209840f24223f0c90a8f3108b21b249c983f3008f225423981828083030c020816b1f8501060b18041008e464a020c0172182066c020404782c6011a0c1c8cf241905ae004833482c711dc0048085206504ae00b90c10336010c01f910502221ac4095412f8d464962095c01721821b6476d4129886e10ec094920f20d21b6436d8f0b011e039c9dd8713025e04ac8a7412f802e430401f811306be13f419f412b802e430409584ef25e612e42659001220904ae908806d0012485c31881c527560b344754129802e430421d81079db641a2081c4b9097a5a2488240fd831a1c1a072c7d727fa0bb2068c0070295030e21b9214815b10fc22b847c81573cc407286e0808303d401f803b07c900a67e1803f25b5005e0149215096a483c02084d1002e3f0c90880f70406225401f84d701a2030c3918473134602b405540f7873e1dec79687730f2a16348eb8269241203dc30f82d48187030cb638abe81a317745f096412959030e2c98346802f02fc01f8016808300a490a84b5241e02fc01f80092c7a3f0c00bc041002e1f5a05fc3f9242102b61159105097a14a490b40ab807e149454892168053002425a81f1241e1fec7e18029232502a654b87a1153900a62048028802f484400b86ca814f0ad4074403f807e028e8c9800903e1011e004804680ff03ac41780a2808f00ec46c86cb1e1603ac36380a2808b058c882403f801201147e1807f220a05a4860808500a21fec908920f242a0e7c1fc800701ea00fc8a7804700fe44140b490c1008a3f0c0288009010a483c3fd921524220e7c1fc800701ea00fc8a78459038601a4053807f220a05a486080451f860024042920f0ff64854908839f07f203d422c826923ae16343ba87950a6611f2053c091241209c430f8e31059e483415b91fe807f04840a5818d035200fa03fc0451f8601fc03ac0750256002404284b680eb01d48608009010a449c8eb93c1241e15740b1804b09724844318839f07f60eec35440858826015451f82692b0101fe0228fc30012014408f870880eb13440b1404582de0114860404786d641a2022c075096a483c93e8028807f1ddc8344029a422010407680170d9601fa00bc7730185002606780090c9207fc8c9802920d203e47e18045031a005c0b7872f21820c6402b8084802f00a483480f91f86019c07e9209007e485c0ff9193038a1e1c90a8531002e116c00487a901c64fac36486cf0da61c4c3cd90d303ce1f8c8a782f51eb50116014804720d100a601f921703fe) (q (ReplayFast.packedGroup 6 0x164c62641298bae1c52093d4d706c2313208ad0a90b05041e0138c548207127c80a929f114e06a47b740f78d2a12ca078c0f1042e0be415680f703420cb207bd34d0ed2067c15e40f1842e1cd439b931d0eda2d6419640ed81ea03b408189291a4e03c407b410381da006426b8d2c81eb009c69680f189ae03b60768d2d01ea34040788c790206166c6944103800e184460540f181da009c69640ed81ea535c07680f11a5503b607680f59a4e03d469685a11a0103d66938007181603d4484837526ce1a3407ec4d300c503b626980ed14bd03de0398d2c81eb134cacc8a5f18f234440aa80f519e231e469792b12bae2c2c3628753100a1dac07b936d072e186c69540f798f234bc1c793bd1d9a085c5e48b9481eb08ac69790b71a3503c626b8d010b3234a2076cd1109ae34042eb86a328ea31e42b88d2907c6001c60580ed0e8648ac5f08b0a81db344463c874f0f3a04d2075cd1714d2055464040e596fa3a1c5ce40b980321be2055c20f042e224c71640a989ae02a414180a909ae001c01e80ab14d206f453e40ab8152135c55b950109ae02a426880ab000e212c0658abf007a190c24f863d0ffe2a7455b86fb15a502ae05580a909ae212c1e480b9157e0ce487240b989ae134405583c9000e02e40548ab7153a540455b80ad159614ec5678ad302ca199457192a70ffa10643e4964506622242061c4fd156d02e605484d709a22a7455b850d15a502ae05484d7050502a605580a900360d8455e40a98032006c01380a9227e0d8413d8a51027e2982054c01b004e02e426884d70cba02a41b0867f25a6030a065c5d72291030e37d8ac0817302ac55a801901720d8455740b98a8a5952055c019015624a42ce8aae815700642ce801b091e50ba00dc3cf003500fe24f84f5202a52449f2403d807a290401f8a35015628f4a6b859f147502ae01f8a35007a1664520403f807a290426b80ab148500f6061803d09ae2f8451a8a3b017200fa01eca43007a013c51d40c39ed6281205fc5fd0bd500fe1fb968d0bb2030c05f858317c228ec01f907d273a193429294091d464c0c9b88eae8187290cb07803d147502fe34483f7179210cc5f08a3b146a165451e40b9807a134c52140ada53e127c80a80411edd00f600c859d0b26290401e8a3c8157168c2cb859d146a28f4a6c8a3a814f15ac2b18547044d02963ac836e81473ebc0b48f8e810b00642c18e871a8901fe0038c2e80fb57b42b2407b8b0617bc638404b871e012c00a40758cc64eca036c0d701b21852033c5cf0a9a42f202dc64526c1012e0a992a108063fea023c0470095013e1ea801a80973adc6294047804e2f840398c5a8083015c09081a9029500fe2d4803f0bc6010400c8a42808329145838a3905e228cc2b484d3146d00fe51c8a450d221a542808a052c662874518828105c100f61c28a2f227e09ec09f8a30805300bc04d801d013a08e42ea85ca804700dc0118238802f178c9d9400d972e4774a224009a8d64d343b4866706221d0c35d874f0c821f6c75093bd2a824c3c1cc82d905ee072c25d84690a5e553a002c0a3007a01fc8348029000a019c9b88fc2800b003401e92150a6203d4002921308c2071404a8017218200fc004819d23f900260259105001200a401e807f20d24844020937120650106002921307461ab4796803d242a03d400b90c1007e032c02095cd1f85002601e807f20d2011c907805b012e003490a853101ea071428280052426005c860803f00121c443ca81e303ce4bc40c6818f05ea02e48a7920905660aec09392b706764de4279404b807a003490a853101ea071400b90c1007e012c9dd87110df9012e00b90c10222003401f834b2421011e01e807f20d2003490a8531000a484c23081c5007e03947e18405076a03d423e87970e2603f40f14029801a00f490a853101ea00149098461002e43041fb8029241e012c1d080a480530fdc01e807f20d2003490a853101ea104c0148795015900f600b90c1007a483c025800d000a484c01f804f229e044c0c784e7008e04ea027c03d002e11e2023cf751e3901060068017097a011a01ec075082200f48a7804109b64df2020d21108223f0c00b90c1000a484c03d86c90ee23cf201ecfc3002e43040029213173e00360069211007a0fec907403d80120034908808508063f0a006d217002e430401f804f014e3f0c01e80ed00fa1b2c785800d088a041a006c03f002e430490b80a71f8600f4076807d0da61e6c3649211242a01fc834800d220a070c055400da42e013c03f906900b6025c90a800d0082005490880052426117c1d1803f002e43040538fc3007a03b403e86c927260fbc33486d30f3601b404a80091e0602ac0e0818b229e48340939097048a0d8c90c83ab0af600e40f986a7022a045c1d6966a8157025c002921308be0e8c9c983ef00da025400487b7059a038423a92190bda11fa03fc0172182066c03f40a7801202140274075888a04ac834404f801a001490992110746117c03a83ef014e013c07680f32412267c131404f814e11b400292132422117c1d18041009e01b404a800901564eac16680bf012e038205fc009014e11b4002800d2aa61242053c0052426484422f83a30082013c3c9807507de01b404a921501ea59f405393ab015707040e187a4814f185c2b682cd0bda) (ReplayFast.packedGroup 6 0x7060d08595017e298a033cf2f041e06843518067207e29aa0d0c1a114b629ac534954701d906860d08a61009e29a20d0ca690032164c2ce8a63065e299a0cfd31d049218ca0b0d4751499049e1ba800709a6135c031406fa6ce0e3a004c06f151200246dd812a801329b4003812706c22a34547806f151205841e38829104a00f40cf8a21017e2a1c29c80090341067e0938a8f053a067c52c41a1a8ea29220cfc03d00de2a240b083c7105220941898d3b275a566c74395dd0e8609ec16781c101e64b4489f8a87060244ea093c361151a2a3c0b083c700de2094003803d042e084c51083ed28ea29642f18a490626199caba8127276603cc97186a082c30584546819f0b3a04aa0cfc161009e2a320b0ca6d02c2001c01e819f025606842c88a86834315b45368007007a0584547819f0256534451081a10cce0c44037882514b2186c3ed81270d42228436e41a180de2a242ea86670c724ecc1cb8a870bc61da42a585c70eba2e2c52c419f80de2a2484a8a2108923cba0b0ca49000e00f40b0837500de2a24344882b01f901be5478007007a29b40d08557105220940b58311033e0f1c2f39527290201bc3ed87fd05f207d4107934d14425aec99285370092072a0cfc1c70342155c003803d02d629b40cf86a30bae07242f185ef0c5a3f1c54341c98bae199c18887db26da4ecc10787ff05e25abc3a989870665071e0d08557000e00f40b58a6d033e071c1e3812f26762a1c32285ef160a3de20e3c3110bce520403783d90fb50686547819f038e2a0c003803d151e04ac53681c9078e179c0d093b305e2177a0e5c5e72a4e0c4433387fd100a4d343e487dd0ede4c942d783a5022e0e640ce81ce839307241078a8f14da001c01e81a10256067ca3a830907da29242f1866726da20043fe880504f64d343b78703264a0e640ce8a08839306845478007007a067c0e483c728ea0fb481f8a4883932a3c003803d033e179c52c90f1038f19942e641a18256001c01e8a21042e574452c419f8b520064546419583ba1722058c3890161021e2f080868323153c12b4047808e31b2064c6070191016601b805880a7014c148418f8bc2423a0abc66d02ad062eb3b863f2ad5062639990bd04f64b0a0c1c2491d4105ae0958161027505966ad82f9177505860b0816480fb4d9c34994a506ea4da433985452daa42547978eb500fa17cc1e88341075216da0b0d3670d264da433993a902c21514b6a8f2f1d6a01f4301416186ea05ac9b38693294a4da40b08dcd09a600541e38299030603b46758b931a0e296457182f9111e1df20c1c673078e06240c18bb31742180451041899b8a2a243008d568307179c1409241125a0ae20b5c1611a1a17cc1ea93611062590475a853702662ef46f189770aed059601381611bd2342c0b28be1166d05961e38165062e1d0c96894d7283e1be20b2c13715190586a3a960f02c23cbc1178609002a009c0b1cdc91bd22cdc6ad81d90b910586a3a960f00323e2a0adc5d7294a08bc7b683cb13ba0c2414d969f21cd04ee0958be1200904ae0ad812b28ea327c09d8dc082b7374c013897082a73ce4031412b8256354a09dc00718520c446ea84d3002a59dc542412b825625c46e08dd5150a133c2f8412b800e37046148dd5078e259c68183130a022cc427e8db7093e06f4a048bb505f218dc2b48dcf002a12b4260896481071d745764017820e314c0418c4f002e07ec0a98c4c820f020c627812b027602fc083413b8106313c09585fd002e07ec626807307da3152095c12b002e020c627813b071241f432585db273a1a8c337868709a61f143df85bc8277005c62b8c1b09a630d45b08665095655d2095c01918a9020e041802718aa005ca3a8c530cfa16645408c268107315c60d80ed01062ffc823936d0ffe1d4c3fe875d1e4e05d43358017007a47ecaba8c35039a2d840cb86ec824f4db43fe875d1e4e072495787ff0ea64eccb27957506a203cc144811903f21cac39685190a2e4eec752817f03aa056a041c0ed208e306c5ff8c570cd6005c45988b50bd217d42fb85750dba0a74b27895b0ea607143b58455072d005e09d801f18a6005c6278599184d007e60d812b02c615140b08c27002e313c0938c5518ae173c351947517fe007c04182f105624cec3388c3507c65b4451c40839d6a173c21b8634803f049c62a947517fe306c09581631e5e151462b85cf0106171400f85e316c255ca0b1c017189e05846138595189905860938c5509aa049c62a803d28ea2ffc61a8c5702c2310485b904701d905860938c5518ae51d461a8bff007a42e407640178256049c62a801702c219bc35188170b9e517a0b0cc1b18ae005c095854b024e3154b2d8bff0cce19bc2c3823b0e1a4ed41cb876b0ea60d3c3fa830f21761f1200bc017189a04ac2fe8c5302a704ec2cf8c268277049c26b8c54802f04ac0938c55002e314c2fe8542802f04ac0938c551836315c5bd82f90be62ffc33380170a9619bc17790bc826b19bc9c4412b8256314c2c1813517fe306c386948118ad04d60938c5509ae049c62a813526ce1a341ba88b701f904d60938c55026a04ec2f98bfe8277315c2c1812b18a61c34a408c1a826b313c0958c53024e31542cc84d7184d04ae2c180ed024e31545bd947517fe00f400684d31869049e0938c4f009e))))) (q (q (q (ReplayFast.packedGroup 6 0x4222018c0310292037c1c8813902be10a407c4149829202347c283d2827304e49c183d2827302dc09c4149829200c405b81770ce219cc1c7815f26fa05620bbc0311e76057c869860b01f21a24559415f816e0244047904882b3023c8459087207612f44bc898b0a1225d20a4c031016e178478b85268273023c049907080631a2c5e480b70712023411485e109a6135cb6b849f09d250240c0803900620bc40a68133028e04e40a489171216167c47b4149815e005c4528569115904e649080af1185046627e899c81f34e449ac40e190f2034633395ac816b3b7caad82bc815f3d1c7c4409b8ba6112c22980b3015d025e08280e080bf183433d405d83ce005a026c197009a148c010838f096a065c268804d093a160402e81470266134c010833700be04e4352960f12e249bc2048fe680bf0cdc00c926f1fce017c1fe927080bf00246ad8dc9194a1b34617405d98ce022c07c81ba809b134c02e804d0282065c9ad86a525b10176184804d028e176c0d48197059605140a08099006200e4163802100ba1a3424e805f03325b8432b935909920a5202fc6a3066e1a341078ec1028a050404c8039028e05d402f4061992a295c0ee8ccc80bf006413d96e12d3e556404b927880bb4d6c96f40539e4a022c07c81be809b01340cb85e1016e27ac0a68bf7213e0f4a026c4d3032e04e435289bb00420cdc26880b713d6090c5fb93d107260b444b84031a7720b2a017c38f235d00b6017802d044d0086268804d006200846e684d300ba00a433c849d00a6017c133806102921a3c3468eaf02f610fcada406180a6008401484d31b9a00c4026826700c21a3c346817b099a18b2030c04d0cf20174010805f032e45f4118822280bf014c01880211b9a134c02e80290cf2127402f81490d1e1a34133817b0c6a18b421b95b280bf014c026802100ba19e40cb849d096e53bc5fb81af0446099cb22865f075d014e02680310042373402e80290cf2127401a92b904020524a2b9644809b00c40108dcd09a601740148679093a013495c8149000e22c425b404d8cf207b401a826b1d1a009c08e403580a63a5a018c021045a0954018867900ba057c1b787590b1100c601881970bc2017483b8bcf091a189c8da403180421274a478029009a00c401a805f1d2e097401080291e3e013202fc25f1151013624e805f009a1a2c325867901aa449c74b858b06ae0d6c2ad405f8c9619e424e84b7009a0354b1e905d1d2d0136345864b0cf25784293941117dd008626885e1093a008425b81970052285c0cb804d26e210fc02f89cb0d31017e2698158809b01340148acd05b60f72026c021093a1f4c6e684d30052065c02f40218bc201340108029032e015c14d404d9b9a01740148679093a013495c809b00c20814210406180c219e402e836f009a4ae404d81971b9a134c014849d0d321a9405a820b27060b0a05ac3f50aa9026e026805d0cf20ebc25a80072c8a1d1a026c061032e021c25a8029069212e47478e9b1d120134034809b006e0e7414d93771db23a2c98981190dee1aac0fa81f71d224d3c749409b8d16026c97d9373030d026e33c8bee80c30184265809b0169017e02f817a816b02dc0cb82cb26fa05dc0dd409b828a057c6e6805d005219e424e868b1b3a22f4279883528ae4b841058acc80c300a47b38b4902be034202fc5db0612021c4e7405d80c2017c190831f0632194c01485e12c560174a238039029654ac865842b2b25025e37c8c911da601ea030c061063e0c8404d80971d8d026e18f8061063200a40cb84d1096a0a142f094212ade217c8da824b0919018618f802900b9017e014831f00be01760cb849d0bc202d43e9805d0535017e327819725b2065c030805f10bd01863498029032e07b4ab781af03e205dc069820280bf53bc0f74029800e0184329831f064200a402f85d5015e172c04d80390e8e0f0cb2240af813a130a02fc0290baa1a2402f805d00ae1344228845308520c1a014c49d0fa6018418f8321032e175401482c906b1021e9b882e9011500a60308653000e021cb6a8028810f018418f8321010e00e2030c20909a613440f58689257215442a28553000e17540cb849d096e04e403080af031e3bf4254803910ba43ba0c7c49d096e065c05b959713d60d649e88177031e113a104c4d303d6175433c8197093a0b24104823d095204e40578efd13d605dc40840af815e1a92104c1eb093a1f4a0f5c6892572001c10484b50aa2154c2ea8197044e017402b8acd0b8607aa113c03929de052a104c141096a134c081915282b30c24352411d823a0562101cf65058d07fe06993c483fb0554004417d800e30e2080cc67020205f404541f98b2216541e341f38d2a1a5c34892df03d9079e18b80ec83cb001c00b41d9893e10b480a41d58b3a1be20e7c6a30bb6514a0e4d3ad01d9071e8bd8e4c83830e2409c406794d606840e08a6109ae00240e38a630b32299c003803d28ea291c0338a650622134c52d80ed0a7a3f5c52e85d727525294b0c881d0a1a522420c85010906281a0e3c1c129ae29820e0c1a10382299c2cf84d700110706003803d0342134c52d81c9001216540e08a6328ea19bc52380ed0cda071c2808a07148e0c44532853b14d6550427e8705041e085c52e8493143e1a2c7c941c989ae06820e3c50d14d5) (q (ReplayFast.packedGroup 6 0xfe5168007007a0c4c31b82f9159634ec1078f2f0c8500c60148a2d000e00f450c8237100a00c456780f1283e2afca6b86f8806328640148007007a0c4c018864310a100c6003803d143208dc402884b0bae586455b811d294a4ea437d93ef140242d401c8a9d026605d42548a5680530a0c00381bd0079003e1ea85dd0ad6439475a8be1046a00fc15740038006009c014800f0fd2000c99c88ec8053003c3f492cd0005003e007875d0122024c00383811145003e3ae8733008a023c04983251f1200a443e8f69001e15140188f5880530c943ae804500de083c0148f2f001d00a63ae8f89000600a41e485a111ed00a60018073008a1d747c4802911fa1e8c048809502062404275892080df1d747c48003269a18cc01388c6808b0064001403190fa1ccc04780931ec5003e7dd88b88007000c022800f008a1404001804500621d743b493311011011649980ed000607944338f9b106d00c6001809101260e0442b400f8a02216a001c003123a000c4a48007117e003c44b809101263e240578ed30eba04cc107876916fd003e0018949012202540478093000e22fc48e8f891da61d8410782170e6e1f344ea8edf13f23cbc7bc906f13e1000e037800f0062024404a808f012600441c78045000621f48ba9245211206b483e891705f2497c16d83b6800700c40078045071e00440488095011e024c001889b11da3c9c8ba90890ec206b439b87cd1dbe27f435192510fc2276476789f4800700c40078045071e00440488095011e024c1c087610ec645d492290890e6e20140d481a521b246fc001933325521a7c04684ed0cb2198c76f90a3121a02fc47240038122024c1c08763100a141400188dd09fa1bec46b82c511a5000e048809307021d7c3a9818d0cce0c5405d80030a5e10e2022c09111e2253c49988cb1e4e1d8c40284fd26661bec4988505058a24aa007c091001e1414022806f016a23c44658f271e9a4cca05ac00700de011400785050122024c05a88a301a2227a05ac031001e1414022806f011a0e3c28980b501da231c13f81dd103502d6048808f012656b476986630cce41241078217121a1104a2188de811b024404980e110f901be0188091000e0234037887d10ee02d4500408d8062220447888a50122024c0578ed3042e04cc10787d1126d01be018806f28ea0232037c031018a1da4a3a806f29d6245a062c091011e024c399875d1dbe0e04a3a8916808b00c40078513138e253c44d8921008a0244047809307021d8439b8edf28ea27f2022c9211136253c76c8091011e024c1c788ed1e4e41243b084410e6e3b7c4fe86a3036603e48a0400f801e024c02280c506ea48fa062c093071e491a05ac88d11020774406400f80620244049800f111a220443e83810eba1da4998880c801f02d400780ed0a1a134c47e400f801e243402280310122023c04983810ec21cdc3e680c5011a44fc4d98ecf055654444d540c5808a003c48680b50122024c1c0875d0ed21d843e680c5018d01be048809307021d743b48399072e077403740c78a120254049852f073224c44a1842f1e8224f2062c095012644fc06285b50b6614dc2f1917e818b24f49988842816b024404989c7129e24841c0875d0ed252ba007c4d3008a003c018808f012602d406280c7131603ec80784bd2d1240da07dc94f0126069407d87590a5e469a07dc093234203e60ee884e818f0244049850d0cc6402c47e40c582ee052205ac045001e03140478093201e15fc8338ed520e101160078031011e3b2c79480451e7602d407c84f1214619bc48680c5211a41ac2bf9086818b06b40d481a5087e06e205ac031001e02d430585c31e76011476587f526fa434c32b867102b102d62dd8031001e3b2c0d68699008a3ca4342868113362254486406f901a208417c8846801f00c40378045006201bc00782970532037c01b8138801f01bc0188091011e024c2dd85c3001e41448c4815f08764614a3483b922d618744fe8119122e26c4ad686651305003e03780311e52024404780b5001e0b6c085830d017e243421d90410aea414a007c5a90876003c06380c50122023c8209053208a0f842ba8480816b01bc2e185bb0062024404780b5209e461c0af946901f60ee430d916882bf00c404686a302bd02d603785c30b7600c40bd80b5011a057e2a1815e816b02d431580fa82f71a8c04680b501f727f408c850d1362260a05ac53101f602d44a785090fea24c207dc89b0fea142444440b5811e024c05a408d8122023c049817a80df02440498eeb22c2023421d915f01f601ba0bdc93301da22344dc83811dba3b7a037c06f217a00c4296815f8122023c049893301da22344d583810ec21cdc76f8f691372209c00f406f812602448b1815f138e26cc2f3915913721a8c037415f8122024c775843b0a5a457a07dc09101261a148ab408d8122024c8b08eeb006211cc0af86a30876457c046969b22b102362f18eeb011a024404981770a6244f407d88cf22b1057e2f18eeb1db200c4048809302be16e40d9913d02ee14c421d915e82ef024404780931266271c076888d20160e043318761121a1cdc05f8edf1371057e2f18eeb1db20244049843b22be05242989025227905260488095012603b44d9838123d216ca09cd43f127100c604a8031011e02dc04990751e76) (ReplayFast.packedGroup 6 0x77413f850d034a005208acc9d0012077408a8c9d200a01342e48014822b04541e38b8105f2001c09d8bfb071634ec6394115822a001c5fd4115822a2e0403f806f017e328c007812b042e57446394115993a01fc001850115e213f41c4939d193502360ee827e80df007c6e18ca11bba069400a800917a6341200fc06f003e001c618834900fe51d40d6406f803e01fc6538d5d1b9634340048ddb0b99007e00f81a100fe001c5fd947502ca045200fc01f0342001c604401f8342007c001807f035e003c1e385e9283e01bc3fe8805000e1d743b78b77011a0e64117945b03260e2456d41af862a068400f866300fe04ac0fc81a5002a001c5bb800907da05542f183512b4644ea0d2c4d300fd068600f807f034a06840d7800f025600242e685390622198c5cb90b702aa1d4436291d3269a1d744aa88050a3618cc91582fb093244ec10982d70bde108a0d7c1a503420f1ca0f87ff0ea601fc2698015172e00220d0c01f172606947df81a100fe0fb40048ceb0bc6223cab941a580fe06941e38807003e06941e381af00fe198ca3a83ed001232142f1957522763e6c0e687fd15e20e241bb41af902a01fa0d6c1f902d50686114811583f204aa00fc1a1022a0f1c00f81a58b2205aa0d0c007022a0f1c2f486632aee30520b2cbe116bd045600f807f000e51d45fd8115062631ca08ac07f28ea001c14e800f02560e2c5fd83270e864b4426980150df6327200fc01f022a04ac00383490cc601fc60a946b06221d0c968874f09a60054ac683531aa215d47a9401f822a04ac003829d0b220f1c004816526da55cc3fe81dd269a51ac00f4165800e01fc08a812b0b220f1c35186630006178c2ba862d05e20e5c3b4876b269a1d4ca35964f18110456331807f001e0f1c2f4957700fe003c1e381150d8a2014a0f411580fe023400485cd062247ea046c0071829000e2f0808d0256000c0038c1518122ddc6188165078e0be41cb87690ba61f2408a408d8d2e01fc34794dd078e17440018693000e30546048b770b060a0417c92bd26ce2fea001c08d0bc2000c5de8d5d034a329c0b294d1078d059634b868f20fa01fa001c693000606840b28c848343000c2ec83c70ba6355c2f3853b0bc22e84188866728d61d243a187cd25a21aec2d7951d0926138c20c850509e6353a001c68f00fe1a5c001907d078d000e2f081a1110a174c5dc853b0bce06945c0831100050696349816483431a4c10b82f912d634ec6398165a6ce01fa0adc37500c5000ea9387db02b61ff4402821904264d343b787170005056ea9395a32bad02362ee812a80ff0234095807f00e6009c03f408d809e01fe03f8d0b1bd20c4c0d08b3702b6356c1e381bd1776059431b83971a7637843b3820f042e174c968812b283e02320d0cd0b1ab63e6c0144163809a00520adc15b2c4636f20adc07f02b62eec0b1812b042e342cae8959b1d0e0c6c6f04163ac1e3e2a0adc007185e342c0ad801502c60e2438d8d5a82b7056c010897082b7056c6ad8d0b07be00540038163037a30ba0ccc371047104fe09f8b23057e593a0cbc501002d0236a2186f8801f003c35185d709a6063ca9a95f9107d01b610e8eee80b7403489a816d2399003e2eb800f00b6099c43d4005811a001202dc6a300b61a1a007c06d013a175c3518635086e175ca5280071b9a5864416800f096d01b62eb86a30ae20f54b2185630c5a3734036833905c5063e06c8528830f072400b406dadaa01b20bec17d1c0627340be8e03045e05ea0bec17d030e009c37c418782fa51d426b8e0f0b3e00520beccaf1aca001c61c817b1a2a06f45a092b1152d03ee9b6933308d20c443b7874d0d8a0e5c1cc8633261e03cc0e280fa82f705f40bd8e031786085c6b281871c1e0be469d8d14830f38440bd8e03030e001c61c8bc3042e51d465781971c1a14ec6b2946b269a1da43a192d12a8219041cc852f031d065e3518d650b9e1c74708418782f6065c701417b83322a5c5e1817b000e30e46b294751bf2061c6574199809e1be20cbc3610df1063e4be8e1126660e649b68469072e03cc0e282d30235061e1888187064e0ca4a35820f02661f44701418783ba1b020bdce0f1bf2135c00a85010b3e2d045f08e0282ef2c8c319415f802e395c5ed8159854e03b201ac64f006a3be20a4c5dd2c15000e00181ca827b000c8fe41398006525a08dc0032a9d0466001811a8223000c9c641038006548207dc003280903e600192f481e3000c37540ef80061b9a070c0032791034600186ae818f000c76b40c580421362061c3d51eda2f8409e40bba4b21a4ca2140b5974a54cc5e540af8bb203ba032c0af1c82019426b8dbe815f01946df8361003638ba032c0af1c82001c625877900ca083c48980271985019603285a11c5d019614580651eb102be6bc84d31bea2ab405a8e3f28ea330c0578e26816b134c05a9367134a1a3409385f30b3238da05ace271af22ab46fa8cc3015f376c69240a1898e54ba04ac2a1054a4782049c3b10b1d024600181c30222400486386f727763c2c38880a105e60782047c63f122102362bc928880df199c81e4029805229f2022c1db0aed00fe38d80668063574403340298052030c555402995a60684003803d005228b4018803f159e01143218e872b3657440ba827b12762b2a022c84b0251))) (q (ReplayFast.packedGroup 6 0xf2018c031001201fc0438007001e310a043c007006200246218c4700fe17cc622803f82c2053a018c007001200c45fe807f28ea02ac6234031806201fc0048007022a311a01ac065001230cc3e2818a806301fc0048007020e134c0328009000e00f43e2808c801300fc01a8087006200240ee806500fe0c44333895b2cee08ec26981351bd900fe01a808729ae00fa01ac0310012077401a807f042e0574b1080b501ba045465f40dd8aae0c94095807f01634d9c1ba84d70d1a086c07e4087806a00c4043800903ba085cb1080b102ba348405ac07f28ea31da058c0870157045403f4087806200240ee8035053a019403f808706220e64b3b876709a64b440bd941f01f1021e055807f027632f426b814e801300240558cb900ca00d4004807f1c3a003c71182f9290225ac3908e20801300d410b80091c4625ac17c8cb91a7603d2004c0350062019410b832500fe04ac0c680ed030e0c4c3a192d10e9e1ae4a3a8009197100fe0558cba806b02d4095804d025602d41c494ef007e01fc06e8087016200c401a81dd2c42343a0b0c4d700fd0376018803503ba019406e820f02ba1724654415d8622577206ec12b006a02d41c48031016232a4366813301b902c601a803103ba17240324035816a00c40958deb006a32e418891fb0ea21d4c9a6876b1d7d00d601f812b016a0e24a77807f006a021e10783750712135c093868f1d2e02c4043403580fe19cc09580b5071253bc01f84d706ea00d409340dd816e053440840b580ca2f2c05a80670b922efa033c4d300fd00fe01885570156019403f80dd170a2f2c188967709a62efa018c065007e2894033815d042e00c20aec067007e289403f80ab1546293400795791551019e5538aa100ce36ec5514067807e289403f821700ce0c4c69d95dd05f214bc554954102c100fe0958389007d053e2cc8002815702ac03f93670d1a2654093807e81572f84095407f80ca01fc055812b003205744dd8e1d025601fc055814f003226ec0ae8d71292a32ea0aec3610155053e01380aa81bb08a4095407f81560064055802700fe03747158073015501fe05580dd004e16746b88cbb0cc201fc5e694eb1d921daa03fc0ab004e03742ce8cbb000e310c0328311053a01fc68e40dd815603740a78d7481bb02ac06e815d004e32fa0aec0ab029f168c494800281bb0194055800701ba311c0cf875f0ffe4db42f190bd04f64abc69040dd815619840958229000e165c06e818316f23114a7593b3154a1da42f1820f03110376055812b0452001c17c8b79033e1ffc30d936c8013199c99980091e4e1a7406e83508157268409580ab1c7a053c0948e2c829f348c6bb812b02ba2f440de814e82bb38940a78d231aee0c4c10b95dd03ba00a2055c0ab1c5a0f5409580ab1c5a268419c80ab21ca38b2055cd23015603262cf8002815703243ae934d01562f440038c4906263f6c095862904f60df2055c0c9269a001c624831301560c9a064c59f000e000c62480c917a202ac6918d7705f234ea064c007189204ac1c480b70bc20324163862905e2083c6bb8d3b1a45032600a87fd0c2e268409580c902ba36e2064c0650c2e032414681630bc64db4660867704aa03320b1c06503a237cc37d8e24829f001c624413b9976003c65f412badb204ac280806502762cec2e481dd141904ee09585010276134c5a7413b82562454032412b800e005c0768d6f168e3e6c55041158b3e135c00140f99bda003c6f840f1800e0d24078814f163e30742d28a7481e303c41a4814f1c8a2d9a078c0f101f20e5a078c115003216a4966901d268e3bb43f3861b05a6071423480f30e9e03c42fc40f98ed61fac96640f18eca1ebc07880f900d60d3208ac349029e166c00185971dda23ec1d940b98e864d34968876921f61a72041cd3b0c3643c203fc5970cb616a403f8d8701061f3c0e982fa810754245d487510bc6020a03fc59700fe1f3ca848ba90ea6186c9a5407f85f64af43b1861b100a39b2037c0f3038a031a00fc5990b461be200ec579017100562c881d4801319943ef4003834a00540958003000e305461881950011000e00f80031aaa007434580031e190076001801d00de01fc4938126803b04540374003803e04ec682813b000601fc037867306ea045401a88f9024d000e037800300fe083ca218375003904ee037834900fe04ec107837502d6155c0b1801da6ce09543468a3f003a049a0b1c13b00de0d240b582170256007c5db8501037a2cca09dd3ad269a1da409d812b803e370c0018163253204aa0b1c96300de01fc2ab8151a6ce1a3409341158be601fa037c06f1aa22c5c08a8be1025504560378007182a32146a88d5d19d63bdc8568743001251ac85c8163174101be00381151862329c6e5806f0c664d343b4813ba6620022037c1151b9630c42808b3900de04ac27f81bd1a1901bea6b806e822b045409d8151165e001c00b92b10011054603f84d3022a04ec0038017062205940c6895f00de000c00a8157269a054431994650255055e3a887690ffa4c3c8fd8157072e4ccc9b682d901e6146409e4151822a04ec003801702ca07349a6875d28d62ecc1c4815101d9059609d811500de01fc1cc87690ed64d343a98007002e0c44aeb930f0476059409a812a82cb51ac5d9804d03fa005209dc1150012) (q (ReplayFast.packedGroup 6 0xe640e690b310e204cc80a88351de210fc02240579c92363462e81751a6e28040ee8abe808b34dc0ba81bf1b1a0e1c1c48c5d17c6011473782f9009f2e64b324045837e0e241c395ff1ce62f8c62e8d8d1a6e05d474396650ec61d744028769072e0bc414f82a5008a0fc437c913b0bc62c1a022cb0702621d6483840419a6e4d3418b813302ea00ee0ec81b68067001c62e402d8f1e09cc2578366804f00cc6b4802d1ac6009c0038c1700760024676868b1ada51d464386a31ac214048568b190e8637bca358ba2807713f46b04033805a358c00280c8805b35845f09124804f35ac011c005004e013a00dc003000b135c00240198cda263a00ad46f1959001600a801b0009005600c8be1000b02a400284d1002a002401184fd01da33346ff87571cbd008e03980670fce1e7427e8df7198a3b847254019a97600561e4901509a200547a584e8802b1a2c00a80b7011a58ca00ac48f0032005200ed12b238205b47fe4015891e0f2480a81470046068c0208175003a02a400a94d90ada04cc00284d102ce0fdc19b80b5071e00bc02f926f222e41fc91d855d0ab2018407581c324e2039c26f8085103e0392011c4d109d100761e4901509a2043497084e8802b0f2480a84d1000e00542478005021a0ae400c83370861005602084e880274e041824005804e001c26880130792021cb15801d015a135c00a844b079a0ef46a480230df2105c29287f3000a1944a7c8224800b00b425b81410136093491485c1041a09ac002402d8c8e20b41268033245209ac2e0820c8047002426b80070d12152c33b838504aa266c01181e8802b004c00a854b28f50056245800700260f2405684d7125200540044023841e13f46ff80171b06397c0768e5b0cca020a00ec013000e0f2405680228027004c26b94bb0026135c08e81ed003a19dc26883c9202a127c016803b024213a201dc007279a015c08682b90bca470a016d33f04b50076003801309a20f24043962b0d1607b426b811d093e40547a884270de608ac4f7802d2c8200ec0228059003a4cfcaf28391024a0b7c160405984aa41b430785e518a20b0413091ba803b593415c85e5239e00748ce4045800e1a2c115804100ae20d47d29009267e527a01dc3c92c82001c26880872c561a2c115849f202a122c086830900ae18bc7d2900913ae0292016c007002613441e484d7023a4054016810d299e0104a9a8834805b135c00380448047135ca5d401389a20f24009810d004640540d484e88047135c1e484d1010e58ac009848b280e032c00387230a4a1fcc20b802d00be48fc94083a70aba47bc1348023293100b63f98009083209b475694192ac61be427e8e572912397a009c4d700520f24043962b000e13441fb86a500261a2c80a849f072a58cc099814100b20f0401c80b51d3a00ec285401389ae1a9401483c9010e58ac26880090a4a1fcc05580b3005a12dc00984930c8e1934328824d036603740c882b881bb161c2f290eb23aa13f40b48dff0d36397a016c4d70d4a134429287f3010e002405580dd01660f24b158141036a00e434c82e700663a8c3fd914504da00b43928f5c81bb021c26b95632ade0ae42f281b5046502ae26b8009010e0f243728451284e121c9a2956320860056a6080152289023608686a4808b527426b83c9202a04cc24f80710112135c022808d0ed20af4a54408d89ae4d341968e7921f9021e00384d70d2617742f085d30bb2021c0468133015600a42688729016a0fdc06e8b7d002e160c0238c230a7614040ee82bd15d21da43e495e3182221fc2d886f90bc619dc12a892f0b0d037601d8028808b085c75d94a88077127c09980dd062e4d343b4803b1d02395c5f895491b3500ee09983170e961b0c3a487cd0e6e0c4c26d804517ea396c6cf8281065607747b48463007605ca022c133062e1d0c9688349008a25345ed8ae317f1011629d83170e921cdc10b804481bb351c0768cfb173a0be410b8eb12a2502d662e8be31cde39246c682f903ba452c69b40ab89ae021c2ee94c1010e174c26b8009000e17842ec914509fa2f6c00b821702be0be46c1408d8ba6001c2f084d7010e17741e490152982002427e8e5717b6005c27280ec810f174c00c405181b60bfa016c2b900a2036c00382652ac600b442f87592d8501de27e805c80cb4dc489381050291013e027807300ee32343308d7b0cfe1f9c032831d191901fea47836680ef001c03b807f18be198400c85a900ce244c3bf87e90fce1fc4024875d0e9e1dbc09f8d3880ff01dc00380870622019c776877f22ba1f9c3f8816925a21d3c03f4087802e17fc7764077800e01dc66c8b891802235463d4077800e01dc0788af91802336463d8435267101de02680670fce4b4403b8cd9195a1bec66240778006166c003801900ee019c35f87e70fe2303496880fa80ef000c2d18d39073601dc738407f8efe244c02483110cc25a043b78eed203a4d1c8e380fb072e4c3c23482d3038a15f411f80f301c204647824067a6722192032c4fd001100c63398686801301940338031001232245388d5f000e3064188803100123224b3b8d6e807f29e400140359e6a018a018c00900fe0dd4339933b1aea00c401f8d728063002403f80310be635c2018c07f0aae001c058812a8013001c00480170012019c0188bfd006a) (ReplayFast.packedGroup 6 0x40407d8fae806f03ec08080a28023447c0b491b680070f5404b804500060dcc0584003812e01141eb80c3000619bc20880250022037c06a846f26ba45fc32587d9125e111424481f113c227ac18680368023025c02283d70186000c3378411004a0044325854b0a9e1f6449783e9088a032c959849113d2034c4f58293006f134c0b383e9021e0e347e2807f00ce04ac01b812117562e345cd8bc71bb62f62090c0c90c361ad48e14037945603245134011812e01141eb80c3000619bc20880250b0a162c01b80cb0021019e1bd80f500cd00e67fe80f5254500461e180110cae00e409695a109ae03a422281b6806f00dc102941b06063a52061c003012e19bc01283be808b001404b863b03da01140908134808b025c26980450822010421b8143018603d48e484e72285030e7cb84e71f610116061804482873ed407a91cc808b061421b8044826b2d4c06483c4808b57e4022412b84a241e48d5883b2191048604b8003004a032e22194c721ed004621b8010812f0484038800507ae10dc1e183d5012e000c248810513d2008c09580c909fa19d424e8025012a0024065824f040209ca065c0390076032a090c09700e2001424883d7086e0f54011812b00062e4427e95350089025e236846b00e20f54011840f095e04ac27e804480e3007c001807104a6009487b4071804a23d400186ef0b12178c23786050c4a188477f8def012e008c019853b076a00b4b36865922221eec96887c70b621a7409040038006001409a40038286122c001402b8a1a062a001c1430d46134c007802b08ee0ed400384110292055c0018a95158200f453a8aaf0622143436e9541276a08ec9d340038006317c00b8c370df603140aa8c070ffd000e33583110006009c6fb8e0b03ba0c2a001c0c50006363c7258ddb1a71000e0aa83112cf235ec4d392b12bae01c46038755269a1dac3c2805d073205bc001415782fa399c7218c592cf22aea0a4c06102fa0d245c381491b2e2b1c72981519bb635020a4c1491afa005c55892b102aa2d549de8def09f505262868149051e14d489987b0829314346f786fb0ffa200c9a687b50a6a1bd4188967728d628a20a1c02b02860f540029395086e12bc26995f90292011424a851509fa55ac55a414982fa0184703402b828605240a883d519aa006c0154151804a134c00384d726ce0dd434683d500c50526a3a802b02a2134c0078149191a3364656819514a105260a4802a82a3003c662814989160182015c1430292331c66d8cdf0d46134c0be850d08ee294c64790990f621ee4968876f1ea6544c221802a8293050c012841109ae51d47278ac31b2603a40ee8e8d07aa049a0a1c143004a135c0a780c907aa05446684143800a053c06483d509a62aec733800718b205f418896771c8504ee528806114a502e605c9324826b0f54098c14700c2008a094c0590089000e2068002822b0fe4001410187fe000a07fc401000503f6203800280f301e400140fb8816000a07ac403000503c6202800281d70fec00140e78812000a072c47b000503161f180028187136c77e400989f20022056c42b00110256345800880fb003c03e4089801e030a043c005020101ce250836880e31da40ab839880cf021c0339073053e41ea033c0950545007e002800300e2019c04494d7003d019e038811507aa03fc019849f2022019c4f68efb0b5a051a038c1350046001c09d807300e2085c098811d2c4101ce0568073000a0312056c067022a04c408e90b480e701cc05640cb8a0203f2039c50100e502ae0ef8002815358f425b401b8b2a006a043d1e120c60a848f340838cda050a033c0ab0a02021a01dc181001100ce0198067071203d400385830e3602a2019c03b01f60014001803301e2167c5f080228077032c07a803301e20be401480070b061f0c054403380ce00cc00484fd01cd00ce065849f01ca04a401180f501060014a0480030152001c2c182170c7a4eb4743875f0ed61d0c0ba803b215a13e40a0859501d610ac01c81470a9e0cf2011c023006500a60118028823b008c08e40898046022203dc02300f5051e01186f8827f008cabd413b8046527209ac0231fa101c601180708263008ca54412b80461e7a092c0232b89048601195c2822b008ca5d411380462302086c02313f5041e0118cfa81fb008c5b840fb80462dba07cc023182103d60118d9a81e3008c74040eb8046338a073c0231cad039601189f281c3008c5fa40dd80462f6a068c0231759032e0118bf0816b008c44c40b38046396a056c023199902ae0118e5e8153008c6a240a580462e7204dc0231a8d02360118c70810f008c5ba408580462df2041c0231d0501ce0118afe80cf008c7f140618b2a000a02fc4f50011016624f8008807759941cc8175039a00ea02bd015001101162798008808320d400440339b1a530469b804116ca00cc7cd8abe8083001c62e8d8d1a6e06f45f18d8d000e317418980411cd60e9caf782070eba04cc3b48399039a015c01d40418082129400380571edd01067398e091a6e19946c6800718ba0c4c022869f0ffa20143ae876f06fe0e640e68040808b001c62e83130cca063426d89d10a0a146c022934d0eba0ca4193837d06fe044c02481f702ea05fc27a84f70e16124c06887dd0a7e10bc73540458a0a36340038c5d0ed2)))) (q (q (ReplayFast.packedGroup 6 0x10e00280430122022c02a806119b1022e002809f0026022c021409f800a010c061809f00c2382a048c00500860184560408b829e4e5202ac0c502aa446a021c0050086004c56340438086004c66f8055003e05f202ac1510019010e0218053803e009a021ca7f192e004c0aa8d97000a031488d4013800a004a01dc3112a824ed41ec86dc8027024402a86950086014c05b803b0116501c12384b5002605341e9408b812201540218053016e036c34a868d03fe03a405c89eb251a11bc06684b10645014e04880550d2a1a4c06d8007011607fc07480450076128c11c82790ff6014c212408b8122015434a868d0d26036ca5c80f70116032418683e705ba162207bc09100aa1a4ca5c869501b6034c9ab84b500a603dc064c09100aa1a4c003827704f2093c0cc404582160c32021c04301b603e4007854901fa03245a9804481ff29bcb4140fd8a920f14022d1b3008a03ee07591b081f303940f683c5020246ca05cc0db0122015434991b501d227ac49780b8808700140068007002e03e407d80fd0192010c6bd40fd800a03f207dc00501f203ec07ec0c9198903ee00280f901f6032455740fb800a003407c8007002e007c07d86e301fa055406f912081fb03246fb40fb8cce0c44099801f00ae03ec0aa8169004e0574107895b0476279207dd11b0006040400740f9803e036c6658ab51bfa05541c7911681cf0034071c1c70bd240aa040c0811c9d038693d83351fd502060408ac281bf141c28a800c80770244a8d4031806200ea05fc0bf007502ee05d803a81bb073c01d40db825e00ea03ec07d007503468c0803a8197496401d40c3a67600ea05cd17f007502d65e4803a81670fb401d40b18a5600ea056c4d50075029e341803a814319cc01d409f8ce200ea048c66f0075020e351803a80ab1a1c01d40478d0a00ea021c667017100b670585091bed004601d837507d62104050400f8076135c041801f005a011c943801f01064354007802300224dc402a83351e4a277c84180e32a6a46dc92d804303364a4c020846500fe5a240628091223d011e01d80830cde04bc023868707aa4a1c01193711e4a090c09a91b6805b015c008c00f00e200b2007c00f1fde001403b400f8076135c38f800f00224354041c4b5008f49fc0759286801f00ec269803b2d12003c38f91b71e6e135c060937102ce049c0db94750be60f140a7828e801f007c06d4009801a077427e80590012140480885dd07aa029c5f089cd26c2048c08f81ed160219144bf80aa801b00ec6c2809f0d46003c72580611ca602fc9b380071cb2333c00b8ab90a760c4400f8e0102aa1c045ae80ed001a020c5ee8495008d027e0038e5d013e0324725409f813e005c72e89c907aa0ce4056822917ba3ad42b38e59041e0562056cd8513920be428f8bdc813f2d746c281ed0076065c00f9683015a320c09b85011c02394c72e89c901621d2c9a686c30ed205cc0b882bd013e05545ee8ccf03f6056a058c13700b902b6b418197003e02b406285011c0102b6056814f15a102b601d91b3029e386472e8375131a339a052c3750075026ea3a803a812f198c332817c81271a3c74b8f3726e2104408282ea811b007cb3f8be481134bb401f408580463fac03bc02300ed020673e8d93032a05f203fcab1158e14340be407180e2569455c40718a2a01c203dc17d198e143466f407781f64a1a039c0eb01ce3faa038c5091525016e07680171f362cf2027c0c50a2a016a004c0990011013600f8088808f02546f7403b800a007c26c40338cca1a7c2828515008100be5c1804f0a0a14540ba8040805b1b8c949402989fa015a012c17901fe4a248b784e72509008e07a81011fdd008608a80fd1fd5007e269801f004201340f6811d066e00ba010c4d3004a001409886750046007c24e8337071e3ccc03f91eb0aba49bc04b8021020249c2010c01f09a60cdc010402597c2026a010c38f24e9007e26980250042051400f4021804a00841ed9446804b0084a1080250282007a012c021000e2f840a54021800e134c011802d0266007c0a0814500e200cc0108005005219e424e802500e6085ca31923d0c7a1d2c073875f0d8605ccb0d80ed03ba041a012c023006614ec01280170076051c27e8095008d01ce06e80d10b4e0292038c021098200944b24047828a04cc4978255115e011c03987cb015a4c7403b4047828a24bc45780730102024a01dc033010a03e4092808d00f60b82016c4d3003e02cc2698047093a12dc1da84d1004200b4011801701da085c058402d89a6011c01180b3093a12dc1da84d1005219e401094092ade00ecacb821710be18f427e876b012a195c29b855f0f821d349d681072a260bc403881311afe0954029802c807719e4089885f09fa025409887f9007612a2058c3131e4202c409840b389a60084042809b014a037405a849d00521344a04956f10be13f404a80d103ba28040ba84a91f2a04c204dc4d3003d011e023802309a20322023c49d021a02cc02384a909a2007c27e940906b2025474e8130808f02cc27e8175004203840868023093a001c023813f0c7a007c3af803b281255bc04d8965070600ca058c5bf0065002604e80088143028402f40a38146433c86880f502023ddc86a81050669028e07590d0811f023c8e9406780ce472c07a8fb280cf) (q (ReplayFast.packedGroup 6 0x54d4acc8505064a0e3c00c8665005e1a7c3fe8805269a1dbc11b818700ba0e64024813301e6401c25b91d3000a210419a8a4f006e44a200cc00500190056005801f15360054511896b29a255e41078a951e5e2a6200ac01f152613f428080952c66282a005c01f010602fc00580050bb602cc06e83090bc60054188936d0fb62ea4008820f04762a4c199827309fa1fec02b4015861202cc00f8cab0a021334579400b809a007c0058a4b195600540ee962118e9002e05f8019009a007c00d8a951bee00440ee93312ae64ccc3b4800b1a25006e00f801b0ffa00449a6946b1445006e333869d0bc6162401d911c8033013400f8cb11c0a2a646fd92b103ba00445a1815d2c5a085c04a80b51789002e28286670eba5994957817509c216ac02f8493226100260028021000217a4004800b00c23352005c001004217a400485ef1b763382004c04d004200042f7800900c2334a004c0210015000600f8001000e00f400285e90ada178c00c8c3d02aa031404785150012011c1aa40198002001c2f785830692002e2f180830b9e18b401d93d50439000600d8575009e00ac2f180010bd2362c2f78d8914ea020c2e7862d007600fc01a800b0bea17dc2b9856f23b6085410880510162014c188866300321d4429092290fba01e428d849709320442028ca75062202b46bd9677004d013e01585e90bde01346cc85e3217a09ec02787430d724abc67c404f8e4218ca015c5ef0bd215b4027804d00a218cc02a820f1e5e2b2401580e280a30c443a1931d0e9e01449874055809a18cc1078f2f003e384a028c6630bee17d4000806b0afa08fc02895d70ed61ffc1cc839726660bdc0e283110a5e015499287430d7612ec26e811a80ab05a40ce813c80a30c443a886c50ea64d343ee88050ed618cc992811726660e641cb8215038a0bdc08181110f5a125c24d852f0a39013e00083110bde17a42f18051261e1d4c027876b1a6a34cc1cb808306c9014611d8349071e0872027c7510ea64d343ae876b02ed00062f785e90bc600040278d8b01662e9a027c04d1b3242545d5400b9282013449a4001862217a42fb8663009e01a4000800b017a5a049de8753043e1dac38c88c9072d013e2f483110bea17dc331804f0aea4c3a027c6c50ea620143b5869f073201bc1cb401186221ff43ff8805269a1d4c3b78329138a575a004c0110011011e1bc8008808b09940044043814e002201fc26d001100ee1308008806b099c0044031808e0022016c02d01e203ac950402da536040494b4025820203d480b4023802e3a1c0764021814a0022009c24105a62ea2007c539001e084c10c80f30026085c1888667004201acb408ba90ea217a43ee82fd0e7e14bc26e8502804303cc00781c50622031c077941f0e2614bc3fe87ff03c64d343a98e5480270714188866708d2143c9b687fd0ffe4d343ee8753264a575c0b481190e2222ea007c5390622199caa093330dba474c382827f0426085c10c87fd0482070c079934d264a1c9c08c873d08350026009800904aa003c1549383002602847db400f800a002400f8013000e0304011947d00c5002600f80050026026c0108023001e00242ab8013000e00ec031803f0132027406080248047004c3468030804300242ab8013000e11dc0498021088646d40314021802611dc04980090aae001c2a080628013008c0268009005a001401080e5001e03a40ff861307aa0144afc86b3006a2f84b4185e9051d00d68d991b9097a43e2010c005005a0024011804d008600d46d08e7d03ba03141ea91b3004207b4b678e62806b00140048023009a00d40628080806b0024016850d000a008c0268034808700140168009004601345618ad1018a143401ac3d525121b8ca9a80572c7a0222016c02300860014011804d0572039c94580f5020203ac7f9800f08224a0a004c023009a05f40048dfd000a053a004c027005a2a7c0098349000a0022016c17d004e013404b8005005a077401a80431c2617bcaba404380fa004a01ac0e50bd2003c07481ff0c2646ea016c00502fa01340a78a9a804700140118a95107a2b04557850d0026001c01d81528047008c0098007005a382c4ed80c5006900b60118013000e00ec01f804300c63ce406f802c8087033c06b80d9018225ec95d81f1009d00fe0098007012a010404c80628077004c00386e3031e0254031402382fa390c6c38e67032a2aea009c01f02ce004a010c03f01d202aa009c00500260084065869325310086009803b045e013402a8045004207fc02140218046003c010807701c1011602a8013007608bc02680d306da0114042405580760194009403b802602ec02a8073294a15ac41c803b13c901ce2ee801280ab224c0094043808a0db201dc25901a60cd2009c00700aa00f400f804300262a545288a75155e143401d4013800e015401e8005003e010c009813b00c229dc03f803a80ab001402a888b00e6021c25a8c67007d021e007800510163c94078926e80e7222c003800501d2176404180c305ce191c0f981b1010e202a02ac00500aa022c3fd841100e603ec002805501161fec0398411012203ac88c409180aa022c3fd800502d2028a039d11b00e646ca045c005001e0244078808a81230014080408ba23649ec8d984b500e705a48684055800a3ea425a807310c1) (ReplayFast.packedGroup 4 0x563a004c01f2bf2001e00f80070dc654d402c8009066a02a2004c001071e019c299800a800f0e3c00384af0059001e003804300020e3c018800d007e01142c4802d008a030419a80d301aa02bc066400780020e3c00384b700120036033800b0a620094951400ba54203d47fd4009803e010c000838f006200fc19a804501a6035422680cd00da00249568101254500260be850d00fe01ec6a08ddb1b2d001e1c784b500590006006801f000e0024013804d0002380400580168003007c004817d000e009c0768cab1c02005c8238df72a96000403a913b2aea43c40098805046e003a006c01f0012009c7008cab2a96001c00b80311bfa003400a805b00221a744c085e31bf603440e08df729a22f02006cdfd1c0232ac013817d283e00445494009800a0024076838f003e001c00680170006006409980570dc6037c94e80eb25450066438831702ea1d0c96880328013006400f80070442002400b401983ca0064004d59901da0e3c002800d0cca006c01780090cca125406f8705255a1a7c08084bf0ffd00261788005001a0c94076804102ea008c50096650ebe1d8c3a988050d3a1a7c2f184690012071431781392c9e186c665401b991629cc85b91fb00822b543a840198a0a566400c8d851916474c0aa8a728033007c371805901da))) (q (ReplayFast.packedGroup 2 0x4a72003c0010006007ca118529039a009c65b8d19165a05d427e80408007001400080070006104435b80288007001c0018009000e0e3c055800d0072000400f8071001603fa006c01f000e02ac0048001071e07740eb8027001a002c0468507003900365818b2917a62bba005c031012a010409480570356) (q (ReplayFast.packedGroup 1 0x242868509008204a4084871f0095001e001800103da007ca118529071e00c400380090a0e025402081290346069c21e8056801300e49518f2501d6) (ReplayFast.packedGroup 0 0x21003e0e3c000800328462fdc2948005000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38949 : (runProg 6 (evenMask 217) (s38949,get4 s38949 0) p38949).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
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
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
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
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4001 := (m.poolC true [11, 35] [2] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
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
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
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
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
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
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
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
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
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
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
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
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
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
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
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
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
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
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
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
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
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
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h31 h46 h52 h64 h76 h79 h84 h93 h96 h99 h102 h106 h108 h112 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u110 := (R u46 Z2348 46)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have good : Claims4 f s38949 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3884,(R Z6856 u99 99),(R u1 Z3 1)⟩,⟨(R u65 Z847 65),(R Z4730 u127 127),(R Z7569 u31 31),(R u65 Z847 65)⟩,⟨Z1825,Z5321,Z1825,Z1825⟩,⟨Z2855,(R (R Z5801 u112 112) u127 127),Z2855,Z2855⟩⟩,⟨⟨(R Z165 u20 20),(R Z4203 u96 96),(R Z6995 u28 28),(R Z165 u20 20)⟩,⟨Z1032,(R Z4841 u76 76),(R Z7745 u28 28),Z1032⟩,⟨(R Z2054 u38 38),(R Z5429 u93 93),(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u108 Z3103 108),Z5869,(R u108 Z3103 108),(R u108 Z3103 108)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4391 u93 93),Z7204,(R u71 Z365 71)⟩,⟨(R u84 Z1209 84),(R Z4965 u127 127),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u62 (R u46 Z2364 46) 62),(R (R Z5525 u93 93) u112 112),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3433,Z6408,Z3433,Z3433⟩⟩,⟨⟨Z632,Z4603,(R Z7378 u99 99),Z632⟩,⟨(R (R (R Z1471 u30 30) u31 31) u61 61),Z5210,(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R (R Z1471 u30 30) u31 31) u61 61)⟩,⟨Z2652,(R (R Z5635 u96 96) u112 112),Z2652,Z2652⟩,⟨Z3649,Z6748,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R Z3999 u76 76) u96 96),Z6888,(R u65 Z22 65)⟩,⟨(R Z890 u20 20),(R Z4772 u76 76),(R Z7604 u31 31),(R Z890 u20 20)⟩,⟨(R Z1895 u38 38),(R Z5348 u96 96),(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨Z2912,(R Z5819 u112 112),Z2912,Z2912⟩⟩,⟨⟨Z268,Z4256,Z7047,Z268⟩,⟨Z1079,(R (R Z4876 u76 76) u112 112),(R (R Z7777 u31 31) u99 99),Z1079⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5449,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R (R (R Z3235 u31 31) u61 61) u64 64),Z6012,(R (R (R Z3235 u31 31) u61 61) u64 64),(R (R (R Z3235 u31 31) u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4419 u93 93) u127 127),(R Z7254 u28 28),(R u65 Z418 65)⟩,⟨(R u121 Z1277 121),(R Z4986 u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2438,(R Z5563 u93 93),Z2438,Z2438⟩,⟨Z3503,Z6492,Z3503,Z3503⟩⟩,⟨⟨(R u46 Z670 46),Z4644,(R Z7425 u31 31),(R u46 Z670 46)⟩,⟨(R u1 Z1666 1),(R Z5235 u96 96),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u52 Z2680 52),(R (R Z5651 u96 96) u127 127),(R u52 Z2680 52),(R u52 Z2680 52)⟩,⟨Z3722,(R Z6772 u99 99),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4034 u76 76),Z6919,(R u1 Z39 1)⟩,⟨Z935,(R Z4796 u76 76),(R Z7651 u28 28),Z935⟩,⟨(R u102 Z1960 102),(R Z5390 u112 112),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z5837 u127 127),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z305 7),Z4308,(R Z7097 u28 28),(R u7 Z305 7)⟩,⟨Z1123,(R (R Z4893 u76 76) u127 127),(R Z7831 u99 99),Z1123⟩,⟨(R Z2212 u44 44),Z5486,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3333,(R Z6136 u31 31),Z3333,Z3333⟩⟩,⟨⟨(R u106 Z473 106),(R Z4457 u96 96),(R Z7298 u31 31),(R u106 Z473 106)⟩,⟨(R Z1337 u122 122),Z5024,(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R u57 Z2525 57),(R (R Z5580 u93 93) u127 127),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3551,(R Z6580 u31 31),Z3551,Z3551⟩⟩,⟨⟨(R u7 Z707 7),(R Z4667 u112 112),(R Z7458 u31 31),(R u7 Z707 7)⟩,⟨Z1741,(R Z5278 u112 112),Z1741,Z1741⟩,⟨Z2761,(R Z5687 u112 112),Z2761,Z2761⟩,⟨Z3783,Z6806,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4076,(R Z6950 u31 31),(R u65 Z71 65)⟩,⟨(R u84 Z1001 84),(R (R Z4820 u76 76) u93 93),(R Z7702 u31 31),(R u84 Z1001 84)⟩,⟨(R u7 Z1992 7),Z5409,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3022 57),Z5853,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z4352,(R Z7153 u99 99),(R (R u71 Z333 71) u79 79)⟩,⟨(R u71 Z1165 71),(R Z4945 u112 112),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u46 Z2299 46),Z5503,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3382,(R Z6268 u99 99),Z3382,Z3382⟩⟩,⟨⟨(R (R Z540 u76 76) u79 79),(R Z4486 u112 112),Z7340,(R (R Z540 u76 76) u79 79)⟩,⟨Z1385,Z5043,Z1385,Z1385⟩,⟨Z2596,(R (R Z5618 u96 96) u112 112),Z2596,Z2596⟩,⟨Z3594,Z6714,Z3594,Z3594⟩⟩,⟨⟨Z779,Z4699,(R Z7505 u99 99),Z779⟩,⟨Z1771,Z5300,Z1771,Z1771⟩,⟨(R u126 (R u102 Z2818 102) 126),Z5703,(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩,⟨Z3840,Z6831,Z3840,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z3975 u76 76),(R Z6863 u99 99),(R u1 Z7 1)⟩,⟨(R u65 Z854 65),(R Z4739 u76 76),(R Z7578 u28 28),(R u65 Z854 65)⟩,⟨(R u52 Z1834 52),(R Z5328 u93 93),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨Z2864,Z5805,Z2864,Z2864⟩⟩,⟨⟨(R u84 Z186 84),Z4223,(R Z7003 u31 31),(R u84 Z186 84)⟩,⟨Z1046,(R Z4845 u76 76),(R (R Z7751 u28 28) u99 99),Z1046⟩,⟨(R u102 Z2059 102),(R Z5435 u96 96),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z5964,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4396 u93 93) u112 112),(R Z7220 u99 99),(R u71 Z369 71)⟩,⟨(R u84 Z1221 84),(R Z4971 u93 93),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2404,(R Z5529 u93 93),Z2404,Z2404⟩,⟨Z3443,Z6428,Z3443,Z3443⟩⟩,⟨⟨(R Z650 u93 93),(R Z4618 u127 127),Z7396,(R Z650 u93 93)⟩,⟨(R u126 Z1546 126),Z5216,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2662 u99 99) u116 116),(R Z5639 u96 96),(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩,⟨Z3663,(R Z6754 u28 28),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4003 u76 76),(R Z6892 u31 31),(R u65 Z26 65)⟩,⟨Z897,(R Z4779 u76 76),(R Z7615 u99 99),Z897⟩,⟨(R u102 Z1900 102),Z5357,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2924,Z5824,Z2924,Z2924⟩⟩,⟨⟨(R Z272 u38 38),Z4266,(R Z7058 u28 28),(R Z272 u38 38)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z4880 u76 76),(R Z7784 u31 31),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u121 Z2125 121),Z5473,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3318,Z6040,Z3318,Z3318⟩⟩,⟨⟨(R u65 Z427 65),(R Z4434 u96 96),(R Z7260 u31 31),(R u65 Z427 65)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z4990 u96 96) u127 127),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R (R (R Z2452 u79 79) u112 112) u127 127),(R (R Z5567 u93 93) u112 112),(R (R (R Z2452 u79 79) u112 112) u127 127),(R (R (R Z2452 u79 79) u112 112) u127 127)⟩,⟨Z3519,(R Z6508 u99 99),Z3519,Z3519⟩⟩,⟨⟨Z683,(R Z4650 u112 112),(R Z7434 u28 28),Z683⟩,⟨(R u65 Z1692 65),(R Z5243 u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2719,Z5674,Z2719,Z2719⟩,⟨Z3752,(R Z6783 u28 28),Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4042 u76 76),(R Z6923 u31 31),(R u1 Z43 1)⟩,⟨(R Z942 u20 20),(R Z4801 u76 76),(R Z7659 u31 31),(R Z942 u20 20)⟩,⟨(R u102 Z1969 102),Z5395,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u121 Z2957 121),(R Z5841 u112 112),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4316 u93 93),(R Z7119 u31 31),(R u7 Z315 7)⟩,⟨Z1127,(R Z4898 u76 76),Z1127,Z1127⟩,⟨(R u108 Z2221 108),(R Z5490 u112 112),(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨Z3351,Z6188,Z3351,Z3351⟩⟩,⟨⟨(R u106 Z486 106),(R Z4463 u96 96),(R Z7311 u31 31),(R u106 Z486 106)⟩,⟨Z1341,Z5030,Z1341,Z1341⟩,⟨(R u121 Z2542 121),(R (R Z5585 u93 93) u127 127),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3568,Z6612,Z3568,Z3568⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4672 u112 112) u127 127),(R Z7468 u99 99),(R u7 Z720 7)⟩,⟨(R u106 (R u102 Z1749 102) 106),Z5283,(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,⟨Z2769,(R Z5691 u112 112),Z2769,Z2769⟩,⟨Z3803,(R Z6811 u99 99),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4096 u112 112),(R Z6961 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1008 84),(R (R Z4824 u76 76) u93 93),Z7722,(R u84 Z1008 84)⟩,⟨(R u7 Z1997 7),Z5413,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3032 57),Z5857,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z337 7),Z4364,Z7162,(R u7 Z337 7)⟩,⟨(R u71 Z1172 71),Z4950,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2313,(R Z5508 u127 127),Z2313,Z2313⟩,⟨Z3388,Z6304,Z3388,Z3388⟩⟩,⟨⟨Z547,Z4494,Z7348,Z547⟩,⟨Z1390,Z5048,Z1390,Z1390⟩,⟨(R Z2611 u122 122),(R Z5622 u96 96),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3615,(R Z6721 u28 28),Z3615,Z3615⟩⟩,⟨⟨(R (R (R Z805 u76 76) u79 79) u96 96),Z4704,Z7516,(R (R (R Z805 u76 76) u79 79) u96 96)⟩,⟨Z1779,Z5304,Z1779,Z1779⟩,⟨Z2830,(R Z5707 u127 127),Z2830,Z2830⟩,⟨Z3859,(R Z6840 u28 28),Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z3986 u76 76),Z6869,(R u1 Z14 1)⟩,⟨Z869,(R Z4745 u76 76),(R (R Z7590 u28 28) u99 99),Z869⟩,⟨Z1857,(R Z5338 u93 93),Z1857,Z1857⟩,⟨(R Z2875 u127 127),(R Z5810 u127 127),(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4236,Z7010,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1062,(R Z4868 u76 76),(R Z7758 u28 28),Z1062⟩,⟨(R Z2081 u112 112),(R Z5439 u96 96),(R Z2081 u112 112),(R Z2081 u112 112)⟩,⟨(R u126 Z3199 126),Z5980,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4405 u93 93),Z7232,(R u1 Z389 1)⟩,⟨(R u57 Z1239 57),(R Z4976 u93 93),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2411,(R (R Z5552 u93 93) u112 112),Z2411,Z2411⟩,⟨Z3471,Z6452,Z3471,Z3471⟩⟩,⟨⟨Z654,Z4625,Z7412,Z654⟩,⟨(R (R (R (R Z1603 u79 79) u93 93) u96 96) u127 127),(R Z5221 u127 127),(R (R (R (R Z1603 u79 79) u93 93) u96 96) u127 127),(R (R (R (R Z1603 u79 79) u93 93) u96 96) u127 127)⟩,⟨(R u52 Z2667 52),(R Z5643 u96 96),(R u52 Z2667 52),(R u52 Z2667 52)⟩,⟨Z3689,Z6758,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4018 u76 76),Z6896,(R u65 Z30 65)⟩,⟨(R u84 Z904 84),(R (R Z4785 u76 76) u93 93),Z7631,(R u84 Z904 84)⟩,⟨Z1909,(R Z5362 u127 127),Z1909,Z1909⟩,⟨Z2928,Z5828,Z2928,Z2928⟩⟩,⟨⟨Z290,Z4284,Z7069,Z290⟩,⟨Z1104,(R (R Z4884 u76 76) u112 112),(R Z7797 u99 99),Z1104⟩,⟨(R u108 (R u106 Z2166 106) 108),Z5477,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨Z3322,Z6060,Z3322,Z3322⟩⟩,⟨⟨Z436,(R Z4439 u96 96),(R Z7272 u99 99),Z436⟩,⟨Z1317,Z4996,Z1317,Z1317⟩,⟨Z2463,(R Z5572 u93 93),Z2463,Z2463⟩,⟨Z3527,Z6532,Z3527,Z3527⟩⟩,⟨⟨Z690,(R Z4655 u112 112),(R Z7445 u28 28),Z690⟩,⟨(R u65 Z1704 65),Z5249,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2741 u54 54) u61 61),Z5678,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3758,Z6787,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4048 u76 76) u127 127),Z6929,(R u65 Z63 65)⟩,⟨(R u84 Z948 84),(R Z4807 u76 76),Z7673,(R u84 Z948 84)⟩,⟨(R (R u102 Z1975 102) u110 110),(R Z5399 u112 112),(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R u121 Z2961 121),(R Z5845 u112 112),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z319 71),Z4334,(R (R Z7130 u28 28) u99 99),(R u71 Z319 71)⟩,⟨(R u7 Z1135 7),(R (R Z4902 u76 76) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u108 (R u106 Z2270 106) 108),Z5494,(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,⟨Z3357,Z6216,Z3357,Z3357⟩⟩,⟨⟨Z499,(R (R Z4468 u96 96) u127 127),(R Z7323 u31 31),Z499⟩,⟨(R (R Z1364 u28 28) u31 31),(R Z5035 u127 127),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R u121 Z2550 121),(R (R Z5591 u96 96) u112 112),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3574,(R Z6644 u99 99),Z3574,Z3574⟩⟩,⟨⟨Z764,Z4685,Z7474,Z764⟩,⟨(R u106 Z1753 106),Z5290,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u126 Z2803 126),Z5695,(R u126 Z2803 126),(R u126 Z2803 126)⟩,⟨Z3821,Z6818,Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4112,(R Z6973 u31 31),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R u84 Z1018 84) u116 116),(R (R Z4830 u76 76) u96 96),(R (R (R Z7734 u28 28) u31 31) u99 99),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u71 Z2018 71),(R Z5417 u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z3047 121),(R Z5861 u127 127),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4371 u93 93) u96 96),Z7182,(R u7 Z341 7)⟩,⟨Z1182,Z4954,Z1182,Z1182⟩,⟨Z2339,(R (R (R Z5514 u93 93) u96 96) u112 112),Z2339,Z2339⟩,⟨Z3415,Z6348,Z3415,Z3415⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z4510 u127 127),(R Z7356 u28 28),(R (R Z569 u28 28) u44 44)⟩,⟨(R u84 Z1422 84),Z5054,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u52 Z2616 52),(R Z5626 u96 96),(R u52 Z2616 52),(R u52 Z2616 52)⟩,⟨Z3620,Z6731,Z3620,Z3620⟩⟩,⟨⟨(R (R (R (R Z809 u76 76) u79 79) u96 96) u112 112),Z4715,(R (R Z7532 u31 31) u99 99),(R (R (R (R Z809 u76 76) u79 79) u96 96) u112 112)⟩,⟨Z1789,Z5308,Z1789,Z1789⟩,⟨Z2839,Z5793,Z2839,Z2839⟩,⟨Z3864,(R Z6845 u28 28),Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z3994 u76 76) u93 93),Z6884,(R u1 Z18 1)⟩,⟨Z884,(R Z4749 u76 76),(R Z7596 u28 28),Z884⟩,⟨Z1871,(R Z5344 u96 96),Z1871,Z1871⟩,⟨(R u52 Z2884 52),(R Z5815 u127 127),(R u52 Z2884 52),(R u52 Z2884 52)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4248,Z7037,(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1074 u93 93),(R Z4872 u76 76),(R Z7770 u31 31),(R Z1074 u93 93)⟩,⟨(R u57 Z2099 57),Z5445,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u126 (R (R Z3210 u110 110) u122 122) 126),(R Z5996 u31 31),(R u126 (R (R Z3210 u110 110) u122 122) 126),(R u126 (R (R Z3210 u110 110) u122 122) 126)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4412 u93 93),(R Z7249 u28 28),(R u1 Z398 1)⟩,⟨(R u121 Z1265 121),(R Z4982 u96 96),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2418,(R (R Z5558 u93 93) u127 127),Z2418,Z2418⟩,⟨Z3491,(R Z6468 u99 99),Z3491,Z3491⟩⟩,⟨⟨(R u46 Z661 46),Z4632,Z7417,(R u46 Z661 46)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R Z5231 u93 93),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64)⟩,⟨(R u52 Z2672 52),(R Z5647 u96 96),(R u52 Z2672 52),(R u52 Z2672 52)⟩,⟨Z3694,Z6766,Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4024 u76 76) u112 112),Z6906,(R u65 Z34 65)⟩,⟨Z915,(R (R Z4792 u76 76) u112 112),Z7642,Z915⟩,⟨(R u102 Z1953 102),Z5385,(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R u57 Z2941 57),Z5832,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z294,Z4291,(R Z7075 u99 99),Z294⟩,⟨Z1110,(R (R (R Z4888 u76 76) u112 112) u127 127),Z7803,Z1110⟩,⟨Z2189,(R Z5481 u112 112),Z2189,Z2189⟩,⟨Z3326,Z6092,Z3326,Z3326⟩⟩,⟨⟨Z461,(R Z4450 u96 96),Z7278,Z461⟩,⟨Z1326,(R Z5001 u127 127),Z1326,Z1326⟩,⟨(R u57 Z2509 57),(R (R Z5576 u93 93) u127 127),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3545,(R Z6560 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R Z701 u110 110),(R Z4663 u112 112),(R Z7450 u28 28),(R Z701 u110 110)⟩,⟨(R Z1735 u38 38),Z5254,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2748,Z5682,Z2748,Z2748⟩,⟨Z3764,Z6795,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4070 u96 96),(R Z6936 u28 28),(R u65 Z67 65)⟩,⟨Z969,(R (R Z4814 u76 76) u93 93),(R Z7691 u28 28),Z969⟩,⟨(R u7 Z1984 7),Z5403,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3018,(R (R Z5849 u112 112) u127 127),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z326 71),Z4340,(R Z7139 u31 31),(R u71 Z326 71)⟩,⟨(R u7 Z1148 7),Z4935,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R u108 (R Z2293 u76 76) 108) u112 112),(R Z5498 u127 127),(R (R u108 (R Z2293 u76 76) 108) u112 112),(R (R u108 (R Z2293 u76 76) 108) u112 112)⟩,⟨Z3375,Z6244,Z3375,Z3375⟩⟩,⟨⟨Z514,Z4480,(R Z7334 u31 31),Z514⟩,⟨Z1373,(R Z5039 u112 112),Z1373,Z1373⟩,⟨(R u52 Z2563 52),(R Z5595 u96 96),(R u52 Z2563 52),(R u52 Z2563 52)⟩,⟨Z3579,Z6672,Z3579,Z3579⟩⟩,⟨⟨Z774,(R Z4691 u127 127),(R Z7492 u31 31),Z774⟩,⟨(R u102 Z1757 102),(R Z5295 u112 112),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u126 (R u102 Z2812 102) 126),Z5699,(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩,⟨Z3830,Z6823,Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z159,Z4195,(R Z6983 u31 31),Z159⟩,⟨(R (R u84 Z1022 84) u116 116),(R (R Z4834 u76 76) u96 96),(R (R Z7740 u28 28) u31 31),(R (R u84 Z1022 84) u116 116)⟩,⟨Z2036,(R (R Z5424 u93 93) u112 112),Z2036,Z2036⟩,⟨(R u121 Z3060 121),(R Z5865 u127 127),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4376 u93 93),(R Z7192 u28 28),(R u71 Z361 71)⟩,⟨Z1197,Z4960,Z1197,Z1197⟩,⟨(R Z2346 u110 110),(R (R Z5518 u93 93) u96 96),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3425,(R Z6364 u28 28),Z3425,Z3425⟩⟩,⟨⟨Z609,(R Z4595 u112 112),(R Z7369 u31 31),Z609⟩,⟨(R (R Z1443 u76 76) u96 96),Z5200,(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,⟨(R u52 Z2623 52),(R (R Z5631 u96 96) u127 127),(R u52 Z2623 52),(R u52 Z2623 52)⟩,⟨Z3642,(R Z6741 u99 99),Z3642,Z3642⟩⟩,⟨⟨(R u1 Z823 1),Z4723,(R Z7546 u99 99),(R u1 Z823 1)⟩,⟨Z1819,(R Z5312 u127 127),Z1819,Z1819⟩,⟨Z2848,(R Z5797 u112 112),Z2848,Z2848⟩,⟨Z3880,(R Z6850 u31 31),Z3880,Z3880⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3885,Z6858,(R u1 Z4 1)⟩,⟨(R u65 Z849 65),(R Z4732 u127 127),(R Z7571 u99 99),(R u65 Z849 65)⟩,⟨(R u52 Z1828 52),Z5322,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨Z2857,Z5802,Z2857,Z2857⟩⟩,⟨⟨(R Z166 u20 20),(R Z4204 u96 96),(R Z6996 u28 28),(R Z166 u20 20)⟩,⟨Z1038,(R (R Z4842 u76 76) u112 112),(R Z7747 u28 28),Z1038⟩,⟨Z2055,(R (R Z5430 u93 93) u127 127),Z2055,Z2055⟩,⟨(R u108 Z3107 108),(R Z5871 u127 127),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4392 u93 93),Z7209,(R u71 Z366 71)⟩,⟨Z1212,(R (R Z4966 u93 93) u96 96),Z1212,Z1212⟩,⟨(R u46 (R (R Z2370 u38 38) u42 42) 46),(R Z5526 u93 93),(R u46 (R (R Z2370 u38 38) u42 42) 46),(R u46 (R (R Z2370 u38 38) u42 42) 46)⟩,⟨Z3434,(R Z6412 u28 28),Z3434,Z3434⟩⟩,⟨⟨(R (R Z646 u79 79) u93 93),Z4611,Z7383,(R (R Z646 u79 79) u93 93)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5213,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2657,(R (R Z5636 u96 96) u112 112),Z2657,Z2657⟩,⟨Z3651,Z6749,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z4000 u76 76) u96 96),Z6889,(R u65 Z23 65)⟩,⟨(R u84 Z891 84),(R Z4775 u76 76),(R Z7605 u99 99),(R u84 Z891 84)⟩,⟨Z1897,(R Z5350 u96 96),Z1897,Z1897⟩,⟨Z2913,(R Z5820 u112 112),Z2913,Z2913⟩⟩,⟨⟨(R Z269 u38 38),(R Z4259 u93 93),Z7050,(R Z269 u38 38)⟩,⟨Z1082,(R Z4877 u76 76),(R (R Z7779 u31 31) u99 99),Z1082⟩,⟨(R u121 (R u106 Z2119 106) 121),Z5450,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u126 Z3301 126),Z6020,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4420 u93 93) u127 127),(R Z7256 u28 28),(R u65 Z421 65)⟩,⟨(R Z1282 u93 93),(R Z4987 u96 96),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R (R Z2449 u79 79) u112 112),(R Z5564 u93 93),(R (R Z2449 u79 79) u112 112),(R (R Z2449 u79 79) u112 112)⟩,⟨Z3505,(R Z6496 u28 28),Z3505,Z3505⟩⟩,⟨⟨Z679,(R Z4646 u127 127),(R Z7427 u99 99),Z679⟩,⟨(R u1 Z1672 1),(R Z5238 u96 96),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u52 Z2683 52),(R (R Z5652 u96 96) u127 127),(R u52 Z2683 52),(R u52 Z2683 52)⟩,⟨Z3735,Z6773,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4035 u76 76),Z6920,(R u1 Z40 1)⟩,⟨(R Z938 u20 20),(R Z4797 u76 76),(R (R Z7653 u31 31) u99 99),(R Z938 u20 20)⟩,⟨(R u102 Z1962 102),Z5391,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u121 Z2954 121),(R Z5838 u112 112),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4311 u127 127),Z7101,(R u7 Z306 7)⟩,⟨Z1124,(R Z4895 u76 76),Z1124,Z1124⟩,⟨(R Z2213 u44 44),(R Z5487 u127 127),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3337,Z6152,Z3337,Z3337⟩⟩,⟨⟨(R u106 Z476 106),(R Z4459 u96 96),(R Z7300 u99 99),(R u106 Z476 106)⟩,⟨(R Z1338 u122 122),Z5025,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u121 Z2535 121),(R Z5581 u93 93),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3563,(R Z6584 u31 31),Z3563,Z3563⟩⟩,⟨⟨(R u7 Z710 7),(R Z4668 u112 112),(R Z7460 u31 31),(R u7 Z710 7)⟩,⟨(R u106 (R u102 Z1743 102) 106),Z5280,(R u106 (R u102 Z1743 102) 106),(R u106 (R u102 Z1743 102) 106)⟩,⟨Z2764,(R Z5688 u112 112),Z2764,Z2764⟩,⟨Z3799,(R Z6808 u28 28),Z3799,Z3799⟩⟩⟩,⟨⟨⟨Z87,Z4086,(R Z6952 u99 99),Z87⟩,⟨(R u84 Z1002 84),(R (R Z4821 u76 76) u93 93),Z7706,(R u84 Z1002 84)⟩,⟨(R u7 Z1993 7),Z5410,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3029 57),Z5854,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z334,Z4356,(R Z7155 u99 99),Z334⟩,⟨(R u71 Z1167 71),Z4946,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u46 Z2300 46),Z5504,(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨Z3384,Z6272,Z3384,Z3384⟩⟩,⟨⟨(R (R Z541 u76 76) u79 79),(R Z4488 u112 112),Z7342,(R (R Z541 u76 76) u79 79)⟩,⟨Z1386,Z5044,Z1386,Z1386⟩,⟨(R (R Z2607 u116 116) u122 122),(R Z5619 u96 96),(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,⟨Z3596,Z6717,Z3596,Z3596⟩⟩,⟨⟨Z780,Z4700,Z7506,Z780⟩,⟨Z1773,Z5301,Z1773,Z1773⟩,⟨Z2825,(R Z5704 u127 127),Z2825,Z2825⟩,⟨Z3841,(R Z6832 u99 99),Z3841,Z3841⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z3976 u76 76),(R Z6864 u99 99),(R u1 Z10 1)⟩,⟨(R u65 Z856 65),(R Z4742 u76 76),Z7582,(R u65 Z856 65)⟩,⟨(R u52 Z1837 52),(R (R Z5333 u93 93) u112 112),(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R Z2872 u127 127),(R Z5806 u127 127),(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R Z189 u76 76),Z4224,(R Z7006 u31 31),(R Z189 u76 76)⟩,⟨Z1049,(R Z4846 u76 76),(R (R Z7753 u28 28) u99 99),Z1049⟩,⟨(R u102 Z2068 102),(R (R Z5436 u96 96) u112 112),(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z5968,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4399 u93 93),Z7221,(R u71 Z370 71)⟩,⟨(R u84 Z1227 84),(R (R Z4972 u93 93) u112 112),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2406,(R Z5530 u93 93),Z2406,Z2406⟩,⟨Z3445,Z6432,Z3445,Z3445⟩⟩,⟨⟨(R (R Z651 u79 79) u93 93),(R Z4619 u127 127),(R Z7401 u28 28),(R (R Z651 u79 79) u93 93)⟩,⟨(R (R Z1547 u93 93) u96 96),Z5218,(R (R Z1547 u93 93) u96 96),(R (R Z1547 u93 93) u96 96)⟩,⟨(R (R Z2663 u99 99) u116 116),(R Z5640 u96 96),(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩,⟨Z3665,(R Z6755 u31 31),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4004 u76 76),Z6893,(R u65 Z27 65)⟩,⟨(R u84 Z901 84),(R Z4781 u76 76),Z7618,(R u84 Z901 84)⟩,⟨(R u102 Z1902 102),Z5358,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R Z2925 u116 116),Z5825,(R Z2925 u116 116),(R Z2925 u116 116)⟩⟩,⟨⟨Z287,Z4278,(R Z7059 u31 31),Z287⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z4881 u76 76),(R Z7786 u31 31),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u121 Z2126 121),(R Z5474 u112 112),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3319,Z6044,Z3319,Z3319⟩⟩,⟨⟨(R u65 Z428 65),(R Z4435 u96 96),(R Z7262 u31 31),(R u65 Z428 65)⟩,⟨(R (R Z1312 u28 28) u58 58),Z4993,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R (R Z2453 u79 79) u127 127),(R (R Z5569 u93 93) u112 112),(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,⟨Z3521,Z6512,Z3521,Z3521⟩⟩,⟨⟨Z684,(R Z4651 u112 112),(R Z7435 u31 31),Z684⟩,⟨(R u65 Z1694 65),(R Z5244 u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2732,Z5675,Z2732,Z2732⟩,⟨Z3753,(R Z6784 u31 31),Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4044 u76 76),(R Z6925 u99 99),(R u1 Z44 1)⟩,⟨Z943,(R Z4804 u76 76),Z7661,Z943⟩,⟨(R (R u102 Z1971 102) u110 110),(R Z5396 u127 127),(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨(R u121 Z2958 121),(R (R Z5842 u112 112) u127 127),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4319 u96 96),Z7122,(R u7 Z316 7)⟩,⟨Z1128,(R Z4899 u76 76),Z1128,Z1128⟩,⟨(R u108 Z2222 108),(R Z5491 u112 112),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3352,Z6192,Z3352,Z3352⟩⟩,⟨⟨(R Z487 u76 76),(R Z4464 u96 96),(R Z7313 u99 99),(R Z487 u76 76)⟩,⟨Z1355,Z5031,Z1355,Z1355⟩,⟨(R u121 Z2544 121),(R (R Z5586 u93 93) u127 127),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3569,Z6620,Z3569,Z3569⟩⟩,⟨⟨(R u7 Z723 7),Z4674,(R Z7469 u99 99),(R u7 Z723 7)⟩,⟨(R u102 Z1750 102),(R Z5285 u112 112),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2770,(R (R Z5692 u112 112) u127 127),Z2770,Z2770⟩,⟨Z3805,Z6812,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4100,(R Z6962 u31 31),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1010 84),(R (R (R Z4825 u76 76) u93 93) u127 127),Z7724,(R u84 Z1010 84)⟩,⟨(R u71 Z2007 71),(R Z5414 u127 127),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3033 57),Z5858,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4366 u127 127),Z7171,(R u7 Z338 7)⟩,⟨(R u71 Z1174 71),(R Z4951 u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2321 u61 61),(R (R Z5509 u93 93) u96 96),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3390,Z6308,Z3390,Z3390⟩⟩,⟨⟨Z548,Z4502,Z7350,Z548⟩,⟨Z1391,Z5049,Z1391,Z1391⟩,⟨(R (R Z2612 u116 116) u122 122),(R Z5623 u96 96),(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,⟨Z3616,(R Z6722 u31 31),Z3616,Z3616⟩⟩,⟨⟨(R (R (R Z806 u76 76) u79 79) u112 112),(R Z4707 u127 127),(R (R Z7522 u28 28) u31 31),(R (R (R Z806 u76 76) u79 79) u112 112)⟩,⟨Z1782,Z5305,Z1782,Z1782⟩,⟨Z2831,(R Z5789 u112 112),Z2831,Z2831⟩,⟨Z3860,(R (R Z6841 u28 28) u99 99),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z3988 u76 76),Z6871,(R u1 Z15 1)⟩,⟨Z873,(R Z4746 u76 76),(R Z7591 u28 28),Z873⟩,⟨(R u108 Z1859 108),(R (R Z5339 u93 93) u127 127),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R Z2876 u127 127),Z5811,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4240,(R Z7016 u99 99),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1070 u93 93),(R (R Z4869 u76 76) u112 112),(R Z7760 u28 28),(R Z1070 u93 93)⟩,⟨Z2083,(R Z5440 u96 96),Z2083,Z2083⟩,⟨(R u126 Z3201 126),Z5984,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4407 u93 93),(R Z7239 u31 31),(R u1 Z392 1)⟩,⟨(R u57 Z1242 57),(R Z4977 u93 93),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2412,(R Z5553 u93 93),Z2412,Z2412⟩,⟨Z3472,(R Z6456 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R u46 Z656 46),Z4627,(R Z7413 u28 28),(R u46 Z656 46)⟩,⟨(R (R (R Z1604 u79 79) u96 96) u127 127),(R Z5223 u93 93),(R (R (R Z1604 u79 79) u96 96) u127 127),(R (R (R Z1604 u79 79) u96 96) u127 127)⟩,⟨(R u52 Z2668 52),(R Z5644 u96 96),(R u52 Z2668 52),(R u52 Z2668 52)⟩,⟨Z3690,Z6759,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4020 u76 76),Z6898,(R u65 Z31 65)⟩,⟨(R u84 Z905 84),(R (R Z4786 u76 76) u96 96),(R Z7634 u31 31),(R u84 Z905 84)⟩,⟨Z1914,Z5382,Z1914,Z1914⟩,⟨(R Z2929 u116 116),Z5829,(R Z2929 u116 116),(R Z2929 u116 116)⟩⟩,⟨⟨(R u102 Z291 102),(R Z4285 u112 112),Z7070,(R u102 Z291 102)⟩,⟨Z1105,(R (R Z4885 u76 76) u112 112),(R Z7798 u99 99),Z1105⟩,⟨(R u106 Z2171 106),Z5478,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3323,(R Z6068 u31 31),Z3323,Z3323⟩⟩,⟨⟨Z440,(R (R Z4443 u96 96) u112 112),(R Z7273 u99 99),Z440⟩,⟨Z1319,Z4997,Z1319,Z1319⟩,⟨(R u46 Z2469 46),(R Z5573 u93 93),(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3528,(R (R Z6536 u28 28) u31 31),Z3528,Z3528⟩⟩,⟨⟨Z692,(R Z4659 u112 112),(R (R Z7446 u28 28) u99 99),Z692⟩,⟨(R Z1706 u99 99),(R Z5251 u112 112),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z5679 u127 127),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3760,Z6788,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4062,Z6931,(R u65 Z64 65)⟩,⟨(R u84 Z950 84),(R Z4808 u76 76),Z7675,(R u84 Z950 84)⟩,⟨(R (R u102 Z1976 102) u110 110),(R Z5400 u112 112),(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,⟨(R u121 Z2962 121),(R (R Z5846 u112 112) u127 127),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z321 71),Z4335,(R Z7131 u28 28),(R u71 Z321 71)⟩,⟨(R u7 Z1139 7),(R (R Z4903 u76 76) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u108 (R u106 Z2271 106) 108),Z5495,(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨Z3359,Z6224,Z3359,Z3359⟩⟩,⟨⟨Z500,Z4477,(R Z7325 u99 99),Z500⟩,⟨(R Z1365 u28 28),(R Z5036 u112 112),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u121 Z2551 121),(R Z5592 u96 96),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3575,(R Z6652 u99 99),Z3575,Z3575⟩⟩,⟨⟨Z769,Z4686,Z7476,Z769⟩,⟨Z1754,(R Z5291 u127 127),Z1754,Z1754⟩,⟨(R u126 (R u102 Z2806 102) 126),Z5696,(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩,⟨Z3823,(R Z6819 u28 28),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4114,(R Z6975 u99 99),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R u84 Z1019 84) u116 116),(R (R (R Z4831 u76 76) u96 96) u112 112),(R (R Z7735 u28 28) u31 31),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u71 Z2019 71),(R Z5419 u93 93),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z3048 121),(R Z5862 u127 127),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4372 u93 93) u96 96),Z7188,(R u7 Z342 7)⟩,⟨Z1184,Z4957,Z1184,Z1184⟩,⟨(R Z2342 u110 110),(R (R Z5515 u93 93) u96 96),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3417,Z6352,Z3417,Z3417⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4590,(R (R Z7363 u31 31) u99 99),(R (R Z572 u28 28) u44 44)⟩,⟨Z1424,(R Z5055 u127 127),Z1424,Z1424⟩,⟨(R u52 Z2619 52),(R Z5627 u96 96),(R u52 Z2619 52),(R u52 Z2619 52)⟩,⟨Z3633,Z6732,Z3633,Z3633⟩⟩,⟨⟨Z811,Z4716,(R Z7533 u31 31),Z811⟩,⟨Z1790,(R Z5309 u127 127),Z1790,Z1790⟩,⟨Z2840,Z5794,Z2840,Z2840⟩,⟨Z3866,(R Z6847 u28 28),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z3995 u76 76) u93 93),Z6885,(R u65 Z19 65)⟩,⟨(R Z885 u20 20),(R (R Z4750 u76 76) u127 127),(R (R Z7598 u31 31) u99 99),(R Z885 u20 20)⟩,⟨Z1883,(R (R Z5345 u96 96) u112 112),Z1883,Z1883⟩,⟨(R u52 Z2885 52),(R Z5816 u127 127),(R u52 Z2885 52),(R u52 Z2885 52)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4251 u127 127),(R Z7043 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1075 u93 93),(R Z4873 u76 76),(R Z7771 u31 31),(R Z1075 u93 93)⟩,⟨(R u57 Z2100 57),Z5446,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6000,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4414 u93 93),(R (R Z7250 u28 28) u99 99),(R u1 Z402 1)⟩,⟨(R u121 Z1270 121),(R Z4983 u96 96),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2420,(R (R Z5559 u93 93) u112 112),Z2420,Z2420⟩,⟨Z3498,Z6472,Z3498,Z3498⟩⟩,⟨⟨Z663,Z4636,Z7418,Z663⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5232 u93 93),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u52 Z2674 52),(R Z5648 u96 96),(R u52 Z2674 52),(R u52 Z2674 52)⟩,⟨Z3696,Z6767,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4026 u76 76),(R Z6908 u31 31),(R u1 Z36 1)⟩,⟨Z917,(R Z4793 u76 76),(R (R Z7643 u28 28) u31 31),Z917⟩,⟨(R u102 Z1954 102),Z5386,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u57 Z2945 57),Z5833,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z302 7),Z4300,Z7076,(R u7 Z302 7)⟩,⟨Z1114,(R Z4889 u76 76),(R Z7818 u99 99),Z1114⟩,⟨Z2202,Z5482,Z2202,Z2202⟩,⟨Z3327,Z6100,Z3327,Z3327⟩⟩,⟨⟨(R Z462 u42 42),(R Z4452 u96 96),Z7280,(R Z462 u42 42)⟩,⟨Z1328,Z5021,Z1328,Z1328⟩,⟨(R u57 Z2512 57),(R Z5577 u93 93),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3546,(R Z6568 u28 28),Z3546,Z3546⟩⟩,⟨⟨(R Z702 u110 110),(R Z4664 u112 112),(R Z7452 u28 28),(R Z702 u110 110)⟩,⟨(R Z1736 u42 42),Z5256,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2755,Z5684,Z2755,Z2755⟩,⟨Z3775,(R Z6796 u28 28),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4071 u96 96),(R Z6937 u31 31),(R u65 Z68 65)⟩,⟨(R u84 Z997 84),(R (R Z4817 u76 76) u93 93),(R Z7692 u28 28),(R u84 Z997 84)⟩,⟨(R u7 Z1986 7),Z5405,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3019 57),(R Z5850 u112 112),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4341 u112 112),(R Z7145 u99 99),(R u71 Z328 71)⟩,⟨(R u71 Z1158 71),Z4940,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2295,Z5500,Z2295,Z2295⟩,⟨Z3376,Z6248,Z3376,Z3376⟩⟩,⟨⟨Z515,Z4482,(R Z7336 u99 99),Z515⟩,⟨Z1375,(R Z5040 u112 112),Z1375,Z1375⟩,⟨(R u52 Z2564 52),(R Z5596 u96 96),(R u52 Z2564 52),(R u52 Z2564 52)⟩,⟨Z3589,Z6680,Z3589,Z3589⟩⟩,⟨⟨Z775,(R Z4692 u127 127),(R Z7494 u99 99),Z775⟩,⟨(R u106 Z1758 106),(R Z5296 u112 112),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u126 Z2813 126),Z5700,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3833,Z6826,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4196,(R Z6985 u99 99),(R Z162 u20 20)⟩,⟨Z1023,(R (R Z4835 u76 76) u96 96),(R (R Z7741 u28 28) u99 99),Z1023⟩,⟨Z2047,(R Z5425 u93 93),Z2047,Z2047⟩,⟨(R Z3069 u127 127),Z5866,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4386 u93 93),(R Z7195 u99 99),(R u71 Z362 71)⟩,⟨(R Z1203 u20 20),Z4961,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2347,(R (R Z5519 u93 93) u96 96),Z2347,Z2347⟩,⟨Z3427,(R Z6368 u31 31),Z3427,Z3427⟩⟩,⟨⟨Z615,Z4600,(R Z7370 u99 99),Z615⟩,⟨Z1464,(R Z5201 u112 112),Z1464,Z1464⟩,⟨Z2625,(R (R Z5632 u96 96) u112 112),Z2625,Z2625⟩,⟨Z3644,Z6742,Z3644,Z3644⟩⟩,⟨⟨(R u65 Z840 65),Z4724,Z7552,(R u65 Z840 65)⟩,⟨(R u52 Z1821 52),Z5315,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨Z2849,(R Z5798 u112 112),Z2849,Z2849⟩,⟨Z3881,(R Z6851 u31 31),Z3881,Z3881⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3886,Z6860,(R u1 Z5 1)⟩,⟨(R u65 Z851 65),(R Z4735 u76 76),Z7572,(R u65 Z851 65)⟩,⟨(R u52 Z1830 52),Z5324,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨Z2858,Z5803,Z2858,Z2858⟩⟩,⟨⟨(R u84 Z179 84),Z4205,(R Z6998 u28 28),(R u84 Z179 84)⟩,⟨Z1041,(R Z4843 u76 76),(R (R Z7748 u28 28) u99 99),Z1041⟩,⟨(R Z2056 u38 38),(R Z5431 u96 96),(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨(R u108 Z3116 108),(R Z5872 u127 127),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4393 u93 93) u112 112),(R Z7217 u28 28),(R u71 Z367 71)⟩,⟨(R u84 Z1215 84),(R Z4967 u93 93),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2401,(R Z5527 u93 93),Z2401,Z2401⟩,⟨Z3437,(R Z6416 u31 31),Z3437,Z3437⟩⟩,⟨⟨(R Z647 u79 79),Z4614,Z7389,(R Z647 u79 79)⟩,⟨(R u126 Z1544 126),Z5214,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R (R Z2660 u99 99) u116 116),(R (R (R Z5637 u96 96) u112 112) u127 127),(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩,⟨Z3656,Z6751,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4001 u76 76),Z6890,(R u65 Z24 65)⟩,⟨(R u84 Z892 84),(R Z4776 u76 76),Z7606,(R u84 Z892 84)⟩,⟨(R u102 Z1898 102),Z5354,(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨Z2914,(R Z5821 u112 112),Z2914,Z2914⟩⟩,⟨⟨(R Z270 u38 38),(R Z4263 u96 96),Z7053,(R Z270 u38 38)⟩,⟨Z1088,(R Z4878 u76 76),(R (R Z7781 u31 31) u99 99),Z1088⟩,⟨(R u121 Z2121 121),Z5452,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R (R Z3315 u96 96) u112 112) u127 127),Z6028,(R (R (R Z3315 u96 96) u112 112) u127 127),(R (R (R Z3315 u96 96) u112 112) u127 127)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4422 u96 96),(R (R Z7258 u31 31) u99 99),(R u65 Z422 65)⟩,⟨Z1288,(R Z4988 u96 96),Z1288,Z1288⟩,⟨(R (R (R Z2450 u79 79) u112 112) u127 127),(R (R Z5565 u93 93) u127 127),(R (R (R Z2450 u79 79) u112 112) u127 127),(R (R (R Z2450 u79 79) u112 112) u127 127)⟩,⟨Z3506,(R Z6500 u31 31),Z3506,Z3506⟩⟩,⟨⟨Z680,(R Z4648 u127 127),Z7428,Z680⟩,⟨(R u1 Z1677 1),(R Z5239 u96 96),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u52 (R Z2689 u20 20) 52),Z5672,(R u52 (R Z2689 u20 20) 52),(R u52 (R Z2689 u20 20) 52)⟩,⟨Z3747,Z6776,Z3747,Z3747⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4038 u76 76),Z6921,(R u1 Z41 1)⟩,⟨(R Z940 u20 20),(R (R Z4798 u76 76) u127 127),(R Z7654 u31 31),(R Z940 u20 20)⟩,⟨(R u102 Z1963 102),Z5392,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u121 Z2955 121),(R Z5839 u112 112),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4312 u127 127),(R Z7109 u31 31),(R u7 Z309 7)⟩,⟨Z1125,(R Z4896 u76 76),Z1125,Z1125⟩,⟨(R u108 Z2216 108),(R Z5488 u112 112),(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨Z3339,Z6168,Z3339,Z3339⟩⟩,⟨⟨(R u106 Z484 106),(R Z4460 u96 96),Z7301,(R u106 Z484 106)⟩,⟨(R Z1339 u122 122),Z5026,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R u121 Z2538 121),(R Z5582 u93 93),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3564,(R Z6592 u31 31),Z3564,Z3564⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4670 u112 112) u127 127),(R Z7461 u99 99),(R u7 Z714 7)⟩,⟨(R u102 Z1744 102),Z5281,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2766,(R Z5689 u112 112),Z2766,Z2766⟩,⟨Z3800,(R Z6809 u31 31),Z3800,Z3800⟩⟩⟩,⟨⟨⟨Z88,Z4092,Z6953,Z88⟩,⟨(R u84 Z1004 84),(R (R Z4822 u76 76) u93 93),(R Z7712 u99 99),(R u84 Z1004 84)⟩,⟨(R u7 Z1995 7),(R Z5411 u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3030 57),Z5855,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u7 Z335 7),Z4359,Z7158,(R u7 Z335 7)⟩,⟨(R u71 Z1169 71),Z4947,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u46 Z2304 46),Z5506,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3385,Z6276,Z3385,Z3385⟩⟩,⟨⟨(R Z543 u76 76),Z4490,(R Z7344 u31 31),(R Z543 u76 76)⟩,⟨Z1388,Z5045,Z1388,Z1388⟩,⟨(R (R Z2608 u116 116) u122 122),(R Z5620 u96 96),(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,⟨Z3613,Z6719,Z3613,Z3613⟩⟩,⟨⟨Z782,Z4702,(R Z7513 u31 31),Z782⟩,⟨Z1776,(R Z5302 u127 127),Z1776,Z1776⟩,⟨Z2826,Z5705,Z2826,Z2826⟩,⟨Z3854,Z6833,Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z3983 u76 76),(R Z6866 u99 99),(R u1 Z12 1)⟩,⟨Z859,(R Z4743 u76 76),(R (R Z7588 u28 28) u31 31),Z859⟩,⟨(R Z1840 u44 44),(R Z5334 u93 93),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R Z2873 u127 127),Z5807,(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨Z194,(R Z4227 u112 112),(R Z7008 u31 31),Z194⟩,⟨Z1053,(R Z4847 u76 76),(R Z7754 u28 28),Z1053⟩,⟨(R u102 Z2069 102),(R Z5437 u96 96),(R u102 Z2069 102),(R u102 Z2069 102)⟩,⟨(R u126 Z3195 126),Z5972,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z386,(R Z4403 u93 93),Z7227,Z386⟩,⟨(R Z1232 u96 96),(R Z4973 u93 93),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2407,(R (R Z5531 u93 93) u127 127),Z2407,Z2407⟩,⟨Z3446,Z6440,Z3446,Z3446⟩⟩,⟨⟨Z652,(R Z4620 u127 127),(R Z7402 u31 31),Z652⟩,⟨(R (R (R Z1600 u79 79) u93 93) u96 96),Z5219,(R (R (R Z1600 u79 79) u93 93) u96 96),(R (R (R Z1600 u79 79) u93 93) u96 96)⟩,⟨(R (R Z2664 u99 99) u116 116),(R Z5641 u96 96),(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩,⟨Z3666,Z6756,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4014 u76 76),(R Z6894 u99 99),(R u65 Z28 65)⟩,⟨(R u84 Z902 84),(R Z4782 u76 76),Z7620,(R u84 Z902 84)⟩,⟨(R u102 Z1903 102),Z5360,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R Z2926 u116 116),Z5826,(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R u102 Z288 102),Z4279,(R Z7061 u99 99),(R u102 Z288 102)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z4882 u76 76) u127 127),(R Z7788 u31 31),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u121 Z2128 121),Z5475,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3320,Z6052,Z3320,Z3320⟩⟩,⟨⟨(R u65 Z430 65),(R Z4436 u96 96),(R Z7265 u99 99),(R u65 Z430 65)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z4994,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u46 Z2456 46),(R (R Z5570 u93 93) u112 112),(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3522,Z6516,Z3522,Z3522⟩⟩,⟨⟨Z686,(R Z4652 u112 112),Z7438,Z686⟩,⟨(R u65 Z1695 65),(R Z5245 u96 96),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2735,Z5676,Z2735,Z2735⟩,⟨Z3754,Z6785,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4046 u76 76) u127 127),Z6926,(R u1 Z45 1)⟩,⟨(R u84 Z945 84),(R Z4805 u76 76),(R Z7667 u99 99),(R u84 Z945 84)⟩,⟨(R (R u102 Z1972 102) u110 110),(R Z5397 u112 112),(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨(R u121 Z2959 121),(R Z5843 u112 112),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4320 u96 96),(R (R Z7128 u28 28) u31 31),(R u7 Z317 7)⟩,⟨Z1129,(R (R Z4900 u76 76) u127 127),Z1129,Z1129⟩,⟨(R u108 Z2225 108),(R Z5492 u112 112),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3353,(R Z6200 u31 31),Z3353,Z3353⟩⟩,⟨⟨Z493,(R (R Z4466 u96 96) u127 127),Z7314,Z493⟩,⟨(R (R Z1362 u28 28) u31 31),Z5033,(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩,⟨(R u121 Z2547 121),(R Z5589 u96 96),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3570,(R Z6632 u99 99),Z3570,Z3570⟩⟩,⟨⟨Z758,Z4681,(R Z7471 u99 99),Z758⟩,⟨(R u102 Z1751 102),Z5286,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨Z2771,Z5693,Z2771,Z2771⟩,⟨Z3806,Z6815,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4102,(R Z6964 u99 99),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1013 84),(R (R Z4826 u76 76) u96 96),Z7731,(R u84 Z1013 84)⟩,⟨(R u71 Z2012 71),Z5415,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3034 57),(R Z5859 u127 127),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4367 u127 127),(R Z7179 u31 31),(R u7 Z339 7)⟩,⟨(R u71 Z1175 71),(R Z4952 u93 93),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2334,(R (R Z5512 u93 93) u96 96),Z2334,Z2334⟩,⟨Z3412,(R Z6316 u31 31),Z3412,Z3412⟩⟩,⟨⟨Z551,Z4506,(R (R Z7353 u28 28) u31 31),Z551⟩,⟨Z1392,(R Z5050 u127 127),Z1392,Z1392⟩,⟨Z2613,(R (R Z5624 u96 96) u127 127),Z2613,Z2613⟩,⟨Z3617,(R Z6724 u99 99),Z3617,Z3617⟩⟩,⟨⟨(R (R (R (R Z807 u76 76) u79 79) u96 96) u112 112),(R Z4708 u127 127),(R Z7525 u28 28),(R (R (R (R Z807 u76 76) u79 79) u96 96) u112 112)⟩,⟨Z1787,(R Z5306 u127 127),Z1787,Z1787⟩,⟨Z2832,Z5790,Z2832,Z2832⟩,⟨Z3861,(R Z6842 u28 28),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3990 u76 76),Z6873,(R u1 Z16 1)⟩,⟨Z881,(R Z4747 u76 76),(R Z7592 u28 28),Z881⟩,⟨(R u108 Z1862 108),(R Z5340 u96 96),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R Z2877 u127 127),Z5812,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4244,(R Z7021 u99 99),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1072,(R Z4870 u76 76),(R Z7767 u28 28),Z1072⟩,⟨(R u57 Z2095 57),(R Z5441 u96 96),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3203 126),Z5988,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4408 u93 93),Z7242,(R u1 Z395 1)⟩,⟨(R u57 Z1248 57),(R (R Z4978 u93 93) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2413,(R Z5554 u93 93),Z2413,Z2413⟩,⟨Z3488,(R Z6460 u31 31),Z3488,Z3488⟩⟩,⟨⟨Z657,Z4628,Z7415,Z657⟩,⟨(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R Z5228 u93 93) u112 112),(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127)⟩,⟨(R u52 Z2669 52),(R Z5645 u96 96),(R u52 Z2669 52),(R u52 Z2669 52)⟩,⟨Z3691,Z6761,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4022 u76 76) u112 112),Z6900,(R u65 Z32 65)⟩,⟨(R u84 Z906 84),(R Z4787 u76 76),(R Z7636 u99 99),(R u84 Z906 84)⟩,⟨Z1923,(R Z5383 u112 112),Z1923,Z1923⟩,⟨(R Z2930 u116 116),Z5830,(R Z2930 u116 116),(R Z2930 u116 116)⟩⟩,⟨⟨(R u102 Z292 102),(R Z4287 u112 112),(R Z7072 u28 28),(R u102 Z292 102)⟩,⟨Z1107,(R (R Z4886 u76 76) u112 112),(R Z7800 u99 99),Z1107⟩,⟨(R u108 (R u106 Z2177 106) 108),Z5479,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨Z3324,(R Z6076 u99 99),Z3324,Z3324⟩⟩,⟨⟨Z443,(R Z4445 u96 96),(R Z7275 u99 99),Z443⟩,⟨Z1320,Z4999,Z1320,Z1320⟩,⟨(R (R Z2479 u44 44) u64 64),(R Z5574 u93 93),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3530,(R (R Z6544 u28 28) u99 99),Z3530,Z3530⟩⟩,⟨⟨Z695,(R Z4660 u112 112),(R Z7447 u28 28),Z695⟩,⟨Z1712,Z5252,Z1712,Z1712⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z5680 u112 112),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3762,Z6790,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4066 u93 93),Z6933,(R u65 Z65 65)⟩,⟨(R u84 Z952 84),(R Z4810 u76 76),Z7677,(R u84 Z952 84)⟩,⟨Z1977,(R Z5401 u112 112),Z1977,Z1977⟩,⟨(R u121 Z2963 121),(R Z5847 u112 112),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z322 71),Z4336,(R Z7132 u28 28),(R u71 Z322 71)⟩,⟨(R u7 Z1141 7),Z4931,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u108 Z2276 108),Z5496,(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z3372,Z6232,Z3372,Z3372⟩⟩,⟨⟨Z503,Z4478,Z7326,Z503⟩,⟨(R (R Z1366 u28 28) u31 31),(R Z5037 u112 112),(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨Z2556,(R Z5593 u96 96),Z2556,Z2556⟩,⟨Z3577,Z6656,Z3577,Z3577⟩⟩,⟨⟨Z770,Z4687,Z7487,Z770⟩,⟨(R u106 (R u102 Z1755 102) 106),(R Z5292 u112 112),(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨(R u126 Z2807 126),(R Z5697 u127 127),(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨Z3824,(R Z6820 u31 31),Z3824,Z3824⟩⟩⟩,⟨⟨⟨Z141,Z4116,Z6976,Z141⟩,⟨(R (R u84 Z1020 84) u116 116),(R (R Z4832 u76 76) u96 96),(R (R Z7736 u28 28) u31 31),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u71 Z2023 71),(R Z5422 u93 93),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z3058 121),Z5863,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4374 u93 93),Z7189,(R u7 Z343 7)⟩,⟨Z1191,Z4958,Z1191,Z1191⟩,⟨(R Z2344 u110 110),(R (R Z5516 u93 93) u96 96),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3422,Z6356,Z3422,Z3422⟩⟩,⟨⟨Z599,Z4591,(R Z7364 u31 31),Z599⟩,⟨(R u84 Z1429 84),(R Z5056 u127 127),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u52 Z2620 52),(R Z5629 u96 96),(R u52 Z2620 52),(R u52 Z2620 52)⟩,⟨Z3635,Z6735,Z3635,Z3635⟩⟩,⟨⟨(R u1 Z814 1),(R Z4719 u127 127),(R Z7538 u31 31),(R u1 Z814 1)⟩,⟨Z1791,Z5310,Z1791,Z1791⟩,⟨Z2842,(R Z5795 u127 127),Z2842,Z2842⟩,⟨Z3868,(R Z6848 u31 31),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z3996 u76 76) u93 93),Z6886,(R u65 Z20 65)⟩,⟨(R Z886 u20 20),(R Z4768 u76 76),(R Z7599 u31 31),(R Z886 u20 20)⟩,⟨(R Z1893 u38 38),(R Z5346 u96 96),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2888,(R Z5817 u112 112),Z2888,Z2888⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4252 u127 127),(R Z7044 u31 31),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1076,(R Z4874 u76 76),(R Z7773 u31 31),Z1076⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z5447 u112 112),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R (R (R Z3233 u31 31) u61 61) u64 64),(R Z6004 u99 99),(R (R (R Z3233 u31 31) u61 61) u64 64),(R (R (R Z3233 u31 31) u61 61) u64 64)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4415 u93 93),(R Z7251 u28 28),(R u1 Z405 1)⟩,⟨(R u121 Z1271 121),(R (R Z4984 u96 96) u112 112),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2423,(R Z5560 u93 93),Z2423,Z2423⟩,⟨Z3500,Z6476,Z3500,Z3500⟩⟩,⟨⟨(R u46 Z665 46),Z4639,Z7422,(R u46 Z665 46)⟩,⟨Z1659,(R Z5233 u93 93),Z1659,Z1659⟩,⟨(R u52 Z2677 52),(R (R Z5649 u96 96) u127 127),(R u52 Z2677 52),(R u52 Z2677 52)⟩,⟨Z3716,(R Z6769 u28 28),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4028 u76 76),(R Z6910 u99 99),(R u1 Z37 1)⟩,⟨Z928,(R Z4794 u76 76),(R Z7646 u28 28),Z928⟩,⟨(R u102 Z1956 102),Z5387,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u57 Z2946 57),Z5835,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z303 7),Z4306,Z7079,(R u7 Z303 7)⟩,⟨Z1119,(R Z4891 u76 76),(R Z7822 u99 99),Z1119⟩,⟨Z2207,Z5483,Z2207,Z2207⟩,⟨Z3328,Z6124,Z3328,Z3328⟩⟩,⟨⟨(R Z465 u42 42),(R Z4455 u96 96),Z7295,(R Z465 u42 42)⟩,⟨Z1331,(R Z5022 u112 112),Z1331,Z1331⟩,⟨(R u57 Z2518 57),(R Z5578 u93 93),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3547,(R Z6572 u31 31),Z3547,Z3547⟩⟩,⟨⟨(R Z703 u110 110),(R Z4665 u112 112),(R Z7453 u31 31),(R Z703 u110 110)⟩,⟨(R u102 Z1739 102),(R Z5257 u127 127),(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨Z2757,Z5685,Z2757,Z2757⟩,⟨Z3778,(R Z6797 u31 31),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4072 u96 96),(R Z6939 u99 99),(R u65 Z69 65)⟩,⟨(R u84 Z998 84),(R (R Z4818 u76 76) u93 93),(R (R Z7698 u31 31) u99 99),(R u84 Z998 84)⟩,⟨(R u7 Z1987 7),Z5406,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3020 57),(R (R Z5851 u112 112) u127 127),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4343 u112 112),Z7146,(R u71 Z329 71)⟩,⟨(R u71 Z1161 71),Z4943,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u46 Z2296 46),Z5501,(R u46 Z2296 46),(R u46 Z2296 46)⟩,⟨Z3378,Z6252,Z3378,Z3378⟩⟩,⟨⟨Z519,Z4484,Z7337,Z519⟩,⟨Z1379,(R (R Z5041 u112 112) u127 127),Z1379,Z1379⟩,⟨(R u52 Z2576 52),(R (R Z5597 u96 96) u127 127),(R u52 Z2576 52),(R u52 Z2576 52)⟩,⟨Z3591,Z6708,Z3591,Z3591⟩⟩,⟨⟨Z777,Z4696,Z7495,Z777⟩,⟨Z1768,(R (R Z5297 u112 112) u127 127),Z1768,Z1768⟩,⟨(R u126 (R u102 Z2815 102) 126),(R Z5701 u127 127),(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩,⟨Z3835,(R Z6829 u28 28),Z3835,Z3835⟩⟩⟩,⟨⟨⟨Z163,(R Z4199 u93 93),Z6986,Z163⟩,⟨Z1025,(R (R Z4836 u76 76) u96 96),(R Z7742 u28 28),Z1025⟩,⟨(R Z2052 u38 38),(R Z5427 u93 93),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨Z3071,(R Z5867 u127 127),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z363 71),(R Z4387 u93 93),Z7196,(R u71 Z363 71)⟩,⟨(R Z1205 u20 20),Z4963,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u62 (R u46 Z2351 46) 62),(R (R (R Z5520 u93 93) u96 96) u127 127),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3428,Z6400,Z3428,Z3428⟩⟩,⟨⟨Z620,Z4601,Z7371,Z620⟩,⟨(R (R (R Z1469 u30 30) u31 31) u61 61),Z5206,(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z1469 u30 30) u31 31) u61 61)⟩,⟨Z2626,(R (R Z5633 u96 96) u112 112),Z2626,Z2626⟩,⟨Z3645,Z6743,Z3645,Z3645⟩⟩,⟨⟨(R u65 Z843 65),(R Z4727 u127 127),Z7556,(R u65 Z843 65)⟩,⟨Z1822,Z5319,Z1822,Z1822⟩,⟨Z2852,(R Z5799 u112 112),Z2852,Z2852⟩,⟨Z3882,(R Z6853 u31 31),Z3882,Z3882⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3974 u76 76),Z6862,(R u1 Z6 1)⟩,⟨(R u65 Z853 65),(R (R Z4737 u76 76) u93 93),Z7577,(R u65 Z853 65)⟩,⟨Z1831,(R Z5326 u127 127),Z1831,Z1831⟩,⟨Z2863,Z5804,Z2863,Z2863⟩⟩,⟨⟨(R u84 Z183 84),Z4220,(R (R Z7002 u31 31) u99 99),(R u84 Z183 84)⟩,⟨Z1044,(R Z4844 u76 76),(R (R Z7749 u28 28) u99 99),Z1044⟩,⟨(R u102 Z2057 102),(R Z5434 u96 96),(R u102 Z2057 102),(R u102 Z2057 102)⟩,⟨(R (R Z3119 u116 116) u122 122),Z5956,(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4395 u93 93) u112 112),(R Z7218 u31 31),(R u71 Z368 71)⟩,⟨(R u84 Z1220 84),(R Z4970 u93 93),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2402,(R Z5528 u93 93),Z2402,Z2402⟩,⟨Z3441,(R Z6424 u99 99),Z3441,Z3441⟩⟩,⟨⟨(R (R Z649 u79 79) u93 93),Z4616,Z7391,(R (R Z649 u79 79) u93 93)⟩,⟨(R u126 Z1545 126),(R Z5215 u112 112),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R Z2661 u116 116),(R Z5638 u96 96),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3661,Z6752,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4002 u76 76),(R Z6891 u28 28),(R u65 Z25 65)⟩,⟨(R u84 Z894 84),(R Z4778 u76 76),(R Z7612 u99 99),(R u84 Z894 84)⟩,⟨(R u102 Z1899 102),(R Z5356 u112 112),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2920,(R (R Z5822 u112 112) u127 127),Z2920,Z2920⟩⟩,⟨⟨(R Z271 u38 38),(R Z4264 u96 96),Z7056,(R Z271 u38 38)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z4879 u76 76),(R Z7782 u31 31),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u121 Z2123 121),(R Z5453 u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3317,Z6032,Z3317,Z3317⟩⟩,⟨⟨(R u65 Z424 65),(R Z4424 u96 96),(R Z7259 u31 31),(R u65 Z424 65)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z4989 u96 96),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R (R (R Z2451 u79 79) u112 112) u127 127),(R (R Z5566 u93 93) u112 112),(R (R (R Z2451 u79 79) u112 112) u127 127),(R (R (R Z2451 u79 79) u112 112) u127 127)⟩,⟨Z3517,Z6504,Z3517,Z3517⟩⟩,⟨⟨Z681,(R Z4649 u112 112),Z7433,Z681⟩,⟨(R u1 Z1678 1),(R Z5241 u96 96),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u52 (R Z2692 u20 20) 52),(R Z5673 u112 112),(R u52 (R Z2692 u20 20) 52),(R u52 (R Z2692 u20 20) 52)⟩,⟨Z3750,Z6780,Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4039 u76 76),(R Z6922 u28 28),(R u1 Z42 1)⟩,⟨(R Z941 u20 20),(R (R Z4799 u76 76) u93 93),(R Z7657 u31 31),(R Z941 u20 20)⟩,⟨(R u102 Z1966 102),Z5394,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u121 Z2956 121),(R Z5840 u112 112),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4315 u93 93),Z7112,(R u7 Z310 7)⟩,⟨Z1126,(R (R Z4897 u76 76) u127 127),Z1126,Z1126⟩,⟨(R u108 Z2219 108),(R Z5489 u112 112),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3341,Z6184,Z3341,Z3341⟩⟩,⟨⟨(R u106 Z485 106),(R Z4462 u96 96),Z7308,(R u106 Z485 106)⟩,⟨(R Z1340 u122 122),(R Z5029 u112 112),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R u121 Z2541 121),(R Z5584 u93 93),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3566,(R Z6600 u31 31),Z3566,Z3566⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4671 u112 112) u127 127),Z7462,(R u7 Z716 7)⟩,⟨(R u106 Z1746 106),Z5282,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2767,(R Z5690 u112 112),Z2767,Z2767⟩,⟨Z3801,Z6810,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4095 u112 112),Z6959,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1007 84),(R (R Z4823 u76 76) u93 93),Z7718,(R u84 Z1007 84)⟩,⟨(R u7 Z1996 7),Z5412,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3031 57),(R Z5856 u127 127),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z336 7),Z4362,Z7160,(R u7 Z336 7)⟩,⟨(R u71 Z1171 71),Z4949,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2310,(R Z5507 u127 127),Z2310,Z2310⟩,⟨Z3386,Z6292,Z3386,Z3386⟩⟩,⟨⟨(R (R Z544 u76 76) u79 79),Z4492,Z7347,(R (R Z544 u76 76) u79 79)⟩,⟨Z1389,(R Z5046 u127 127),Z1389,Z1389⟩,⟨(R (R Z2610 u116 116) u122 122),(R Z5621 u96 96),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,⟨Z3614,Z6720,Z3614,Z3614⟩⟩,⟨⟨Z783,Z4703,(R Z7515 u99 99),Z783⟩,⟨Z1777,Z5303,Z1777,Z1777⟩,⟨Z2827,(R Z5706 u127 127),Z2827,Z2827⟩,⟨Z3858,(R (R Z6839 u28 28) u31 31),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z3984 u76 76),(R Z6868 u99 99),(R u1 Z13 1)⟩,⟨Z864,(R (R Z4744 u76 76) u112 112),(R Z7589 u28 28),Z864⟩,⟨(R u108 Z1855 108),(R Z5337 u93 93),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2874,Z5808,Z2874,Z2874⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4228 u112 112),(R Z7009 u99 99),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1056,(R (R Z4848 u76 76) u127 127),(R Z7756 u28 28),Z1056⟩,⟨(R u102 Z2072 102),(R Z5438 u96 96),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u126 Z3197 126),Z5976,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z387,(R Z4404 u93 93),(R Z7229 u31 31),Z387⟩,⟨Z1235,(R Z4974 u93 93),Z1235,Z1235⟩,⟨Z2409,(R Z5551 u93 93),Z2409,Z2409⟩,⟨Z3469,Z6448,Z3469,Z3469⟩⟩,⟨⟨Z653,(R Z4624 u112 112),Z7405,Z653⟩,⟨(R (R (R (R Z1602 u79 79) u93 93) u96 96) u127 127),Z5220,(R (R (R (R Z1602 u79 79) u93 93) u96 96) u127 127),(R (R (R (R Z1602 u79 79) u93 93) u96 96) u127 127)⟩,⟨(R Z2665 u99 99),(R (R Z5642 u96 96) u127 127),(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3670,(R Z6757 u99 99),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4016 u76 76),Z6895,(R u65 Z29 65)⟩,⟨(R u84 Z903 84),(R Z4784 u76 76),Z7622,(R u84 Z903 84)⟩,⟨(R u102 Z1905 102),Z5361,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R Z2927 u116 116),(R Z5827 u127 127),(R Z2927 u116 116),(R Z2927 u116 116)⟩⟩,⟨⟨(R u102 Z289 102),Z4280,Z7062,(R u102 Z289 102)⟩,⟨Z1103,(R (R Z4883 u76 76) u112 112),(R Z7795 u31 31),Z1103⟩,⟨(R u108 (R u106 Z2164 106) 108),Z5476,(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨Z3321,Z6056,Z3321,Z3321⟩⟩,⟨⟨(R u65 Z431 65),(R Z4438 u96 96),Z7266,(R u65 Z431 65)⟩,⟨Z1315,(R Z4995 u112 112),Z1315,Z1315⟩,⟨(R u46 Z2458 46),(R (R (R Z5571 u93 93) u112 112) u127 127),(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3524,Z6524,Z3524,Z3524⟩⟩,⟨⟨Z689,(R Z4654 u112 112),(R (R Z7444 u28 28) u31 31),Z689⟩,⟨(R u65 Z1703 65),(R (R Z5246 u96 96) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2740 u54 54) u61 61),Z5677,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3756,(R Z6786 u99 99),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4047 u76 76) u127 127),Z6927,(R u65 Z62 65)⟩,⟨(R u84 Z947 84),(R (R Z4806 u76 76) u112 112),(R Z7672 u99 99),(R u84 Z947 84)⟩,⟨(R (R u102 Z1974 102) u110 110),(R Z5398 u112 112),(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,⟨(R u121 Z2960 121),(R Z5844 u112 112),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z318 71),Z4322,(R Z7129 u28 28),(R u71 Z318 71)⟩,⟨(R u7 Z1132 7),(R Z4901 u76 76),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2241 u99 99),(R (R Z5493 u112 112) u127 127),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3355,Z6212,Z3355,Z3355⟩⟩,⟨⟨Z496,(R (R Z4467 u96 96) u127 127),(R Z7322 u28 28),Z496⟩,⟨(R (R Z1363 u28 28) u31 31),Z5034,(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨(R u121 Z2548 121),(R Z5590 u96 96),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3572,(R Z6636 u99 99),Z3572,Z3572⟩⟩,⟨⟨Z762,Z4683,(R Z7473 u99 99),Z762⟩,⟨(R u106 Z1752 106),Z5287,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u126 Z2800 126),Z5694,(R u126 Z2800 126),(R u126 Z2800 126)⟩,⟨Z3818,Z6817,Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4104,Z6965,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1017 84),(R (R Z4829 u76 76) u96 96),(R (R Z7733 u28 28) u31 31),(R u84 Z1017 84)⟩,⟨(R u71 Z2013 71),(R Z5416 u127 127),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z3046 121),Z5860,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4368 u127 127),(R Z7181 u99 99),(R u7 Z340 7)⟩,⟨Z1177,(R Z4953 u96 96),Z1177,Z1177⟩,⟨Z2336,(R (R Z5513 u93 93) u96 96),Z2336,Z2336⟩,⟨Z3413,Z6332,Z3413,Z3413⟩⟩,⟨⟨Z557,Z4508,(R (R Z7355 u28 28) u99 99),Z557⟩,⟨Z1393,Z5052,Z1393,Z1393⟩,⟨(R u52 Z2614 52),(R (R Z5625 u96 96) u112 112),(R u52 Z2614 52),(R u52 Z2614 52)⟩,⟨Z3619,Z6725,Z3619,Z3619⟩⟩,⟨⟨(R (R (R Z808 u79 79) u96 96) u112 112),Z4712,(R Z7528 u28 28),(R (R (R Z808 u79 79) u96 96) u112 112)⟩,⟨Z1788,Z5307,Z1788,Z1788⟩,⟨Z2836,Z5791,Z2836,Z2836⟩,⟨Z3863,(R Z6843 u28 28),Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z3992 u76 76),Z6875,(R u1 Z17 1)⟩,⟨Z882,(R Z4748 u76 76),(R Z7594 u28 28),Z882⟩,⟨(R (R Z1867 u99 99) u116 116),(R Z5343 u96 96),(R (R Z1867 u99 99) u116 116),(R (R Z1867 u99 99) u116 116)⟩,⟨Z2878,Z5814,Z2878,Z2878⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4247,Z7022,(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1073 u93 93),(R Z4871 u76 76),(R (R Z7769 u31 31) u99 99),(R Z1073 u93 93)⟩,⟨(R u57 Z2097 57),(R (R Z5442 u96 96) u127 127),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 Z3208 126),(R Z5992 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4411 u93 93),(R (R Z7248 u28 28) u31 31),(R u1 Z396 1)⟩,⟨(R u57 Z1254 57),(R Z4979 u96 96),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2415,(R Z5557 u93 93),Z2415,Z2415⟩,⟨Z3489,Z6464,Z3489,Z3489⟩⟩,⟨⟨(R u46 Z659 46),Z4630,(R Z7416 u99 99),(R u46 Z659 46)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R Z5230 u93 93),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64)⟩,⟨(R u52 Z2671 52),(R (R Z5646 u96 96) u127 127),(R u52 Z2671 52),(R u52 Z2671 52)⟩,⟨Z3692,Z6764,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4023 u76 76) u112 112),Z6905,(R u65 Z33 65)⟩,⟨Z909,(R Z4790 u76 76),Z7637,Z909⟩,⟨(R u102 Z1951 102),Z5384,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u57 Z2939 57),(R Z5831 u127 127),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u102 Z293 102),(R Z4288 u112 112),(R Z7073 u31 31),(R u102 Z293 102)⟩,⟨Z1108,(R (R Z4887 u76 76) u112 112),(R Z7802 u99 99),Z1108⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),(R Z5480 u127 127),(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨Z3325,Z6084,Z3325,Z3325⟩⟩,⟨⟨Z452,(R Z4447 u96 96),(R Z7277 u99 99),Z452⟩,⟨Z1322,Z5000,Z1322,Z1322⟩,⟨Z2507,(R Z5575 u93 93),Z2507,Z2507⟩,⟨Z3531,(R Z6552 u28 28),Z3531,Z3531⟩⟩,⟨⟨(R Z700 u110 110),(R Z4662 u112 112),(R Z7448 u28 28),(R Z700 u110 110)⟩,⟨(R (R Z1734 u38 38) u42 42),Z5253,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨Z2746,Z5681,Z2746,Z2746⟩,⟨Z3763,Z6794,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4067 u93 93),Z6934,(R u65 Z66 65)⟩,⟨Z958,(R Z4811 u76 76),(R (R Z7688 u28 28) u31 31),Z958⟩,⟨(R u7 Z1981 7),(R (R Z5402 u112 112) u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z5848 u112 112),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u71 Z325 71),Z4339,(R Z7134 u28 28),(R u71 Z325 71)⟩,⟨(R u7 Z1145 7),Z4932,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u108 (R u106 Z2282 106) 108),Z5497,(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,⟨Z3373,Z6236,Z3373,Z3373⟩⟩,⟨⟨Z512,Z4479,(R Z7333 u28 28),Z512⟩,⟨Z1372,(R Z5038 u112 112),Z1372,Z1372⟩,⟨Z2560,(R Z5594 u96 96),Z2560,Z2560⟩,⟨Z3578,Z6664,Z3578,Z3578⟩⟩,⟨⟨Z771,Z4688,(R Z7491 u28 28),Z771⟩,⟨(R u106 (R u102 Z1756 102) 106),(R Z5293 u112 112),(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨(R u126 Z2809 126),Z5698,(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3825,(R Z6822 u99 99),Z3825,Z3825⟩⟩⟩,⟨⟨⟨Z152,Z4191,(R Z6982 u28 28),Z152⟩,⟨(R (R u84 Z1021 84) u116 116),(R (R Z4833 u76 76) u96 96),(R (R Z7738 u28 28) u31 31),(R (R u84 Z1021 84) u116 116)⟩,⟨Z2030,(R Z5423 u93 93),Z2030,Z2030⟩,⟨(R u121 Z3059 121),Z5864,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4375 u93 93),Z7191,(R u7 Z344 7)⟩,⟨Z1196,(R Z4959 u112 112),Z1196,Z1196⟩,⟨(R Z2345 u110 110),(R (R Z5517 u93 93) u96 96),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3424,Z6360,Z3424,Z3424⟩⟩,⟨⟨Z602,(R Z4594 u112 112),(R Z7367 u31 31),Z602⟩,⟨(R u84 Z1435 84),Z5196,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u52 Z2621 52),(R Z5630 u96 96),(R u52 Z2621 52),(R u52 Z2621 52)⟩,⟨Z3641,(R Z6738 u28 28),Z3641,Z3641⟩⟩,⟨⟨(R u1 Z817 1),(R Z4720 u127 127),Z7540,(R u1 Z817 1)⟩,⟨Z1818,(R Z5311 u127 127),Z1818,Z1818⟩,⟨Z2843,(R Z5796 u112 112),Z2843,Z2843⟩,⟨Z3875,(R (R Z6849 u31 31) u99 99),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3998 u76 76) u96 96),Z6887,(R u65 Z21 65)⟩,⟨(R Z887 u20 20),(R (R Z4770 u76 76) u93 93),(R Z7602 u31 31),(R Z887 u20 20)⟩,⟨(R Z1894 u38 38),(R Z5347 u96 96),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u52 Z2897 52),(R Z5818 u112 112),(R u52 Z2897 52),(R u52 Z2897 52)⟩⟩,⟨⟨Z247,Z4255,(R Z7046 u99 99),Z247⟩,⟨Z1077,(R (R Z4875 u76 76) u127 127),(R (R Z7776 u31 31) u99 99),Z1077⟩,⟨(R u121 (R u106 Z2115 106) 121),Z5448,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R (R (R Z3234 u31 31) u61 61) u64 64),Z6008,(R (R (R Z3234 u31 31) u61 61) u64 64),(R (R (R Z3234 u31 31) u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4416 u93 93),(R Z7252 u28 28),(R u65 Z415 65)⟩,⟨(R u121 Z1276 121),(R Z4985 u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2426,(R Z5561 u93 93),Z2426,Z2426⟩,⟨Z3501,Z6484,Z3501,Z3501⟩⟩,⟨⟨(R u46 Z667 46),Z4640,(R Z7424 u28 28),(R u46 Z667 46)⟩,⟨(R u1 Z1663 1),(R (R Z5234 u93 93) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u52 Z2678 52),(R Z5650 u96 96),(R u52 Z2678 52),(R u52 Z2678 52)⟩,⟨Z3719,(R Z6770 u31 31),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4030 u76 76),Z6911,(R u1 Z38 1)⟩,⟨Z932,(R Z4795 u76 76),(R Z7649 u28 28),Z932⟩,⟨(R u102 Z1957 102),(R Z5389 u127 127),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u57 Z2947 57),(R Z5836 u127 127),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z304 7),Z4307,Z7089,(R u7 Z304 7)⟩,⟨Z1121,(R Z4892 u76 76),(R Z7824 u99 99),Z1121⟩,⟨(R Z2210 u44 44),Z5485,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3331,Z6128,Z3331,Z3331⟩⟩,⟨⟨Z472,(R Z4456 u96 96),(R Z7297 u28 28),Z472⟩,⟨(R Z1336 u122 122),Z5023,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R u57 Z2524 57),(R Z5579 u93 93),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3550,(R (R Z6576 u31 31) u99 99),Z3550,Z3550⟩⟩,⟨⟨(R Z704 u110 110),(R Z4666 u112 112),(R Z7455 u31 31),(R Z704 u110 110)⟩,⟨(R u106 Z1740 106),Z5277,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2758,(R Z5686 u127 127),Z2758,Z2758⟩,⟨Z3780,Z6800,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4074,Z6940,(R u65 Z70 65)⟩,⟨(R u84 Z999 84),(R (R (R Z4819 u76 76) u93 93) u112 112),(R Z7699 u31 31),(R u84 Z999 84)⟩,⟨(R u7 Z1990 7),(R Z5407 u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3021 57),(R (R Z5852 u112 112) u127 127),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z332 71),Z4347,(R Z7152 u99 99),(R u71 Z332 71)⟩,⟨(R u71 Z1163 71),Z4944,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u46 Z2297 46),(R Z5502 u127 127),(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3380,(R Z6260 u31 31),Z3380,Z3380⟩⟩,⟨⟨Z535,(R Z4485 u112 112),Z7338,Z535⟩,⟨Z1384,Z5042,Z1384,Z1384⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z5617 u96 96),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3593,Z6713,Z3593,Z3593⟩⟩,⟨⟨Z778,Z4698,(R Z7503 u31 31),Z778⟩,⟨Z1770,Z5298,Z1770,Z1770⟩,⟨(R u126 Z2816 126),Z5702,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3837,(R Z6830 u31 31),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4200 u93 93),(R (R Z6992 u28 28) u31 31),(R Z164 u20 20)⟩,⟨Z1028,(R (R (R Z4837 u76 76) u96 96) u127 127),(R Z7743 u28 28),Z1028⟩,⟨(R Z2053 u38 38),(R Z5428 u93 93),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z5868 u127 127),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4388 u93 93),Z7199,(R u71 Z364 71)⟩,⟨(R Z1207 u20 20),Z4964,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z5523 u93 93),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3430,Z6404,Z3430,Z3430⟩⟩,⟨⟨Z621,Z4602,(R Z7377 u99 99),Z621⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),(R Z5207 u127 127),(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z1470 u30 30) u31 31) u61 61)⟩,⟨Z2632,(R (R Z5634 u96 96) u112 112),Z2632,Z2632⟩,⟨Z3647,Z6745,Z3647,Z3647⟩⟩,⟨⟨(R u65 Z845 65),(R Z4728 u127 127),(R Z7568 u28 28),(R u65 Z845 65)⟩,⟨(R u52 Z1824 52),(R Z5320 u112 112),(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨Z2854,(R Z5800 u112 112),Z2854,Z2854⟩,⟨Z3883,(R Z6855 u31 31),Z3883,Z3883⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38949 ok38949)
