import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1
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
private def s18807 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 114358336749576) (lf 155653) (lf 155653)) (node (lf 7181017131) (lf 7305793440084505690132) (lf 7181017131) (lf 7181017131)) (lf 2040021) (lf 131950724382778)) (node (node (lf 112711552966797) (lf 1130507971215212582) (lf 112711552966797) (lf 112711552966797)) (node (lf 7010591510958326464662) (lf 8191246171619522560036) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1974503) (lf 136354743910424)) (node (node (lf 12282175639) (lf 7674512142180183867400) (lf 12282175639) (lf 12282175639)) (lf 15235326147) (lf 2056411) (lf 1116998272918487094)) (node (node (lf 1297089471455658008) (lf 6124985642184786214924) (lf 1297089471455658008) (lf 1297089471455658008)) (lf 112713566560397) (lf 3195211) (lf 15302557802))) (node (node (node (lf 1597579) (lf 1130488178797658132) (lf 1597579) (lf 1597579)) (node (lf 130303739076749) (lf 855785094336987158) (lf 130303739076749) (lf 130303739076749)) (lf 1126021967331803290) (lf 15302557831)) (node (node (lf 9731940489) (lf 138001058758704) (lf 9731940489) (lf 9731940489)) (node (lf 12416622745) (lf 7674728331454972461094) (lf 12416622745) (lf 12416622745)) (lf 16175177901) (lf 136354743943196)) (node (node (lf 88520954912905) (lf 6051252706886319079432) (lf 88520954912905) (lf 88520954912905)) (lf 8412670172896167502018) (lf 3195139) (lf 15302557754)) (node (node (lf 8265006124671624741008) (lf 7305649320498383061004) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 14966972619) (lf 3441009) (lf 1035953273654001760))) (node (node (node (lf 10000343173) (lf 1130491477735243802) (lf 10000343173) (lf 10000343173)) (node (lf 1450033) (lf 7305658335394219212826) (lf 1450033) (lf 1450033)) (lf 17248821471) (lf 136355549110384)) (node (node (lf 12013707411) (lf 1130511271360757822) (lf 12013707411) (lf 12013707411)) (node (lf 69823216705591) (lf 7305793455477668479024) (lf 69823216705591) (lf 69823216705591)) (lf 202317723713616) (lf 1117015864433705004)) (node (node (lf 981871590588432522) (lf 7453232278088559411208) (lf 981871590588432522) (lf 981871590588432522)) (lf 1646665) (lf 3195157) (lf 1026943873228472384)) (node (node (lf 11611185285) (lf 6124994653782087483412) (lf 11611185285) (lf 11611185285)) (lf 132505178579089) (lf 774702707851493400) (lf 136355548889194))) (node (node (node (lf 145140366901257) (lf 104464342564896) (lf 145140366901257) (lf 145140366901257)) (node (lf 12282388643) (lf 7305793446681575456800) (lf 12282388643) (lf 12282388643)) (lf 15906676933) (lf 981868287690752024)) (node (node (lf 117108257235077) (lf 5460866824533992112136) (lf 117108257235077) (lf 117108257235077)) (node (lf 106115288670369) (lf 936857586492899398) (lf 106115288670369) (lf 106115288670369)) (lf 2023651) (lf 136354073051226)) (node (node (lf 10805829783) (lf 909828288926007304) (lf 10805829783) (lf 10805829783)) (lf 120410416455883) (lf 3195173) (lf 136354744303688)) (node (node (lf 1368229) (lf 7674566191972782178324) (lf 1368229) (lf 1368229)) (lf 14295916693) (lf 94567328989228) (lf 1130485978969063432)))) (node (node (node (node (lf 1161964990027153412) (lf 1130484879725854732) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 94569476931722) (lf 8191291198819703324692) (lf 94569476931722) (lf 94569476931722)) (lf 1843353) (lf 136352327852096)) (node (node (lf 7527046286980976582794) (lf 1130517866820010022) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 9076653869361651826838) (lf 8781415882289246978086) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1974501) (lf 819740897981153308)) (node (node (lf 1253401) (lf 828744803935240200) (lf 1253401) (lf 1253401)) (lf 14161633475) (lf 17181917420) (lf 125356540411958)) (node (node (lf 106113677910169) (lf 828744804203675660) (lf 106113677910169) (lf 106113677910169)) (lf 130306155323533) (lf 3211601) (lf 16644735082))) (node (node (node (lf 7158066364012550996100) (lf 1130500273425743892) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1062944631225090188) (lf 999900282413105174) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 15101321435) (lf 16644735115)) (node (node (lf 10805715081) (lf 1130514568956166192) (lf 10805715081) (lf 10805715081)) (node (lf 136902151184537) (lf 8191147095726255112234) (lf 136902151184537) (lf 136902151184537)) (lf 1080994217999302828) (lf 7084369473998944649260)) (node (node (lf 10805780617) (lf 7231844327605877866504) (lf 10805780617) (lf 10805780617)) (lf 8412670172896167501956) (lf 3482023) (lf 123152416636986)) (node (node (lf 12013838499) (lf 8781442889593360089100) (lf 12013838499) (lf 12013838499)) (lf 16040845519) (lf 3539313) (lf 8855473106447699329120))) (node (node (node (lf 11074117765) (lf 1130496975293464602) (lf 11074117765) (lf 11074117765)) (node (lf 1369155863667154988) (lf 936849887898239002) (lf 1369155863667154988) (lf 1369155863667154988)) (lf 17248821409) (lf 1026906487148216344)) (node (node (lf 12013756563) (lf 1130517868430622782) (lf 12013756563) (lf 12013756563)) (node (lf 12886466718) (lf 7674755358550294872112) (lf 12886466718) (lf 12886466718)) (lf 17248952559) (lf 94566456573996)) (node (node (lf 15944730714125) (lf 6494019600652427411464) (lf 15944730714125) (lf 15944730714125)) (lf 44535120437257) (lf 3227927) (lf 136352327614528)) (node (node (lf 15369281669) (lf 7674521155976508391444) (lf 15369281669) (lf 15369281669)) (lf 8855446076609906933904) (lf 116558434197528) (lf 16845553686))) (node (node (node (lf 1269899) (lf 1130512368859136032) (lf 1269899) (lf 1269899)) (node (lf 99517816152213) (lf 8191246169420499304480) (lf 99517816152213) (lf 99517816152213)) (lf 61029808136231) (lf 83571339903000)) (node (node (lf 117110136348821) (lf 6493884492663606050824) (lf 117110136348821) (lf 117110136348821)) (node (lf 869299194036617376) (lf 1071967774337515594) (lf 869299194036617376) (lf 869299194036617376)) (lf 2056371) (lf 16644472938)) (node (node (lf 12819095707) (lf 7231979435594699227144) (lf 12819095707) (lf 12819095707)) (lf 981897982156300426) (lf 3391803) (lf 1035937873914544200)) (node (node (lf 1515687) (lf 6494001592850987663380) (lf 1515687) (lf 1515687)) (lf 1728711) (lf 864791193341919286) (lf 1130493675550572552)))) (node (node (node (node (lf 1335429) (lf 1130496974353940492) (lf 1335429) (lf 1335429)) (node (lf 26941055131661) (lf 7674566193072293806102) (lf 26941055131661) (lf 26941055131661)) (lf 15101239449) (lf 125357748445256)) (node (node (lf 1302673) (lf 138001058709546) (lf 1302673) (lf 1302673)) (node (lf 101717107974297) (lf 8781442903887011250214) (lf 101717107974297) (lf 101717107974297)) (lf 1974473) (lf 85770363158556)) (node (node (lf 18143619751945) (lf 8781325793804024987656) (lf 18143619751945) (lf 18143619751945)) (lf 112713432342723) (lf 1720444884026638398) (lf 981890277923356730)) (node (node (lf 123705863938193) (lf 7231817308207136849932) (lf 123705863938193) (lf 123705863938193)) (lf 1062963875027697804) (lf 3318163) (lf 8855446081551400173658))) (node (node (node (lf 2483101701) (lf 114359142055956) (lf 2483101701) (lf 2483101701)) (node (lf 516145) (lf 8191237156723686408214) (lf 516145) (lf 516145)) (lf 14967070879) (lf 136354072715354)) (node (node (lf 14027071633) (lf 138001461477438) (lf 14027071633) (lf 14027071633)) (node (lf 172627486793754) (lf 1071957877793341482) (lf 172627486793754) (lf 172627486793754)) (lf 69826438324327) (lf 94565114003500)) (node (node (lf 50031738724379) (lf 8781370829800298774536) (lf 50031738724379) (lf 50031738724379)) (lf 179227241021511) (lf 3227913) (lf 1080990361923141690)) (node (node (lf 15235113123) (lf 909828289194442764) (lf 15235113123) (lf 15235113123)) (lf 62128917192781) (lf 3219847) (lf 136354475262048))) (node (node (node (lf 1122439) (lf 1130507970409906202) (lf 1122439) (lf 1122439)) (node (lf 132504104607917) (lf 855785095008075808) (lf 132504104607917) (lf 132504104607917)) (lf 15369789635) (lf 1116987275788779544)) (node (node (lf 99516071190675) (lf 1130514570432561222) (lf 99516071190675) (lf 99516071190675)) (node (lf 35738356162593) (lf 936853188446388286) (lf 35738356162593) (lf 35738356162593)) (lf 16175177937) (lf 16644472890)) (node (node (lf 86322065875085) (lf 7305703361494888349704) (lf 86322065875085) (lf 86322065875085)) (lf 1712329) (lf 3162395) (lf 1117004871196311624)) (node (node (lf 125906229436549) (lf 7305604288900155785236) (lf 125906229436549) (lf 125906229436549)) (lf 14295916739) (lf 125354527219736) (lf 16845766704))) (node (node (node (lf 42334217805837) (lf 1130496975964553252) (lf 42334217805837) (lf 42334217805837)) (node (lf 99517749035156) (lf 7010555471708161441828) (lf 99517749035156) (lf 99517749035156)) (lf 16577781959) (lf 954873082366459928)) (node (node (lf 7822230218758660702340) (lf 7674476113383164837896) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1153027619828400288) (lf 7674728344649111994430) (lf 1153027619828400288) (lf 1153027619828400288)) (lf 1126035161941164210) (lf 981884780365168694)) (node (node (lf 14966841503) (lf 8781505937789120135176) (lf 14966841503) (lf 14966841503)) (lf 44535388921925) (lf 3522881) (lf 1080973870188331080)) (node (node (lf 1515685) (lf 7305676346494193844244) (lf 1515685) (lf 1515685)) (lf 1826967) (lf 1080963975187660854) (lf 12349145096)))) (node (node (node (node (lf 1335431) (lf 1130507969470382092) (lf 1335431) (lf 1335431)) (node (lf 97318390292621) (lf 7674593214670058078230) (lf 97318390292621) (lf 97318390292621)) (lf 190221820584010) (lf 1080976069815566412)) (node (node (lf 1302663) (lf 1130514568553513002) (lf 1302663) (lf 1302663)) (node (lf 16711622839) (lf 909828290939273254) (lf 16711622839) (lf 16711622839)) (lf 199018987479114) (lf 864776898818342940)) (node (node (lf 101715631349911) (lf 828747002958528520) (lf 101715631349911) (lf 101715631349911)) (lf 125908377247941) (lf 17248821441) (lf 109959619084346)) (node (node (lf 7084274890716363292816) (lf 7231844329804901122060) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 14027448519) (lf 3391851) (lf 8855473103149164445786))) (node (node (node (lf 4630618117) (lf 1130496975025029142) (lf 4630618117) (lf 4630618117)) (node (lf 909355) (lf 7010483408616565243930) (lf 909355) (lf 909355)) (lf 193520556818512) (lf 1080990363466727526)) (node (node (lf 1812111379) (lf 138002669437008) (lf 1812111379) (lf 1812111379)) (node (lf 4362592315) (lf 882806693846089776) (lf 4362592315) (lf 4362592315)) (lf 131957436235982) (lf 864785694911365164)) (node (node (lf 120407060603027) (lf 828753600028393480) (lf 120407060603027) (lf 120407060603027)) (lf 13893165251) (lf 3244301) (lf 8456585274)) (node (node (lf 12148056227) (lf 7305793435686459179020) (lf 12148056227) (lf 12148056227)) (lf 1513271053890756680) (lf 3408255) (lf 16644866174))) (node (node (node (lf 1122313) (lf 1130534358689366042) (lf 1122313) (lf 1122313)) (node (lf 1080969475564863632) (lf 999900283084193824) (lf 1080969475564863632) (lf 1080969475564863632)) (lf 1035953273856082082) (lf 7084369463003828371480)) (node (node (lf 117110136283283) (lf 1130517869235929162) (lf 117110136283283) (lf 117110136283283)) (node (lf 106115691389105) (lf 909834889216999492) (lf 106115691389105) (lf 106115691389105)) (lf 16174948529) (lf 136353133527116)) (node (node (lf 87971467575436) (lf 8781442887394336833544) (lf 87971467575436) (lf 87971467575436)) (lf 58829979623499) (lf 3178785) (lf 1026943873765343304)) (node (node (lf 15503646887) (lf 828750302298767380) (lf 15503646887) (lf 15503646887)) (lf 1728659) (lf 83571944439832) (lf 16846143582))) (node (node (node (lf 95118293082253) (lf 1130534359360454692) (lf 95118293082253) (lf 95118293082253)) (node (lf 101717107957911) (lf 7305793448880598712356) (lf 101717107957911) (lf 101717107957911)) (lf 16175128805) (lf 136353670168600)) (node (node (lf 152833727062034) (lf 6493920521460625080328) (lf 152833727062034) (lf 152833727062034)) (node (lf 5033746499) (lf 8781587032269226901566) (lf 5033746499) (lf 5033746499)) (lf 2023607) (lf 7379562420672666271798)) (node (node (lf 53328528777241) (lf 8781532959386884407304) (lf 53328528777241) (lf 53328528777241)) (lf 114912724082885) (lf 3227975) (lf 136353132920908)) (node (node (lf 1450121) (lf 7674638249566820237332) (lf 1450121) (lf 1450121)) (lf 14161600663) (lf 119856096297018) (lf 1130511267736879112))))) (node (node (node (node (node (lf 286725) (lf 1130517864806744072) (lf 286725) (lf 286725)) (node (lf 58827831877675) (lf 7674728321559367811092) (lf 58827831877675) (lf 58827831877675)) (lf 1745049) (lf 16644137018)) (node (node (lf 6346382602072256233604) (lf 1130511269750145062) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 9076653869361651925158) (lf 8191291207615796346916) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 2040039) (lf 136349643423768)) (node (node (lf 12282159251) (lf 8781316786604770230280) (lf 12282159251) (lf 12282159251)) (lf 13624729795) (lf 2105595) (lf 900819989488533558)) (node (node (lf 1297089473536073752) (lf 6493920523659648335884) (lf 1297089473536073752) (lf 1297089473536073752)) (lf 130305886871693) (lf 3244363) (lf 131956697890928))) (node (node (node (lf 1335443) (lf 1130491477332590612) (lf 1335443) (lf 1335443)) (node (lf 792728653582860428) (lf 882806692101259286) (lf 792728653582860428) (lf 792728653582860428)) (lf 1126020317460381850) (lf 126458065379430)) (node (node (lf 10805715085) (lf 1130507971886301232) (lf 10805715085) (lf 10805715085)) (node (lf 16711622837) (lf 7674737338654227218470) (lf 16711622837) (lf 16711622837)) (lf 15906676941) (lf 136349911859228)) (node (node (lf 10805780629) (lf 6125039683181291503624) (lf 10805780629) (lf 10805780629)) (lf 7822338331541218279556) (lf 3227907) (lf 119853881704506)) (node (node (lf 8265006124671490523280) (lf 7305658327697637818380) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 16040714443) (lf 3457393) (lf 125359358820448))) (node (node (node (lf 11074084997) (lf 1130493676758532122) (lf 11074084997) (lf 11074084997)) (node (lf 4362477613) (lf 7305703371390492999706) (lf 4362477613) (lf 4362477613)) (lf 15101321377) (lf 16644137086)) (node (node (lf 14161191059) (lf 1130512370872401982) (lf 14161191059) (lf 14161191059)) (node (lf 106115691372703) (lf 7674728336952530599984) (lf 106115691372703) (lf 106115691372703)) (lf 202317723713584) (lf 136354744074284)) (node (node (lf 1286173) (lf 7674593206973476683784) (lf 1286173) (lf 1286173)) (lf 44535120453701) (lf 3227925) (lf 1117015865775882304)) (node (node (lf 15369347237) (lf 6493929535256949604372) (lf 15369347237) (lf 15369347237)) (lf 8855446076609906966728) (lf 819738704393715736) (lf 16644030570))) (node (node (node (lf 9731907717) (lf 1130507970812559392) (lf 9731907717) (lf 9731907717)) (node (lf 12282388627) (lf 7674728328156437577760) (lf 12282388627) (lf 12282388627)) (lf 15369543845) (lf 1008889885857628184)) (node (node (lf 117110136316053) (lf 5682227753418909384712) (lf 117110136316053) (lf 117110136316053)) (node (lf 141300197695665) (lf 999907981276201030) (lf 141300197695665) (lf 141300197695665)) (lf 2023603) (lf 15302295658)) (node (node (lf 12819112095) (lf 936849886690279432) (lf 12819112095) (lf 12819112095)) (lf 120410282221763) (lf 3260711) (lf 125357748371528)) (node (node (lf 12416589991) (lf 6125057704176870785044) (lf 12416589991) (lf 12416589991)) (lf 14295802005) (lf 136350985707564) (lf 1130488177992351752)))) (node (node (node (node (lf 1106053) (lf 87970325725196) (lf 1106053) (lf 1106053)) (node (lf 11476942986) (lf 828750302432985110) (lf 11476942986) (lf 11476942986)) (lf 2040009) (lf 105562445430848)) (node (node (lf 7527046286980775231620) (lf 1130525563401519142) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 9076653868811560468630) (lf 7231916401692590342182) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 2040037) (lf 7084369465202851627036)) (node (node (lf 18143619768341) (lf 7231799291609604079624) (lf 18143619768341) (lf 18143619768341)) (lf 15235375299) (lf 210015244632158) (lf 100064014712886)) (node (node (lf 123708011454623) (lf 7231799293808627335180) (lf 123708011454623) (lf 123708011454623)) (lf 130305886822541) (lf 3244369) (lf 136355549708400))) (node (node (node (lf 1089541) (lf 104463537258516) (lf 1089541) (lf 1089541)) (node (lf 1062946280693858444) (lf 1071957876451164182) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 15101321423) (lf 1008926172627337306)) (node (node (lf 11879456905) (lf 1130517867491098672) (lf 11879456905) (lf 11879456905)) (node (lf 9150449853405433594008) (lf 855785095679164458) (lf 9150449853405433594008) (lf 9150449853405433594008)) (lf 62129856929895) (lf 819749697295401004)) (node (node (lf 12416458905) (lf 7305631303900850290696) (lf 12416458905) (lf 12416458905)) (lf 1630279) (lf 3514795) (lf 16644866106)) (node (node (lf 15235063971) (lf 855785093665898508) (lf 15235063971) (lf 15235063971)) (lf 1712209) (lf 3252619) (lf 1035951068054077536))) (node (node (node (lf 13221601413) (lf 1130500273828397082) (lf 13221601413) (lf 13221601413)) (node (lf 12953460909) (lf 7674755346455666966554) (lf 12953460909) (lf 12953460909)) (lf 141302345375905) (lf 1116978479695626264)) (node (node (lf 1220629) (lf 130854635290686) (lf 1220629) (lf 1220629)) (node (lf 105565935550622) (lf 882809992917844030) (lf 105565935550622) (lf 105565935550622)) (lf 16175194321) (lf 1117024660526858284)) (node (node (lf 18143888187405) (lf 828759097586614280) (lf 18143888187405) (lf 18143888187405)) (lf 1477224663142154248) (lf 3277079) (lf 105561572851776)) (node (node (lf 99517413499013) (lf 8191029990041315360788) (lf 99517413499013) (lf 99517413499013)) (lf 8855446076609772716176) (lf 981868290979348504) (lf 16845586458))) (node (node (node (lf 1400971) (lf 114359947362336) (lf 1400971) (lf 1400971)) (node (lf 101716973625493) (lf 7674755349754201849888) (lf 101716973625493) (lf 101716973625493)) (lf 15504007367) (lf 1026926278357811224)) (node (node (lf 117110136283269) (lf 828739306377019400) (lf 117110136283269) (lf 117110136283269)) (node (lf 1153027620231119024) (lf 999913478834339920) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 1859795) (lf 136355549446256)) (node (node (lf 14966579355) (lf 7305766411889671651336) (lf 14966579355) (lf 14966579355)) (lf 981896882577490058) (lf 3473723) (lf 1080973869248757832)) (node (node (lf 1368201) (lf 828753600833699860) (lf 1368201) (lf 1368201)) (lf 1728663) (lf 116560447496246) (lf 1130494775062216712)))) (node (node (node (node (lf 1597573) (lf 1130500272888872972) (lf 1597573) (lf 1597573)) (node (lf 24741897609229) (lf 7305649325995941199894) (lf 24741897609229) (lf 24741897609229)) (lf 1117015867118911640) (lf 125357748478024)) (node (node (lf 1695889) (lf 104465013653546) (lf 1695889) (lf 1695889)) (node (lf 12953526455) (lf 855785095410728998) (lf 12953526455) (lf 12953526455)) (lf 2040009) (lf 7379562406379015110684)) (node (node (lf 88520954929301) (lf 5903651732698609958920) (lf 88520954929301) (lf 88520954929301)) (lf 117111747289283) (lf 17249018049) (lf 125357210992698)) (node (node (lf 123708011454621) (lf 7305604284502109274124) (lf 123708011454621) (lf 123708011454621)) (lf 1062962225558880396) (lf 3375457) (lf 1008926171754922074))) (node (node (node (lf 4630585349) (lf 1130488178931875862) (lf 4630585349) (lf 4630585349)) (node (lf 909361) (lf 7674737329858134196246) (lf 909361) (lf 909361)) (lf 1008928926708908190) (lf 1035951068658057312)) (node (node (lf 14027202705) (lf 138001998348358) (lf 14027202705) (lf 14027202705)) (node (lf 172627285327898) (lf 7674701312056231444522) (lf 172627285327898) (lf 172627285327898)) (lf 16108085478) (lf 94566456180780)) (node (node (lf 1270046982634954770) (lf 828752500516749320) (lf 1270046982634954770) (lf 1270046982634954770)) (lf 179227241013314) (lf 3293449) (lf 126452293746746)) (node (node (lf 1315075282931302404) (lf 936849886958714892) (lf 1315075282931302404) (lf 1315075282931302404)) (lf 62128917192777) (lf 3416479) (lf 136354878750822))) (node (node (node (lf 1237127) (lf 1130512368456482842) (lf 1237127) (lf 1237127)) (node (lf 12953460881) (lf 882806692772347936) (lf 12953460881) (lf 12953460881)) (lf 15369789603) (lf 125356406407192)) (node (node (lf 117108257235091) (lf 114362497499206) (lf 117108257235091) (lf 117108257235091)) (node (lf 175926223028272) (lf 999903583229689918) (lf 175926223028272) (lf 175926223028272)) (lf 132507057660081) (lf 136352328220736)) (node (node (lf 88521223348365) (lf 7453277314084833198088) (lf 88521223348365) (lf 88521223348365)) (lf 14027399305) (lf 3195163) (lf 125358554284104)) (node (node (lf 3691307043) (lf 7674539170375017906196) (lf 3691307043) (lf 3691307043)) (lf 14295916691) (lf 1035911486239457304) (lf 16845881406))) (node (node (node (lf 1206988891270258692) (lf 1130500274499485732) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 101167217803412) (lf 891813892295540772) (lf 101167217803412) (lf 101167217803412)) (lf 15503777959) (lf 8265060162915189489688)) (node (node (lf 7822230220957885309060) (lf 5682263782215928414216) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1597507) (lf 8781532989073698357310) (lf 1597507) (lf 1597507)) (lf 2040055) (lf 125356539854902)) (node (node (lf 8191210140627843104918) (lf 7453367386077380771848) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 44535388921869) (lf 3547567) (lf 136353670594636)) (node (node (lf 1351817) (lf 828759098391920660) (lf 1351817) (lf 1351817)) (lf 2023623) (lf 136351656796214) (lf 138001058430984)))) (node (node (node (node (lf 1597575) (lf 114358605185036) (lf 1597575) (lf 1597575)) (node (lf 95119232770189) (lf 7231916392896497319958) (lf 95119232770189) (lf 95119232770189)) (lf 122610245001371) (lf 136353133191244)) (node (node (lf 1695879) (lf 1130517867088445482) (lf 1695879) (lf 1695879)) (node (lf 12953526453) (lf 936849888703545382) (lf 12953526453) (lf 12953526453)) (lf 199018987479082) (lf 8265042150715703230492)) (node (node (lf 10805780631) (lf 7231817306008113594376) (lf 10805780631) (lf 10805780631)) (lf 117111747289221) (lf 1157561459784024256) (lf 1035940071326974010)) (node (node (lf 8264866511433774596240) (lf 7305631306099873546252) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 14966989007) (lf 3457387) (lf 1035947769519194202))) (node (node (node (lf 2483200005) (lf 1130500273559961622) (lf 2483200005) (lf 2483200005)) (node (lf 516135) (lf 7231844337501482516506) (lf 516135) (lf 516135)) (lf 193520556818464) (lf 16644137066)) (node (node (lf 1812127763) (lf 138003608961118) (lf 1812127763) (lf 1812127763)) (node (lf 69823350956091) (lf 891813893100847152) (lf 69823350956091) (lf 69823350956091)) (lf 16040902862) (lf 1117004869317263404)) (node (node (lf 711654513434574986) (lf 7010510420318724866056) (lf 711654513434574986) (lf 711654513434574986)) (lf 15503777987) (lf 3260685) (lf 16644030522)) (node (node (lf 15369281699) (lf 8191237151226128269324) (lf 15369281699) (lf 15369281699)) (lf 123709085573325) (lf 3473791) (lf 136354877751398))) (node (node (node (lf 145137145552900) (lf 1130494776672829472) (lf 145137145552900) (lf 145137145552900)) (node (lf 12282405043) (lf 1071957877122252832) (lf 12282405043) (lf 12282405043)) (lf 15906676963) (lf 819738703521300504)) (node (node (lf 99516339658901) (lf 1130534361910591562) (lf 99516339658901) (lf 99516339658901)) (node (lf 106115691389089) (lf 936856486981271620) (lf 106115691389089) (lf 106115691389089)) (lf 141303419117745) (lf 119860995981402)) (node (node (lf 86321998758028) (lf 855785093397463048) (lf 86321998758028) (lf 86321998758028)) (lf 1486237360156401730) (lf 3211553) (lf 1117015866312753224)) (node (node (lf 1035927981061849222) (lf 7010483405318030360596) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 14698569923) (lf 83572212875288) (lf 1130480481410842632))) (node (node (node (lf 112710479126669) (lf 1130496976098770982) (lf 112710479126669) (lf 112710479126669)) (node (lf 105015777091751) (lf 7674728330355460833316) (lf 105015777091751) (lf 105015777091751)) (lf 16711999717) (lf 1026943870544117784)) (node (node (lf 152835740336151) (lf 828743704423596040) (lf 152835740336151) (lf 152835740336151)) (node (lf 13356277955) (lf 8191246189211708604484) (lf 13356277955) (lf 13356277955)) (lf 2105593) (lf 8043645207327418089526)) (node (node (lf 53330676293661) (lf 7674737322161552801800) (lf 53330676293661) (lf 53330676293661)) (lf 130306155323595) (lf 3260743) (lf 1117024662674341964)) (node (node (lf 1515657) (lf 855785094202769428) (lf 1515657) (lf 1515657)) (lf 1108007568218308758) (lf 123154631229498) (lf 108860778528776))))) (node (node (node (node (node (lf 286739) (lf 1130525561388253192) (lf 286739) (lf 286739)) (node (lf 7181131819) (lf 8191237155624174780436) (lf 7181131819) (lf 7181131819)) (lf 1843401) (lf 9329164346)) (node (node (lf 7526974222789667537028) (lf 1130512369261789222) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 9076653869361651925142) (lf 6494019617145101828134) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1892553) (lf 1116987276057215004)) (node (node (lf 12282224791) (lf 6124994647185017716744) (lf 12282224791) (lf 12282224791)) (lf 14161600707) (lf 2056429) (lf 1008922876978135094)) (node (node (lf 106113677910173) (lf 7010429357724455305228) (lf 106113677910173) (lf 106113677910173)) (lf 130306155323589) (lf 3342667) (lf 16644866260))) (node (node (node (lf 1597587) (lf 1130494775867523092) (lf 1597587) (lf 1597587)) (node (lf 1062946280693907620) (lf 891813891356016662) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 1826911) (lf 131955623518320)) (node (node (lf 11879456909) (lf 1130511270421233712) (lf 11879456909) (lf 11879456909)) (node (lf 12953526425) (lf 7674755353052736733222) (lf 12953526425) (lf 12953526425)) (lf 15906676909) (lf 136351522848812)) (node (node (lf 10268876937) (lf 6493974564656153624584) (lf 10268876937) (lf 10268876937)) (lf 8412634141899923931268) (lf 3252619) (lf 119855223881786)) (node (node (lf 2617548835) (lf 828755799320117260) (lf 2617548835) (lf 2617548835)) (lf 14966972615) (lf 3482023) (lf 136354744500320))) (node (node (node (lf 13221568645) (lf 1130494776270176282) (lf 13221568645) (lf 13221568645)) (node (lf 7583834161) (lf 855785094605422618) (lf 7583834161) (lf 7583834161)) (lf 17248821457) (lf 7379400274593406222360)) (node (node (lf 10403111059) (lf 1130514569895690302) (lf 10403111059) (lf 10403111059)) (node (lf 105565935550622) (lf 7453376415266868084784) (lf 105565935550622) (lf 105565935550622)) (lf 202317723467824) (lf 1035922479409578028)) (node (node (lf 18143888236565) (lf 8191102041038283653128) (lf 18143888236565) (lf 18143888236565)) (lf 40136939708425) (lf 3162391) (lf 136354744238144)) (node (node (lf 12148056197) (lf 828744804740546580) (lf 12148056197) (lf 12148056197)) (lf 8265082710607389065360) (lf 83572212318232) (lf 136355549003888))) (node (node (node (lf 7379382255801213173892) (lf 107762877497376) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 819754100241744018) (lf 8191237162221244547104) (lf 819754100241744018) (lf 819754100241744018)) (lf 1062975421309026468) (lf 83569997725720)) (node (node (lf 99516339626117) (lf 5903588682303826657288) (lf 99516339626117) (lf 99516339626117)) (node (lf 141300197695649) (lf 1071965575314260038) (lf 141300197695649) (lf 141300197695649)) (lf 2056419) (lf 16644866228)) (node (node (lf 14966595743) (lf 999900281473581064) (lf 14966595743) (lf 14966595743)) (lf 120410416439491) (lf 3309863) (lf 1035937872572366920)) (node (node (lf 11879637129) (lf 6493992585651732906004) (lf 11879637129) (lf 11879637129)) (lf 117112082825364) (lf 14228553863) (lf 87970057289736)))) (node (node (node (node (lf 1138821) (lf 1130493675819008012) (lf 1138821) (lf 1138821)) (node (lf 1417261) (lf 7231844335302459260950) (lf 1417261) (lf 1417261)) (lf 1646745) (lf 116561655423048)) (node (node (lf 1187979) (lf 1130534359494672422) (lf 1187979) (lf 1187979)) (node (lf 106115288719541) (lf 7305703377987562766374) (lf 106115288719541) (lf 106115288719541)) (lf 1876169) (lf 819740902544556060)) (node (node (lf 13745439023113) (lf 7674521149379438624776) (lf 13745439023113) (lf 13745439023113)) (lf 8338874188302428700867) (lf 210015244632126) (lf 136351656689718)) (node (node (lf 106113677893785) (lf 7305586270103599759372) (lf 106113677893785) (lf 106113677893785)) (lf 1062963875027697860) (lf 3342673) (lf 16644735102))) (node (node (node (lf 872488965) (lf 1130507970007253012) (lf 872488965) (lf 872488965)) (node (lf 401451) (lf 7305793441184017317910) (lf 401451) (lf 401451)) (lf 15101321375) (lf 1035947770391609434)) (node (node (lf 14026940553) (lf 1130525564072607792) (lf 14026940553) (lf 14026940553)) (node (lf 34638576050203) (lf 891813892698193962) (lf 34638576050203) (lf 34638576050203)) (lf 69826572574827) (lf 819749698637578284)) (node (node (lf 6789122479188201341064) (lf 7453205256490795139080) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 179225227747394) (lf 3178761) (lf 15301853242)) (node (node (lf 11476983971) (lf 882806691430170636) (lf 11476983971) (lf 11476983971)) (lf 53331750395977) (lf 3449251) (lf 1117024664016519264))) (node (node (node (lf 11074183301) (lf 138001058578458) (lf 11074183301) (lf 11074183301)) (node (lf 11879686289) (lf 7305658338692754096160) (lf 11879686289) (lf 11879686289)) (lf 1153045214564843680) (lf 774702702684110872)) (node (node (lf 10182728842672787832836) (lf 1130534361105285182) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12819284126) (lf 891817192172601406) (lf 12819284126) (lf 12819284126)) (lf 16175194289) (lf 100067638591542)) (node (node (lf 88521223397525) (lf 7010555456314998652936) (lf 88521223397525) (lf 88521223397525)) (lf 1646789) (lf 3293463) (lf 136352327778368)) (node (node (lf 125906229502117) (lf 7010456383720266088468) (lf 125906229502117) (lf 125906229502117)) (lf 1745107) (lf 1008889888475185176) (lf 16845684774))) (node (node (node (lf 1663115) (lf 1130534359092019232) (lf 1663115) (lf 1663115)) (node (lf 101167217918116) (lf 8191291205416773091360) (lf 101167217918116) (lf 101167217918116)) (lf 16040911047) (lf 1116998270905221144)) (node (node (lf 6641530511650192507012) (lf 7231754255613330292744) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1153027620231119008) (lf 1071971072872398928) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 1859763) (lf 16644472958)) (node (node (lf 12819095703) (lf 7674701293364533772296) (lf 12819095703) (lf 12819095703)) (lf 981897982089117834) (lf 3350935) (lf 109959619362888)) (node (node (lf 1450149) (lf 7305658332095684329492) (lf 1450149) (lf 1450149)) (lf 1827015) (lf 1008906381149601846) (lf 1130496974085505032)))) (node (node (node (node (lf 1138823) (lf 138001058463756) (lf 1138823) (lf 1138823)) (node (lf 26941055082509) (lf 7231871356900223533078) (lf 26941055082509) (lf 26941055082509)) (lf 1794139) (lf 136352864723016)) (node (node (lf 1302667) (lf 1130507971483648042) (lf 1302667) (lf 1302667)) (node (lf 106115288719513) (lf 882806693175001126) (lf 106115288719513) (lf 106115288719513)) (lf 1117024664420122824) (lf 1026926278626246684)) (node (node (lf 101715094462613) (lf 6125012661583527231496) (lf 101715094462613) (lf 101715094462613)) (lf 125907840311491) (lf 17248952545) (lf 105560230330426)) (node (node (lf 123708011454617) (lf 7674539165976971395084) (lf 123708011454617) (lf 123708011454617)) (lf 1062963875027648652) (lf 3490145) (lf 136354744451162))) (node (node (node (lf 1409392645) (lf 1130491477466808342) (lf 1409392645) (lf 1409392645)) (node (lf 352295) (lf 8191246163922941165590) (lf 352295) (lf 352295)) (lf 1843297) (lf 136354475335776)) (node (node (lf 1204243) (lf 138002266783818) (lf 1204243) (lf 1204243)) (node (lf 1564735) (lf 8781505956480817807402) (lf 1564735) (lf 1564735)) (lf 131957436235982) (lf 864785693569187884)) (node (node (lf 1270064574820999186) (lf 6272640657369000624136) (lf 1270064574820999186) (lf 1270064574820999186)) (lf 13490512067) (lf 3178765) (lf 131948912394298)) (node (node (lf 160531180961796) (lf 1071957875780075532) (lf 160531180961796) (lf 160531180961796)) (lf 1513271052884082760) (lf 3359103) (lf 16644866154))) (node (node (node (lf 1368199) (lf 1130514567479771162) (lf 1368199) (lf 1368199)) (node (lf 16174817457) (lf 891813892027105312) (lf 16174817457) (lf 16174817457)) (lf 15504007363) (lf 136351522684952)) (node (node (lf 99516339626131) (lf 1130517868967493702) (lf 99516339626131) (lf 99516339626131)) (node (lf 175926223028256) (lf 1071961177267748926) (lf 175926223028256) (lf 175926223028256)) (lf 17248952529) (lf 125357748813896)) (node (node (lf 720662262378037388) (lf 7674638242969750470664) (lf 720662262378037388) (lf 720662262378037388)) (lf 1646729) (lf 3244315) (lf 1080980472224153672)) (node (node (lf 6912663591) (lf 6125039689778361270292) (lf 6912663591) (lf 6912663591)) (lf 1794259) (lf 1080947482513244184) (lf 16845946950))) (node (node (node (lf 1207006483456303108) (lf 138001058660388) (lf 1207006483456303108) (lf 1207006483456303108)) (node (lf 1499191) (lf 936849888569327652) (lf 1499191) (lf 1499191)) (lf 131407143297191) (lf 1026932875427676184)) (node (node (lf 1237015) (lf 5903624711100845686792) (lf 1237015) (lf 1237015)) (node (lf 4765294659) (lf 7674737351848366751806) (lf 4765294659) (lf 4765294659)) (lf 2023655) (lf 100062672142390)) (node (node (lf 1318945) (lf 7674728314962298044424) (lf 1318945) (lf 1318945)) (lf 42336231399437) (lf 3162439) (lf 1117015866581188684)) (node (node (lf 12416589961) (lf 7305703368091958116372) (lf 12416589961) (lf 12416589961)) (lf 1630359) (lf 100064887291958) (lf 1130507969201946632)))) (node (node (node (node (lf 1204363) (lf 1130534357749841932) (lf 1204363) (lf 1204363)) (node (lf 97318390243469) (lf 7305703369191469744150) (lf 97318390243469) (lf 97318390243469)) (lf 1126021967331868874) (lf 123159530496096)) (node (node (lf 1695903) (lf 1130525563669954602) (lf 1695903) (lf 1695903)) (node (lf 106115288703129) (lf 1071957877524906022) (lf 106115288703129) (lf 106115288703129)) (lf 16175177957) (lf 1026943870812553244)) (node (node (lf 10268893321) (lf 7674539163777948139528) (lf 10268893321) (lf 10268893321)) (lf 125907840311429) (lf 3162371) (lf 112157300195386)) (node (node (lf 8265006124671624773784) (lf 7674566187574735667212) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 16040730831) (lf 3285391) (lf 1080983764853407834))) (node (node (node (lf 4630683653) (lf 1130507970141470742) (lf 4630683653) (lf 4630683653)) (node (lf 909351) (lf 7305631313796454940698) (lf 909351) (lf 909351)) (lf 193520556703776) (lf 9329164394)) (node (node (lf 10134659219) (lf 15973417070) (lf 10134659219) (lf 10134659219)) (node (lf 4362592311) (lf 936849889374634032) (lf 4362592311) (lf 4362592311)) (lf 1974385) (lf 125358554054700)) (node (node (lf 981871590655615114) (lf 7231871349203642138632) (lf 981871590655615114) (lf 981871590655615114)) (lf 15503843527) (lf 3326221) (lf 900825487046672448)) (node (node (lf 125906229436579) (lf 7453376395475658784780) (lf 125906229436579) (lf 125906229436579)) (lf 132506252353741) (lf 3539327) (lf 1117024664419172454))) (node (node (node (lf 1188989885655097348) (lf 1130496975696117792) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 12148170915) (lf 7674701306558673305632) (lf 12148170915) (lf 12148170915)) (lf 15369789637) (lf 864774695634288664)) (node (node (lf 117108525703317) (lf 1130534362313244752) (lf 117108525703317) (lf 117108525703317)) (node (lf 106115691323553) (lf 999906881764573252) (lf 106115691323553) (lf 106115691323553)) (lf 9445818464107209818288) (lf 15302557876)) (node (node (lf 87971467526284) (lf 882806691161735176) (lf 87971467526284) (lf 87971467526284)) (lf 1486246156249423938) (lf 3244321) (lf 125357748207688)) (node (node (lf 11879637157) (lf 7231844334202947633172) (lf 11879637157) (lf 11879637157)) (lf 14698569875) (lf 136349911965724) (lf 81372987424776))) (node (node (node (lf 95118293049477) (lf 1130500274633703462) (lf 95118293049477) (lf 95118293049477)) (node (lf 105015777091735) (lf 8191237164420267802660) (lf 105015777091735) (lf 105015777091735)) (lf 1892581) (lf 8855446045267516456984)) (node (node (lf 152835740327954) (lf 7231790284410349322248) (lf 152835740327954) (lf 152835740327954)) (node (lf 13624713411) (lf 8191291225207982391364) (lf 13624713411) (lf 13624713411)) (lf 17249018041) (lf 1026926280371077174)) (node (node (lf 53330676293657) (lf 7674755336560062316552) (lf 53330676293657) (lf 53330676293657)) (lf 114912724082829) (lf 3342663) (lf 136353133084748)) (node (node (lf 828759099600830600) (lf 891813891221798932) (lf 828759099600830600) (lf 828759099600830600)) (lf 1843413) (lf 9060565050) (lf 1130512367248523272))))) (node (node (node (node (node (lf 548883) (lf 81373255860236) (lf 548883) (lf 548883)) (node (lf 11544125578) (lf 8191246162823429537812) (lf 11544125578) (lf 11544125578)) (lf 2040033) (lf 918839886160166976)) (node (node (lf 7527046280383705464964) (lf 1130514568285077542) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 9076626847213796245654) (lf 828755801064947750) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 16712081637) (lf 136351522717724)) (node (node (lf 6715326495144419672198) (lf 6493929528659879837704) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 15235342531) (lf 2105581) (lf 981884782781349942)) (node (node (lf 123705863954589) (lf 7305577262904345001996) (lf 123705863954589) (lf 123705863954589)) (lf 114912724033677) (lf 3178833) (lf 15302557822))) (node (node (node (lf 1597603) (lf 1130496974890811412) (lf 1597603) (lf 1597603)) (node (lf 1062946280693907596) (lf 936849887629803542) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 69825498701915) (lf 16644735111)) (node (node (lf 14026940557) (lf 1130512369932877872) (lf 14026940557) (lf 14026940557)) (node (lf 16711688377) (lf 7305703380186586021930) (lf 16711688377) (lf 16711688377)) (lf 15906480301) (lf 819749694074175532)) (node (node (lf 12416393365) (lf 828750301493461000) (lf 12416393365) (lf 12416393365)) (lf 8412670170696942895236) (lf 3326211) (lf 125359358738490)) (node (node (lf 11476967587) (lf 7010555458514021908492) (lf 11476967587) (lf 11476967587)) (lf 16040714439) (lf 3506545) (lf 125359358984288))) (node (node (node (lf 10000375941) (lf 93468823470106) (lf 10000375941) (lf 10000375941)) (node (lf 62126769446957) (lf 891813891624452122) (lf 62126769446957) (lf 62126769446957)) (lf 15101206689) (lf 954848893110288408)) (node (node (lf 12013723795) (lf 114361960628286) (lf 12013723795) (lf 12013723795)) (node (lf 12886466742) (lf 7674737344151785357360) (lf 12886466742) (lf 12886466742)) (lf 16175194349) (lf 1080958476085968940)) (node (node (lf 18143888236557) (lf 8781397851398063046664) (lf 18143888236557) (lf 18143888236557)) (lf 44535120453641) (lf 3211543) (lf 125357211500608)) (node (node (lf 15369412773) (lf 7305586274501646270484) (lf 15369412773) (lf 15369412773)) (lf 8855378520966094717072) (lf 918817895927611416) (lf 16845438984))) (node (node (node (lf 1155211) (lf 108862389141536) (lf 1155211) (lf 1155211)) (node (lf 101716973740181) (lf 7674737335355692335136) (lf 101716973740181) (lf 101716973740181)) (lf 1892455) (lf 1080947480969297944)) (node (node (lf 117108525670533) (lf 6124949611188743929864) (lf 117108525670533) (lf 117108525670533)) (node (lf 141300197630113) (lf 936859785516154954) (lf 141300197630113) (lf 141300197630113)) (lf 2056403) (lf 136354878357606)) (node (node (lf 10671579287) (lf 1071957875511640072) (lf 10671579287) (lf 10671579287)) (lf 927853687049044106) (lf 3244337) (lf 8855473093253559795784)) (node (node (lf 1450151) (lf 7305649324896429572116) (lf 1450151) (lf 1450151)) (lf 1827027) (lf 16644472971) (lf 1130491476527284232)))) (node (node (node (node (lf 1204357) (lf 1130494775330652172) (lf 1204357) (lf 1204357)) (node (lf 26941055131685) (lf 7305631311597431685142) (lf 26941055131685) (lf 26941055131685)) (lf 2039961) (lf 116561655455816)) (node (node (lf 1187975) (lf 1130500274902138922) (lf 1187975) (lf 1187975)) (node (lf 12416639157) (lf 7453277330577507614758) (lf 12416639157) (lf 12416639157)) (lf 2040049) (lf 864776894657544220)) (node (node (lf 18143619768329) (lf 8191029983444245594120) (lf 18143619768329) (lf 18143619768329)) (lf 1613893) (lf 210015244501054) (lf 900825483422728250)) (node (node (lf 106113677893777) (lf 7010456379322219577356) (lf 106113677893777) (lf 106113677893777)) (lf 936861435992506508) (lf 3473755) (lf 1008926170412744794))) (node (node (node (lf 1409359877) (lf 108861583835156) (lf 1409359877) (lf 1409359877)) (node (lf 401447) (lf 7674728322658879438870) (lf 401447) (lf 401447)) (lf 14967070927) (lf 119856096428122)) (node (node (lf 11879587985) (lf 1130534360165761072) (lf 11879587985) (lf 11879587985)) (node (lf 172627486793770) (lf 936849888971980842) (lf 172627486793770) (lf 172627486793770)) (lf 69826572574823) (lf 864785690750566444)) (node (node (lf 1269787) (lf 7674566185375712411656) (lf 1269787) (lf 1269787)) (lf 1468229558448218178) (lf 3211529) (lf 126450951569466)) (node (node (lf 12013887651) (lf 891813890684928012) (lf 12013887651) (lf 12013887651)) (lf 62127843418185) (lf 3187075) (lf 1080987064327864416))) (node (node (node (lf 13221666949) (lf 104463939911706) (lf 13221666949) (lf 13221666949)) (node (lf 16174686381) (lf 7010555469509138186272) (lf 16174686381) (lf 16174686381)) (lf 15504023779) (lf 1026915283241369624)) (node (node (lf 10182728842672787832836) (lf 114362363281476) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1581121) (lf 909831590682116158) (lf 1581121) (lf 1581121)) (lf 132507191877809) (lf 136351657132086)) (node (node (lf 88521223397517) (lf 7231916385199915925512) (lf 88521223397517) (lf 88521223397517)) (lf 13490495625) (lf 3326231) (lf 1026932878648901704)) (node (node (lf 125905692565637) (lf 7231817312605183361044) (lf 125905692565637) (lf 125905692565637)) (lf 14698586323) (lf 1008889888743620632) (lf 16845717546))) (node (node (node (lf 1155085) (lf 1130494776941264932) (lf 1155085) (lf 1155085)) (node (lf 101167217918100) (lf 7305658340891777351716) (lf 101167217918100) (lf 101167217918100)) (lf 16040911015) (lf 864774699795087384)) (node (node (lf 7822122132367603810436) (lf 7453115184498247565320) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1153027620231053472) (lf 7305793463174249873470) (lf 1153027620231053472) (lf 1153027620231053472)) (lf 1728691) (lf 900819985864540214)) (node (node (lf 14966579351) (lf 8191210127429340741640) (lf 14966579351) (lf 14966579351)) (lf 1679437) (lf 3506497) (lf 1117024662405906504)) (node (node (lf 12416491657) (lf 7674593213570546450452) (lf 12416491657) (lf 12416491657)) (lf 2023647) (lf 1035927978913873974) (lf 1130500272620437512)))) (node (node (node (node (lf 1204359) (lf 104463000387596) (lf 1204359) (lf 1204359)) (node (lf 97318390292645) (lf 7305658333195195957270) (lf 97318390292645) (lf 97318390292645)) (lf 52232909840411) (lf 116561923891276)) (node (node (lf 1695883) (lf 1130512369530224682) (lf 1695883) (lf 1695883)) (node (lf 12416639129) (lf 891813892429758502) (lf 12416639129) (lf 12416639129)) (lf 61030076604459) (lf 1116998271173656604)) (node (node (lf 10268893333) (lf 6493947543058389352456) (lf 10268893333) (lf 10268893333)) (lf 125908377182403) (lf 17248952513) (lf 136352327270458)) (node (node (lf 123708011454609) (lf 7010483400919983849484) (lf 123708011454609) (lf 123708011454609)) (lf 14027448523) (lf 3514795) (lf 1035947768177016922))) (node (node (node (lf 2483134469) (lf 1130494776001740822) (lf 2483134469) (lf 2483134469)) (node (lf 516139) (lf 8191291199919214952470) (lf 516139) (lf 516139)) (lf 53332689952801) (lf 16644866187)) (node (node (lf 1543675923) (lf 13960151120) (lf 1543675923) (lf 1543675923)) (node (lf 35738356244535) (lf 8781541985277836836906) (lf 35738356244535) (lf 35738356244535)) (lf 16108085454) (lf 1116998272247398444)) (node (node (lf 120407194837147) (lf 6494001586253917896712) (lf 120407194837147) (lf 120407194837147)) (lf 127007083520195) (lf 3195149) (lf 16643866682)) (node (node (lf 11611185315) (lf 7674701295563557027852) (lf 11611185315) (lf 11611185315)) (lf 1513271053890756684) (lf 3383707) (lf 136355549839472))) (node (node (node (lf 1630343) (lf 1130517866014703642) (lf 1630343) (lf 1630343)) (node (lf 132504104607889) (lf 936849888300892192) (lf 132504104607889) (lf 132504104607889)) (lf 15504007331) (lf 819738698957897752)) (node (node (lf 117108525670547) (lf 1130534361642156102) (lf 117108525670547) (lf 117108525670547)) (node (lf 175926222913568) (lf 891820490707484740) (lf 175926222913568) (lf 175926222913568)) (lf 17248952497) (lf 136352865091656)) (node (node (lf 87971467575444) (lf 8191147077034557440008) (lf 87971467575444) (lf 87971467575444)) (lf 1663051) (lf 3326235) (lf 1026940575230410824)) (node (node (lf 1324114369164140578) (lf 6493974571253223391252) (lf 1324114369164140578) (lf 1324114369164140578)) (lf 1728707) (lf 136349643497496) (lf 16845979722))) (node (node (node (lf 1207006484530044932) (lf 1130507971080994852) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 34638307581975) (lf 1071957877390688292) (lf 34638307581975) (lf 34638307581975)) (lf 9076870067985174806694) (lf 8855355973274968883224)) (node (node (lf 1252030384833749010) (lf 6124985639985762959368) (lf 1252030384833749010) (lf 1252030384833749010)) (node (lf 5033730115) (lf 8781541996272953114686) (lf 5033730115) (lf 5033730115)) (lf 16577781943) (lf 136351656132662)) (node (node (lf 35736342732825) (lf 8191237149027105013768) (lf 35736342732825) (lf 35736342732825)) (lf 44535388872717) (lf 3211591) (lf 136354744336460)) (node (node (lf 1515697) (lf 7453277320681902964756) (lf 1515697) (lf 1515697)) (lf 2023575) (lf 109960491499578) (lf 107761266884616)))) (node (node (node (node (lf 1335435) (lf 1130485979774369812) (lf 1335435) (lf 1335435)) (node (lf 130304007577765) (lf 7674638250666331865110) (lf 130304007577765) (lf 130304007577765)) (lf 1126021967331868826) (lf 123159530528864)) (node (node (lf 927828394321723526) (lf 1130534359763107882) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 136902151184565) (lf 7305793449980110340134) (lf 136902151184565) (lf 136902151184565)) (lf 16175177933) (lf 1117015863359963164)) (node (node (lf 12416393367) (lf 8781343808202534502408) (lf 12416393367) (lf 12416393367)) (lf 125908377182341) (lf 3187075) (lf 112158642372666)) (node (node (lf 8265006124671624773776) (lf 7010501415318493364236) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 13893198023) (lf 3375473) (lf 1080983765792981082))) (node (node (node (lf 9463472261) (lf 1130534358420930582) (lf 9463472261) (lf 9463472261)) (node (lf 909375) (lf 7674566195271317061658) (lf 909375) (lf 909375)) (lf 15101321425) (lf 136355549077616)) (node (node (lf 10403094675) (lf 138004682702958) (lf 10403094675) (lf 10403094675)) (node (lf 69823350956087) (lf 7674701315354766327856) (lf 69823350956087) (lf 69823350956087)) (lf 62129856716849) (lf 1026943871886295084)) (node (node (lf 981870491076804746) (lf 7305658325498614562824) (lf 981870491076804746) (lf 981870491076804746)) (lf 8486430125394151096454) (lf 3178773) (lf 981890280339488832)) (node (node (lf 12148121765) (lf 7674755338759085572108) (lf 12148121765) (lf 12148121765)) (lf 123709085556881) (lf 702645114081869848) (lf 136354877915238))) (node (node (node (lf 145140366778372) (lf 1130500274231050272) (lf 145140366778372) (lf 145140366778372)) (node (lf 12148170899) (lf 8781505950983259668512) (lf 12148170899) (lf 12148170899)) (lf 15369789605) (lf 918817891968040984)) (node (node (lf 99516071190661) (lf 1130534363252768862) (lf 99516071190661) (lf 99516071190661)) (node (lf 141300197744801) (lf 1071964475802632260) (lf 141300197744801) (lf 141300197744801)) (lf 2056439) (lf 16644735156)) (node (node (lf 10805829787) (lf 891813890416492552) (lf 10805829787) (lf 10805829787)) (lf 113813212455107) (lf 3277089) (lf 1080989268317175880)) (node (node (lf 12416508069) (lf 7305631310497920057364) (lf 12416508069) (lf 12416508069)) (lf 14295916741) (lf 94567328596012) (lf 1130484879457419272))) (node (node (node (lf 112711552835717) (lf 138001058676774) (lf 112711552835717) (lf 112711552835717)) (node (lf 105015642742935) (lf 7674737337554715590692) (lf 105015642742935) (lf 105015642742935)) (lf 16175128777) (lf 1117015863091527704)) (node (node (lf 10671562903) (lf 7305577260705321746440) (lf 10671562903) (lf 10671562903)) (node (lf 14161584323) (lf 8191291226307494019142) (lf 14161584323) (lf 14161584323)) (lf 2039993) (lf 864791191127326774)) (node (node (lf 1297071879269613592) (lf 8781650052977196253192) (lf 1297071879269613592) (lf 1297071879269613592)) (lf 130305886871749) (lf 3424585) (lf 126459139752038)) (node (node (lf 1400875) (lf 936849887495585812) (lf 1400875) (lf 1400875)) (lf 1745097) (lf 9329000506) (lf 1130514566271811592))))))
set_option maxRecDepth 524288 in
private def p18807 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa940fa8b9910661992121c1ef0532090c59145fd857e1bd2121c73909d2137c59c81f7050a1bd41218bb70e29090e2fe85ff0a021c8c39c85030a0a0bb412a825302be1cd409e881d013e064c394842711760e6c1d0839111720ec438e41ef85321ce427484df03de2eb459c8bbd0486228c39b8bb50e291cde10686cd111e2ce441d88a3177a140c14982ef0dea057c406827703be21f2121cbbd04861c541538736976b0afc5da86f4977f16ac298805a977b2ce439c84e909be140c17582850e2a2eee37a8bb7857e22c25d6c84d10960a642ff820d040e212410781f110851d2625e84b283df08345a18749109221341528b4d173207bc3328841106720cc08787e2975305b41434749841a2d0c0b48b57170e228214cc20d09d2137c14c8b430e922eb459c863d02d22d5c14382c903ce2ea4447821303c221ca5d6c84d0e930a645c381690f950a6614c87d28d9b01a4103463d82d20b3214cc20d0d9a0a64160863d0e92081c42447498c7a083459c8207107209dc41f887a85331b34106874905760a645dd8069040e22423a4c6cd056a2edc59c8bba85332eb414982990e912eee1068b4310912ee60f382828d9b1b345dc81f110992ee6421820f10962c8e0fb884c8d9b0ad428186cd05820adc3a58b2317722ef40af8bba977b140c4068bbb83ee0bba406c1ff05c220744068813042621ca5dcc50305da057c40e8815042621d2591c50316460a9c3e146cd96720ad427484df176e0aec3668bb903be0a2c5d6cbad0dfd2ee659c84e909be140c14286ff164707b417546cd967213a426f8b23050a09b43664b2389d22ee41478b230dfd2ee659c86cd09d2137c5da4bb789d2137c3858285176b07a41454bb390460bc20f7c1f503de212c10788429673059c59c4baf80d214045d74bb180d21404016802f103220b45d7c0bf02a204fa5d6c29305361b325d5c4af0a3d2ea60b48503102620745c382f096af05a459c84e909be140c1208b87059a0b2414382f1103a0784406482381462d5a404c10f021a208c40e8808974f0e7426584b6974b212424b885496232c443f148d987620d6446c4b8f96862e3c07e8b9e97470e9c5d0c46d09752e7e1168b9d845e21ea5b3c3a9086503f61208b710a062cb416782f102c60b3413a81d904fe12cc25e8b9b0492159c2d58549045a2d9c07e4b9b845a20e2596c2c703b22cb25ccc16d04fa0b325bac0a116e92e5e05f8b48966f024404a8b36971f2e5c5c74295859a0a541644b97970e02745cac4bb090212da5c7c24116e120365c7880d10212e4e087805a972300b403a4b8f842a08444384b8d8aba2e2e2d58530971314043ff8b250ff92e0e05a80bb17052dc628f823316e12e1e164829305992e1617e839497072d244224b81813a0b32152c2a5052e0b1a406c20f10190486020812096ff00bc02d4b7d89d2137c0b18b4d050e0b32468c88708d223425bdc5b10a6d2de6024808296ef064c178479b895a1e6a5bac067007e020a399c733095a1cba59fc397167d2dce2d5857896e322fc28f8b6f847a21f25b6c46916d52cfe0338501167d2dae17c833296d3008c1054b3980d22ce245fc51f047222fc5ae8b43107d2d9e05a80bb169221225b2c05b000203da5b1c06d072e027a5b0c5ab0a912d7e11c889096af019c0a98b36968316bc2a248bf80ce06b428f8239107f07a4448451f8a0a2d0428f8067107e22bc45f8225035b06b410548bf915e2d1445f4b4b88ce0cca5a2c2d911b709ec16348af911a147c5a08b57115e086411a889e907f147c5a0821b043a2d2c44f481d829e2d4228fc51f012a207228fcb4116ba141428f889f045208d40ee888c903b2d045ae8b450591154e2d885528a3f20745a08b5d16a621b41068501042e082c43c8023004e00dc5a48859028e01cc29a851f0aa22d7c164809d02e205b41b688df107e236c05d841702692d7e5a08b4516bb14141138b5b84562d6603581a704152d5e117888c96ab16bc2ba4b5382c60b741644b41968222fa5a8c501169f01a409e4b3589d2137c0298055050e2cd25a5c22d115d2d065a1889f169622bc16c82c704f62d025a6c16305b60b225a5cb43045a227a292c5250a9203e25a4c16916612d1e05e81068a8316c42a04b4585b222fa5a1c06b040d2d0611a888c967f0df41b44b3d964a0fea2ccc5b90b66166259cc50116712cee16d82c6967303140a04b37808e020a59ac0990599168e2dd84c30a5314a42d14b33838e2c8a598c501165f01a40a04b2d897602741644b2b80f60e522b7c25b04dd14ae0d5802885ab1654295856f05a9037606e815684af095c04f44c7898e14222dbc023004a11622dac4a306320e321e5c50b098216d42db859e87870f0c04983ca9653003c0128322964f09a406080ec964b01b41cf830306d92c8e14d826c964302440498432963f024c04e819a963b015c27a833e82430144054812100c911c619f846b08e213c258dc097013600a20d5c1a9035613c258cc4ff0256104a1a7c0a900a204a41a78064962f048c2094b15817a03ba0d1c08f0132067a0cec1a301220672589c39b0791161e2ba85af0b0d112e225850896231ffc20b8804961f14642844b0d87ae0f64277826d161707440de80289613129c2844b078b6e16d2582c3d107a600a2581c1ad03b52c061d783b30ee9) (ReplayFast.packedGroup 6 0x9dc42880bb03ae050c23a817e83af09dc07a856280c303d416781d704ea0b1c15c827700c2158e0b98563005a00c440c8877054a08bc39b456383be214405d810f00ba14de29685af0a8a03e20b9c17501ea077c0b983410ac6232429b88c1068a15522b1c3470aab0fb4461453783be214405d810f013a024407c85450b5e14d42ac8537030210d41e2836f070e2e4440c4537812202540a28147105a20640238533870e0212030c1df04ea0b1c13b88510176043c0a18061030211d6292855c80c305d40ef815904ea0b1c13b8851017603d40b9810f013a024421a80f90a8a16bc296806106820fb44618345068e2304464838707890186087806085730b3c0eb8275058e043c0ef8845110202ec15b82bf10fe19a415c8143026704cc29285548573077c4228691028a049c41241d7821e077c15c8003108a1b1c2a285af0a5a075c437821b8062016a0ebc091012a016c015802d101e0a94041887d04362e7a001c1df045e000c42581d71086085c11a884883af043c0ef809d034a14cc11e859110b215940eb4003845e11d408786c70a8a16bc2968003102600b402d4003821e1b1c2a5859d0ac615142d7852d013a08d402d823d000600c429b81d783ae153623384ba8a6f227c10b887885730ae40ba81df02b211d608784750d8e15142d7852d0a9616742b1810f013a016c1178235047a000c018872f03ae086423384bb113d11d60ef822f046a212c10c8848857305d40ef81590286043c04e80950a02211405d86c70a8a15242d785ab0a5a155409981350572221c5928369167e0e04442888911060d1c019805c8573105c4458171057222020efc0950a0205a40af854d1066077c23a888110b620d441f887b0d9a082c1068023027e050c29b82d110fa207c10c859d101e14ec0394537821e20d40bf86650abe1c542ce88250a762ebc039880e88eb1c2c0b58169167214dc44a870b013a137c273823f08ea227a438c237045a228a29bc16b02d22ce404e84df09ce08dc11c88cd08eb12ec23a83fa857b11d425d41df906615340af8169012a14040ef888110b6043c41a883f10f61b34105820d004604fc0a182bd0b6214dc039880f10c70864420c23110f90af62ad82bd02fd20fe2a68169107b08dc4404835805a00bc4078baf1049077e419815f02d220d42ba85af0a5a077c018883d1726218a41ec1df006220d42ba85af0a5a1c2c419815f046e2e4c42e4837847e227a0efc169107e077c41e8836907f1c2c0b4889103c220f611b8876906f1c2c44881df10e120d60b48275106a20dc3858237107d20de04e8099012a14044628b2506da230c01382f31696076a41ac70b025e03f40b48835092e08fc44a48358e1605a404e883509761c2c2338b6b08ea230c11b8896906b233411b889e906715340b48b39106e20f438582371071203604e874b88de12ea2a6c1691672203411d874a8a6714cc2a68b648e971d2c0b4815f1762218c087805b0e0f14b42d7854501f51bc6280870705761bc240fc54b021e03ea3a5c74b02d22ce4406c23b10792026088805a8e97057c0b480950a0209dc5d88863021e016c29785b10a6e08bc11a88a3112a1b3410c820b041a20640118073028604fa39cc0b701f11cde451827710751cd65b085548e5f21cc5ac888e84fb09f41214217834e085a394c56d0af908660338219040d1c8e26684b68e2b02e405b8845167220da385c06b0359085e035821704111bfe5c6817e8deb01cc02e86c9971614e2363c0bb01ed1b160b482c88d6b2cc405f815c8d632ce427484df025a2e5c14245b38b7215a62d985688ccb05fc07b8b610ab904f60348501027a2cc405f815d00de2ce4404881f022220d22ffc56d0a790a9603380a5043a2de208dc11b07f50a6626784b684870b6416341ef90a22ce441e40fd83de090c07e82990f960a94451822d112a06b411788808bfb0ea42f0c3a707f50a9659c85030a0a0a942fe85e10bfe0bac177815f103a07c411545fd853213a426f850505160a140d681df0526089435842a5853213a426f8505059e1ac4152828b050a06b433242a5859e0a942fe87388d631ac436482bb0d6917fe15287148bc317fc35842998a0a01ac03382270bc103f612181ef0532212c07e822f108903f65c78b5d00ce14140d680fd0ccb077c112429989d2137c0348b390c7a05a45a48b8700460a1c10580fd1141090e0f784e909be090c14c8665167218f40b48b8705920a1c125825503b21b1c2598bab0d8919960f782430cca0b1c355c2d910991996332824b168621240f38235108919960f7824309d2137c164816d0cca07dc14346658592025459681ad0a3e08e44244299848613a426f86c904960b1c164816d03ee079c1434243848613a426f829910a2199412582a503ee2ee2332c29910a2090c27484df0d920aec16086b50d560a4c5dc45ff8d920b0435542a5854a0adc160874a854b1c2c15d86fe853307dc59c824309d2137c142829904961b2415286aa853313a426f828504860a6437f874b054b0b04458429989d2137c142824311620aec15b870a848713a426f87390d62092c38a824316462ce40fb82851775090e1648169054907be27484df05321ce40f782430bfe2ce431e8169170e0b24143825503b21cd439784b3175517fe12181ef05320a964268b531082)) (q (ReplayFast.packedGroup 6 0x3d400182c905b22cd4030850109ca137c19587230a3e11dc23488b90c5a02cc04f4563874a03d400182c916a60184280850307561c7c226856310b6222c21b87930f1e18ac36684b70f2212b428f456380060b2415a823d0e6e095425b43a5874a03d428f800305920b6411e887e874b000c07a82c905b20e7445c80f5074e000c16482d9116603d400182c905b221fc07a83a300060b2416c82350ac622d417c832f00060b2416c80610aee16c42c0835b06e6224410c881481eb1f4c1d2802b01ea0e7411d88888b2315dc2bec5b10b010da6036836881eb0e943e980f500560e9c11d888481eb03d41d2c723005503d607a8881005601841d188c505f20e94197856388ce133425943a58aee16c42c0835b06e608d440c8219112903d601583a3012e0d1c11b823b0b2221ec17c8219040e0cb4407820d0afa0dcc2ff86fa80c31c441d280610ac603d43a587370e1615561f68239112d03d6030800301ea15545b8871f89d2137c16482cd05b20fc414340f58ac60e9439184bb08da03d438ac22f110915562b180610e2215522b1c0610a02000c1d284330e22158c38f87150e9622fc39247158ac61c4438a871f0ac60e9425b84cb111208bc4554725887e232238fc5630a02018400183a5086610d438883470e3e1c2c1988737117e08e444a471f8ac614040308003074a10cc21a87110e2a0d1c198456383ce158a38ec70b0a021f3c2194331896e12ec25e84670661161e280836d80da0db21dccb35013d0cc619885870771158e38883a50e461cdc11e873e874b1c4403083a50752158c4618b7100061c4403083a50f92158e388806107520e6c2b188c916e2000c38880610736158c46482c905b222e238dc2f90659158e388806107521cdc11c806107521c442b1871b0e1622fc44a471b80c20ea42b187110e2b1cdc2bcc23316dd158e38885790e16158c44a45798e2201841d4873707420e941cd80970006139426f84770af21c6c38a87d904321c9238ac50500de0dcc1c887148e37226446888c5040e1ccc16482510e611c5638e871f09621c6a2bcc711000604c438a85790fb2086444a82c905b222423ecc71100c20ea439b823d101d1c56388806107521cdc1d0823d110d15e601682f906e601d429c85ab0af21c52388c237047e1c4238ac34706591c460308715113e01ac0d687108e2b0ea43a587150faf08c411d887c8f9f10fc44d471587521c8a363c23911bd01863ec86c700c21c5411c87368f93230c16482d911651cfe00188810e7e0b22378c06d0a021bc238ac23700c11bc61cb80b30de20db2030c50100c22c9400184df09ce1c543e4870b112a1f36166827f07f51f2636387150e6e000c0158233047a0b2443e873f85b221fa39bc51f11991c9611e887a8e2b1c5438587ce8e2b1b1c388c2b500551bee01680768d8f1b1c3ec432f85f20d1c19746c78d8e2e52366c25705b22cd2363c6c7082e137c27383a707461b341fd46c7846e105c28085910d8e01b41d1801b06d91bc600d809e8d9b23145cc88b48d8f2e9c20b80030a0214142c8806d07460da41b6802705fa0e54118809f041602944474591913201ac0d6823b110d133e25b82bd114e133c46a456589b20f222b1cb451121157e38588908a4716ac29145598572225411c88cc8a930f8c08b84128a77043407c4243821e03e2001c00303ce090a299c0fd174a216215cc237106d0ab6212832b0517137c27383fa8487090c00181e91141090e001880d00061c2c45f817283bf0c5423241d7821e19920b9c871026708c444a40f588da229a001c09d01ea12dc001816d012a05cc11d822f046a225409988a282e7027407a84b7000605b404a8881046e08c443d887d0267093c10340f5800605b4015c0f5047a00aa07ac88d04762332030c4170fad000e3e481330fa6018400180f5013a2df41178235047a217c42e886d1686093c25b41338476018600180f503be140427484df09ce211442d8b7d02ca0a2c440888b00c204cc28086f1056e0afc39240618006216c0b2888b01ea2df444084e909be0a2c0ef8845013a02542808061111a12dc0b9887b0416081c013836d110e105c0eb82511081075e28086fb0e7e0b04388417381ea000c42d8b7d107904ce20b8b3d110d0186001885b01ea2df4015c23f1101000e0308133000600ac0b98275048621fa0b9c02b00c204cc001817111162e0c0ef8845021e027436386650a8a051c2d7880f0ab208640c1887b086e08e44448299111900ae0998171013a2dc425d80f509be139c23683fa8007043c001855d0b5614c42a4805b021e000407c400382e605c4087818302fe050c00185450b5e14b402d802b005a00cc11788ad086e024404a8813114a14cc4554003821e05fc0a182ad0a06000c13a82c702ea05cc17881df03ae210c07c80b5016e2084026826b024e03b2156c173021e077c10d852d0b5e15140eb822f1095075e05d80f882e7000c13a810f03be090c42680bb02e621d429b821a82e7085c11a88908267018408781df03ae04cc11782ad10a2228c05d86c70cca15140a181470b5e05cc40c852d00ba0a940188876855b08ec099c8810266203c431823710f5075e03081d70f9904ce0ef884500c2043c04a814702fe04cc2af82ad0b3a21ec29d8207041a00b40394133817604ca0ebc1df021e) (ReplayFast.packedGroup 6 0x41a032c05100c9021603380848107019c041408980ce022209dc069027504fe034813e806f0d5c01b42b980062e22156c045069d0a1602a8b0284fb000c402427b8006200a13ac0030ffd092600187fc8473000c3fc423780061fba10cc0030fd9085e00187ea840f000c3f3420580061f82100c0030fbd07d600187da83df000c3f141e380061fd20ebc4a30a1106b637f805a822705840298113168d069e253822482e710cc1ea8422806f00ac27484df006e2ce410341338ada161201bc1f900c204cc01582d9059205c45a98173042e08645a1820d03ea000c3f187e716221fa43ed80bb006e051c03981350a6a16bc2a8417383ea000c3f582350fd904ce015827d000607d43f0402b82e622c4015813300561f5a0b9c1fb00b1050605b810b01ed00ae001802b03c607943f9406180061fca015c00300c200aa09ec161013d01860fc806081fb02cc1cc809e816b0024291853880c3000c11d87ea80bb1a2415f868e80b3000c3e3402b83f21fd2001c02b00b207bc0018237117d000e015805903de000c166827f04ea0b24167870b00da14045a9828516a205040eb8143016a0e8c363805c80b300ac0f78003059a09fc13d82c90e16140c0d3806916a22e5c0a18059117e0bc440e818f16ba05cc09e806116ae2e3a030c06101fa20a44478813049222ac017810d04020d1c37a413d973620ea02cc501034e01a40018141016a2d440a1802b172e0b3413a82c9059e018407e80590a062d4c0eb813d0d6201740ae8239040a080428f86610c9a06b41d4808104a2113432f866711b2198a0d3c02b00060b2403080fd034e212411682050402212c15684b70d9a09442ef42ad89be139c2fe42078d8a18f416c828683df00ac001850109d2137c16482cd059e09d40f7806916722d440a08b7d050e050c01180b505b2082c103805c83df00ac00182c900c2211411786ab109500ae015806103de214428080690006050405f882d021a2dfc29685af0a8a02d407c41338e1604ca11bc3a30e9500ae11b802b0e160ae2142c0610f9500ae01587d6846f08dc5ca413390e204ca11bc02b075208dc59c84df09ce178211bc0610462212a0ebc50105ad069e030853280bb20e40eb885c8057079c0158061000614040d681a710a223240348b510282005c05f82ad00c207bc428850100d2000c0a080bf105a04345d883a3074e231446182f900b9069e39181ad00c2137c27383a9074e069c142832f10ad069e1d38097046e069a142c06107520e9c1d184df09ce0a1442a832f96720fea142c3310e16026c04b80030a020e9459c8141004602d405f828508ce0cbc2bd82370b3a20e4413854b0a750a1627484df03b6078c14243a586621c2c030823710910cc604b80030a020cc40a08023041608dc11d887a8663018411d884485af01a45a88141002e02fc156c2ad013d0af6086805a855b0294057815c80bb0d1c196805c85332d5429641ad873a0a620d3c06100061404429889716d205020b9c39d169a0ee207ac5a90ae615c416b406181ea05cc5b881a7045a069c0308ba7113601ac0d6822f111105ce0d380f5057a1c2c0b941ff86de0f1a030c0f500c22dc4030833100560186030800303fe0b34156874b04f617fa156c0f504920ab41178ba111090ab61d3871484932e8c45341ff80c20af43a583a70fa9069e07a87d080c30eac07a80610a02139426f85030a0a0cac0d384dd055a22fc457847703fe092443e84690f361e5a156c1a7055a0cc63858558855b069c01541ff897e09220d3c1a7068e018428084b7097611fc23c8756834f03d40d3870b03fe22fc2ac41ff8752069c195800309be139c3e680f510e2069c38582ac834f03d40d381fe849314043cf879d09621e620ffc02b0af222ba0d3c0f5034e07fc103cb9f046a21f20d3c003057a0b2416783a3012e0d1c07a83310416081c0d3820d074a08bc443886f0062017c29685310b5e16ac2ba8567065e09242338748874b03d4454872f05f200c402f832d8a5a16bc2ba832c86632e7444742bd81ea0af4440822f11450af607a87d6855b03d4099c133111d03d615e80f50e1601541208003055a0e945a982c9059a0b3c13a827f0662133c28f82390006226c42e88390166043c05d809f0cca019c0a388108663155411c833111ba0e6446b455591360e6444b4331873a0e9c46a42ad857a03d43858003074a0b345a2827f0ac6160428f82ad0aee08e438e42bd8c5a03d438583a506620af43a5851f0aaa08e444e42bd86620e9407a800305922d145a982b50c5a0eac38580610a02140c2128b5f089a1cdc15e84b710d21b3421b862a86630e9407a862d0abe18bc19886c78472147a198cb45066222ea317c3a5065603d400182cd04fe137c273842507f50cc61a380030a0210cc21a83308c5b03d438583a5168a158c2ff8b5f0a3d17fe1d388b28ac70e942b1851f0472157e07a8b450abd15de363889c8ac7139c1d280f500060b3413f84df06560ea41fd43a5874a158c11b88b08ac703d43858891074b078c07ac0f500060b2416c8b3500c214041d285630aee222405986f10532027c443851f00d618bc24b887a8aef03d403083a50ac617fc28f800305920b6459a85010aee22cc45c8b25016622d404f806b0c5e125c44845ff80060b2416c8581853222e22bbc563074a))) (q (q (ReplayFast.packedGroup 6 0x1832066c0cd00e91e4e24f8366899b08f41178967099a252a2f8c5d112bd17b62f885ec8c4b01444ae461d80ae18741a383491401187602b805111fe0d0c47e460d80a601443c942a78802187424982a70c1a0ecc24786248be30ecc2f845d1868e0d2456b447b8036002c23083268817129428442a788f6102c15385d08f271e443c988fb00a601443cbc10b12111e4e029879100a2249a3c8c791021e04444e2479193b2043450545f3921a042c48042a78136026421982a709fe140404d808f0b261c52153c09b013210cc28084010212023c02b801b0016068428985090ba60a9c24583270be62b8456d83450c1917ce02889628bb3043451345d5821e29622e9c09b011e17ca2e8c05104fa102c27f8aeb0b7b023c04d85938a860f2223fc05300a2243c13b896e88f711ec20785cd0bb210e42c98b070a1612bc24785d488f7103c2e9847b0ba10b4e169847f0b791e3e087811113911d2e02b805300a228944af810f14a91d2625281cd0b6316c4136471580a601445138963021e295a2c5c09b011e1c5229ac5350b151cfe01f80a100c91cde58d82d68e6b0e9c16b4733812612ea398c3d7061613c2391c0c100220974076436186c210ba238c0bb028a042c2384187830e1132378c07902b118c61e6862989f213c2148c2910add163e1ea82d90bfa0fea20cc58f0831187e0ac8157008e021a30bc25f01b209c220cc4270831183e2538081044d180656f8967068a2b922fbc939152a0d1454b45eb950e2a6424b8a9c8bbf177c15445e780ce01ac25281cd0451177e033806b049617760df8222893706fc13942a98552180c1548115080e123c2ef86010bf6025c04684930bee0f241d9806700d626cc557821104262af40f68a748553126c203849b036217ac08a8097012a01ac2f185dd0bce0aa432082cd0c8612dc378863a8bcf186c03885e7040618ea2f3c06700d6269224dc60f0c2e18ec08c86310bc6019c0348203093604c42ee85e701d2056a30bc6290c1f100430f8115081610041a88097011a0f143078617075a22da38ac4cb0791121e24181da86a301b4033848706a20d341c74487812e02340368067004200342438327071e0e4c2f9c4d10791121e04b808d00da019c25184870e4917ae2f984010bd506560ca82f08dff2c1c28646f1858218ba305c48103b517d624e8508822b0a9c08a42a9893e0aa20d8c06700d206c2107c213041e269a2b5c99f042229c2154c06d00ce0ef41c841b18326056208cc06d00d20f3c19741158536179a071c0e3012a1c8c2b582cd003a02540838115081e177403380690de2291408981b0822b0aa408a85dc81c715ac391801d012a041c162840f0bba019c0348817109e18a42f3814901c620aa08ac119022a1bfa2b5c715003a0254083840f0be9126e0358069108d108625082268567080c159849b084215aa2fac5f30582190a2f4c60b0bea0aec2f4472f889e13c2378c06700d21bc237fc06700d21bd637f86f513b605244cb460b856e0b0430546ff8dfe28e2392c3c907211c8e03380690e3e044c0ad471f80ce01a40ac471d80ce01a40ad4715803a0254083840f0c051c460a5814513291bfe4e6814b131d1bd60a28147130917e621385f88de329144d5814913f506c64d5814714a106be0d781b109e11b360d283a48d9306441b646c7853a1b1606f82728d6305a409d46ab86fe1422347c0af02ca027a021c04300c91a261198a888ccf2efc29c40738d9201ca054c0a902520192332c45509ee13c2331c093096d17f61cf85fc8cc3272c1f689c68b1f163c21084ad0931197e1fe84050645193605280868c5f080c2568ab48c5b036c137462b837e09b22ffc5130a1102fe05f813a8bfb0c0c16b43298a021422190c32100260ca22f0c0a7010d16c627684648b5f0f3c1f245ad839a09c22d5c31907c916a60e382728b4b1454284459d863211922cdc19305d9165e28b825505e1165628b85088b1b114c22880288b0b0f3c16c419187aa0cfa0c3c191030e027a2c0c0e904e115fe12582ea8af7019c051809e8af3012c042457786d22e141b645758532017a11fc575129a08fc4ac4575846608c44b84573807e0212217c42f07aa0b622b8c167018a04ea2b6c4a70725159e064813a81ef09dc07b4563817e057c0a6813a8ac30c1c18284f085cf0b9c284455f87320b5a2adc25b04d9136e029816d013d05be0b78106827b014c09e44d389b6134c284455989fe104a2aac49f0a1103ce07780f3018209b22a8c18100ea2dec2ad44cf85fe0c9a066c0cd099e14e22a5cb8d030114ee29d80cc8a8b0e641e2454389aa1344284453b968214fa238c0f90e6a04d21fcc3f908e114d65c5805e8a6705b4298c0bd020d149e23183268a470bec193452180b614b45a08242860302c40cd42ff86020bfc2784221809208841c58086851302c41e242818502138c144447180ae11c207ec05701f9147e0018b108a3b16b42bf44cf8b56150a1d2c5af074911fe2b985708847165c2ca44218b4a166a20fc56d0b190ee62d883b8883b16c42b040098a4e00221dcc52100110e9628e800886d70134593408b80ce022a043c067010d0d9e0368366869f01b41b541db80aa076a105c06b041508260358208867f140420f43318a021082197c50108450b66280841c85af015c19f410780a6) (ReplayFast.packedGroup 6 0xa9c00286070b82110421f80030682015c00d800b0a421f7c3ecc5d115b5148630382a7000a170421f844308821f6429083fd00060d0402b8017001603c4077826b0286142423d87dd068e1f6c53c47dd8fb629ea3ecc0030682015c00d800b0fbe29841a38a628b83000c1a080570036002c2e087dd068e1f643f087df87c61f7a3f0cafd088e29923ecc449088a1f623eec0570036002c57d8a6907c60c9c191844903ad17062908057002e002c2e08afb15c60f8c09380f101de09ac0a187db150117062908341068e1f7422283fd0006026c0478017001600643f08add024e03c42a1850904d60f1c1c484a714fa26ec2e0820903ee08541098aa88fc3000c3e947df864e075c19147dd802e002c57e8aeb07c6049c23880ef1506050c3edc54b04351486001834100ae014c00d800b0a420f8c193832309461424224844508821f640878a35068e28da3ecca6d068e29a2290c05700a61f641a38afb145a110c29047d98fb22bf45178443021e298a3ecc43f088e28c40878a64854f001415386348c4712241e446078c0e188a3ebc9ed03ee08bc4fa47d589fe175a3e8c3cd07c9181e3e883410faa181c02882010b79181e1a3860713fd182630489f88fab0d043e88345068e014410083fd0faa282450284450fa51f561fe8051040210fc501847b088214223e9c47b0a111f4602887dc8f8f014402a88f7045e07dc47c4005886a00123c9c05500a224e423c893c800b0d0404d808f000a1e4c3e383c88f27000413e461983ee255213ec051100100160008341000a18643c98345054e11e413e87cd8f9a150c3e7c0550f3d1f3604d808f00aa0f243cfcaa103ee08bc5614793824e026c047805700aa1e7c3c983c915461f2e0fb87c9845e2b1a3c9c12704fa026c04c808f00ae1f1c57f8a67033618fc0a6879302e51f1e13e85428f3f09f43cf854300ae234a3cfc2a70136023c02b8053079228cc08785d68cc316540d0463f8b2a11fa311c057105d18660028001068209f42de86078c0e182602a822f13dd11fe04c808f08fd181e0fb89f8800b00041a0827d0136023c002859313fd0016000800502460d0413e82a700ae104c1f185ef8b7a149a002c341054e014c00281090e960d1420983e31446043c5294005854e00142eb452795c20af61a28ada800b00041a0805508060af41a2852715362b6c238800514e9149e1a0827d0b7911c600d800b0a4d0af613e80570b7a2b82000c341054e015c02a80510036002c238800112be2a5c2e882bd13fa0f8c20983270212118c2c8ca73000b00c400242bd8002015c238805112be014c512810d016e14dc15e4583845e2aea15ec05100ae257c0178053057a2892066c14b0199107620e8a3d0292266a20ec14b028a264a0dac489064900062c1834908e20eb41d98341054e015c0298001021210740da8479145a14860878a60836b09f41538099011e015c02a801b0016068417282db0a4214240da8325153e08ec57745218a12128c24e8618883b00040848583069211c41d9834104fa0a9c04c808f00ae014c2c8852103420b942f7810d145a104c1ef841c8bdf11c42c1800100a6164429080990212023c0d082e507660d0413e82a700ae187450383e70826107620e85c788c214222c8c111021e1982290c05700a6283c08689de883b09f41538099011e006c00581a105ca0f942848325036b127c31f40018b060d24238834100ae014c00d800b0b22171c2018001064e06d2000c0010692015c02981b58c3a28b4095802f016e1484530400180ae0154029812b0002285c52689ed036700bc05b85208003118c02b805300021984509802f000b069410d852f083a06d2000c0570bde083430380570a5a14bc5a0841d01f2000400280b70366279a2f7c0570bde14b4303c21b16fe279a2f7c05700322d0407c80b7046a08244f845c7854e175a2d5c3cd0b55164615381270bad106e20d84328b07015c23880510ff511c61d98471054e18fa26bc1f7045e253a23cc12707c6104a238c3ad068e160c28b84c909ae0d04283879f08e2164423c85c68b2301540288947046624da23fc12b034111e61ea847f083611e223fc09900ae014c028897f07f611a427c84f5059611fc2f744798036002c2c88403064e11e430384690c45181e028822f12b1164620a82a70132023c02881a10c0e24c449682f916da16441ad46078bae05f430445c786860d1c1d683ab054e0264047805112ba25dc3e4841b08060e340d085c70c0e05f4494447186820d1c1a185830a2e13243cf805500a211c449e823d12f111c620a8099011e1f1c1f1840303421f2c11e805300a2244448f890308e224c23e5c05500a60144482891511ee11c4491479f8136026402a80510866251411e897e8b070d0c1a383ad054e026c04c80510f3e25744bb87c9086601444bb827d079e160c19785090f27026c00d87928b0710540288055127a106c4b982f906b6160c5b98b6d098e25e23e4c0510686014c1a3890b0682104c58c8109024e24a430e80b701f2151c2be87c9082a11c448d841b12e60be41ad47c98136026421947c78036002c24483268f3f0d043cd850904fb026c04c80510a0210cc13e479d8f3a23d4470814711e51e763ce88e50292244a3cec14b028a238a3cdc01b0016127c23083248f33026404781090342)) (q (ReplayFast.packedGroup 6 0x104c1f083fb09ea159409184d700aa014413e8343086e24f44bc84690c65159604d84ba8a7b132428444d780ae0144494892f068624aa091c00300a2001c1718127013200e404781a105c20d0402a84ff024609ac117879308f30d0c4a1426b929e0d0c4aa412380ae01540288479127d00e6001800700ae0144091803904d6132c26b80510a7a111c2a5c22f03ee249229ec34300a207dc117895484d700e4001800700ae01444af895d124e0d0c22389628073048c00180070682015c028826b00c2257c4ae834305ea258c1008039088223aa01cc53d0136023c02880170072133411d83c712b60dbc03a8143028e149e35889188403014402b895f01361ca4199846708d208044b3426b8246000c135805100ae132e0fb8479845e2542220c4450a12141c04d808f071211041e343e780a2085e117821685c7014430e89008517109402b8053051509ae003800300a21fdc001812306860d0404d808f00a200640fb822f04d6255422285430a120f1c2538209042f08d44a44201899612e2091c003000e0d0402b805500a224fc49c893d0686250c222805980a2015410b809b011e00642848543078e07dc253893704120162001c3410136023c02b805500a6000c091820106920b8c54b8a17154616f42238445149a043c2848543078e07c40fb836f0712170454642e380060b8c1f3859107ce0d0400185bc87cf08041a4812300ae1f2c57043df8a96016a171c2e304020d2409180070682026c04780570032149c26883c7094e082411a8aac86f30ff407742e384020d2409183410136023c02b801903ee0b8c26883c7094e08241178235154d0b8e02b87c88533111c2e942018246001c02b805515ae2a7c0fb81d5845e2b02091c00700ae014c1a2834703aa0a6409185270402288a091c123068a001c1718345000e0a6422381d5021e2192171c05500a628540fb822f14350a661a383450006001c1a087cd00060d0402b85ee83ab0d1c1a280070682026c047805700aa07542938a9505320f2426c822f15710a66204823e83ab0d040038345068e07540938409053107560038345068e075402a879f0006150a14cc0030b7a280a0eac0070136023c1a0823f0792075211fc4070bad0806087844714a507561a383450f9d048e1a38345000e233a018c09b011e0f9a003c3410036002c09183230806002c1a0801b02460c94230800709fe014419183e304020f7c0188005084a026c047805700a60ff41fd83c509ea13e411f82ab05c6122425c8299120223e448181d5097e18e214cc055068e27bc11789f8847f0014212805700a60d0400d800b02460c8c1ef83fb09c60f8c192846304e1075602a805111ee11a44814123800a109402b805305160d0400381d5024e0f8c005801b064e13fc23c86210246145400b800b01e208fc14786fa847f07dc04d8051047e11f425c412380620d1c00381d507c6049c1a084ff08f207dc2b2805500a6048c2e4810f1432086e1178a1e824700c40ea83e3000e0d0427f8479024615941a3886a83ab001c3e380070062188c3a581f703aa086c1c38830843701544c0822f130507561b787d703ee01543048379088e07c43ed89e913ae279414c810f0436075438347db805a01543ed810f045e016c4f1852f042a2dec03b47db80aa08bc4ea429993ae27dc4f2810f16d60a6410d47d780a61f5c0fb89c28faf014c02a822f13811d2e311805104020d042de883085c70b8c284462380620d1c3e3800689fb0b942844031800e00c402a80570fad00c61a0800700ae014412483e30c4213f431340078682026c047801b0016001c3038031064e188c38ac05100c2164622285088acb11143104031800e0d041f1803081f7111c2de403180aa27ac04d808f045e0ff42b289f2800f015c028800707c623ec4fe834713fd001e02880610682015402985910e9627fc4b18a27153611c40918a750e2a295c018805b0a5a2d545a080fb0486001c0ea83328e9716441a380510fe1164602880610682015c4fe8ae10b22048e0918621089213ec209459180a2015c4af874b0b211f6627787d389c60fea37dc0990a320b2a333cb4d0055181e04d808f070a1e6c1e345c180ae015453789a30062085433386fa836b023c1a0809b078e006c00581b48883002c2f082a789421422135c0510b8208da02cc05500a208bc1168934800b0a9c028800500b210fc4b2805104d607dc4ab43e78a860f1a135c05100aa08bc4a24059800a0154028805912ca25140fb822f12ad016630382a7000a09ac1a0844107ce0d0c028801b00161f4c02c80610fbe25723e9c05500a2006c00582170fbe24f2310c6210a11016602c862109af014426b462187c611ea02cc05100b214222e0c09b00aa014400d85870a4300dc13a43e7800a014430382a712c60ff41f343ef92fa0dd447843e780a2049c13d8441002e002c078850904ce0fbc1f384f108b61882135c00500a2015c4af84ff054e0ff43134005854e181c002852107fa09aa187c09b011e13441bd83c684d70d141a4830f00ae014c135843f088e2b8c51a8a69024e043c2e4426b80ae014c00b800b0a4e2bfc5198127088603c40778a6704d6050c08787db14fd148600182a70c0e00141a080570b8210fc2208521024e10443e987d88b230d0402b8055068e2a5c23885908a43) (ReplayFast.packedGroup 6 0x25f44a1892f05f2052c067853f16820e940e981408063068c1a0812b021201dc1b781f7006a02dc02a805100620334491403180a200c40da41a383460d0402a8051033e06cc07bc8e703ee03da0cfc0510c32014402a822f1285016600c83410036002c02c8403064501660cf80b5007a04ac0288059040324940bfc05100aa08bc491405980320e041b780b500aa014402c812791ce03de11788e880b304240018031816e016200cc0f70062006202cc14b0466049a018c341061e006c04d8587011e16442c94019807a068c05a80f7033e0d0404d808f02fe00641e285d3072500660d1844506820064018856d041201620dac22f124901661f3805880630d0401841a381320a54015417f8682026c047817f0712142422084d5079105fe1a0809b011e11041e240f7824602d401e812b09ae042400180b7034603dc0008475030503de07d812b09ae042405b809900a2005c0da80f716c215740bf8143028a04ec48e41b580a204ac26b810912da02dc23a81b502fd068e02880b5033e048c135803d0256135c08480030132005c0d18343000208040c08143028a04ec48d4201816e11d20d1c12b09ae0b4402881a312d906d6028801702860514358891c83470b3c04c82970589067e0fb803c81f701540288479127902d60848003016e14dc5bf40778136023c00d800b078a1044191403d8006032c03b860d0212014403081230682014c01e8909068e06d42ec403d800601dc086803d00a2000c06580770c1a018409183410c4a0d0c07d8962807b014403b8003021a032c306810900c20d0402a81b512c6068c01e87990892142413e81fc807b015402880770006043449c834100c20424065860d036a258c0d18933034a00f400d800b040202d41928461033d08060288077000604341a080610196183402a893904020b9c117894a84030ff423d40b580ee000c086836f016e032c30681090246026404780510336050c0cf838b06fe23ac4b0807505f202d20cfc05100c2067a0dac09b0132023c14c84470cc20f220d1c0770006032c1a0847103460ff43cc41a380160d0400d807700060434231832500a2015449c80190346129c10481ed042d068e0288061161e067e2ca805500a201dc001810d1272032c306806100a6142416f819e807b015402880770006043449c80cb0c1a042403083410132023c0298035007a00ec475895d126606cc110850912c611240d082df0a2e067e140895b04ee17b203bc00300a2067c145894b0492068c1b78051033e0d040018053121202dc0da896302460d0c4ae828b1296090c2a3854116f6080402a893900c2023c17a847b08e224cc0d283b905f225841c082e711d601dc10684cd04b10bd60288053121202dc04c808f019e050c1fe84030335068e028819f0682000c0298909016e06d44b1812306862574145894b0486151c2a0820100c20264047801b00160c8c192846108c60b9c499803b019e050c0d1841103310a2e0288055045e24e2100c19f00a206d44b1800300a6242405b8927000214941004249807607b4499420180a2015449c80170aba060411d8143028a149c4ad41b580a2067c02a8939024606d44ae82f5048608042a7424380a2067c00180530e7224220dac05100c20d0404d808f0b2606d41b7800300a2067c1a08061036623ac01a8053121202dc2238927051608ce29285388367181c04d808f070e0f142d283c6833f000c017805b0466067c0d9834100a2018407d41b3836608ce00180530a5a2d0409183470e72289a0d9c00300a60d042978b7b005e026c04786070e2a0f141b783870366282c14589888367000c2968b410e71067e2968b4102460d1c1a2800300a62b6c51180b7033e111c1218a52833f048c1a2834715b60d0404d808f00ae01441e4858b09b218041198ab882470d0404d808f00ae014412481230366132c0cf85d115c2111c2c9419f8996015c1a081b3033e15442248051049214ec55d82dd04fa142229dc05700aa08bc54b419f8996015c02a8a970b06132c091800300a6015c512810d016e06cc2a88099011e0b740cf814301f2048c2658057000600bc0298a25021a02dc29d455180ae015454b823b1599132e001812303ee015c02984cb021a2874029805700aa08bc50b44cb836613fc09585d687bf04342eb42e38136023c14c84470c7e0f2213ec08f0036002c3cd8259094e129419241b38366015c43341b384fa0b8c09180030222015c02983df036628ca1efc1230006044401783df000310d400042e3802e050c04c80030276051402b80551482291c0fb822f148509f6171809b011e0d0413e4437847a08d455b42e38246000c088802f05c62efc2ae42e3886a048c00181110302015c001812305c6052c029898d016e01544d189af022200bc1a084370c0e26e418781f1137a016c4d082f70d9a14b221bc05700a209242c842e380ae014412483410881048e02880570246257a000c437000109f613e83c88517052c03a427d80a2015c1248542824f00d403a412380a2015c02a84cb127d00e60a58550800b13ac1f24003800a00e40018341051616f2003c7d10825000e001800700ae0144091895f12ba0d0c4b14123800e000c01c800500ae014427f812309ae049c4bd84370c69049e003800305c6049c27f8341000a109402b80530072)))) (q (q (q (ReplayFast.packedGroup 6 0x14a04dc4a70135121e251859c88ff045c062447b809e2ca407744798082019223ac25f04dd11c6213850e88cf027425b41d38576074a222c06700da0e4a220c5fd0abe0e3221cc103050d021e0508086886b02a40ae44298aa614ba20fc2bb0cad0d9e18f83668837057c59743cb87961d32208c3d706190f9e005895a86ff07441bf43d982ba056406a83d887bf10a40c842378f22249c3cb88fa82cf08dc0b381f487bb0c5c1e883e4816f13d405b43d980d200a21dbc06d076d0cc615f82bb0d4d0c3e06d81a0827304e418742b38a121ad40ac417382e60cc2148c4b105650866048829082cf2d0c5c78211043103160b380c5020d0f160b48b2e876f0bf4014428b878a0edc14543cb8e760adc38643c584b618a21dfc95515860d1456343bd847e0cba09bc137067d0dfe58583a507790cce199837e877b035413743bb85761bba1dcc2fb07490ede27c80b68757035401443a584ba097c0144367862e0d9a1cdc261073509e613c84f0873f0fdc1f584f08737098c014438787360f121b3c0e906cd05960b2820086ff1c5c160870086cf185c138825d00510d6e074827286a3036c1394341856e19a2199c2bf05761bda060c0c1018613c2191c093013a06820b2c16502ad0c7627f8ada861f0f7419f42f983da09b217bc37b0a110bd614d859685cf0b1413642e383c20a1a170c29f05d90b7e1df83bb013d03e613b80f885a713d4278801b88aa006a168c31307c9060e28b8182858b06e40e28028853b127c1ca429987ae1992122c6ff0b3d02fe05f82450f5d0a5e24381fc81eb03d4262429589521422148c09d07890a2e1eb8b0a850309ac21c427d853a18b213bc3a106d109ae21185a6846708cc124c04b02b5091625587aa8487141c178423f87420d9a119c15702b6028c04342318912146a110c06700da023404b87248437114c0dd8464842f12b41e5420f811a02540d0871e81f32c941b480f907f508060ab815b014606820ffc3590831074e169850c839f041c1fd41b3891e06ca0dac047014a020a0d9c4890dc9069627a84f08033128400c4141828216640d241a3872e068a0d2c4b10a15068e1de8368833f028c041418384aa0baa0c0c3bd08990126024808a82ff13d4397414189621262095c303073e0d9a093c1c30449048e0bd81770cf5042e20086e480ef01dc34a40fb8002185207cc09d020d03de1eb8028819f0f24058c0b102b1033605883c8811f092c04740cb895a12c43b340bf895a12c43d440b787b213c205ac24b045500ee01d876a81370c740e784648033094400c408f838608aa03bc1790cd501d62d9850c80e704641a8406f841e15aa004c16b0011016e14d85a880b314045a781690055015606d829080a7064c226405182e210ca01ec03b0ed212ac3b6403b895e12b43b2400b805a002a01cc0a10ae500d61e7833e806305ac05f401b88ae00a200cc51709b9005e17b837106b5002e039805a80130e8420d40038096020a000c003000200f409180170682014c02882050136023c2c980088007000409180030682002c00b8345005e1114223843500a60144102809b011e14242208607141a262c08884d103fe00e200bc001007a014c02880168017014c0008051001600f400bc1f7120e01440298055045e2412005c123000200f4004c34700a6015450c81f7043500060048003000200f406583410032000c00b810d0015005e0008009000600f402a8051002e042c00d8031088e00ea018c123007a000407d805103ee08bc135401b81960d0400cc4ff000d005e0008009007a000c1a0800b0ab2032c3e8400b801208fa000c009007a000c27f80010216175a000c003007a002400080170fa9000601e84ff0012000c1ef8341007a002c00082e3033d005e02a8051021a00ea005c0510cce081a000c0090006006c0058017021600042e6865f007a0dbc0018017021600040918347016e032c04c805100320c6423180f90a9e2d8420f855d076e06040c18143028a09140fb85e5122e159c13840198006005c0858009068200042e6801b00160ff4193401782460d1c1a0803d002e00640188123068e01443f240318036002c333847f00b200c42e3832480630b84333805500a214241c581268033005c0918347007a00c4224801900aa014401a838b01ed00d63338508803311241a0801b00160c9401e86670b8d005e0918009000600f401a801700320ff41a383410132023c02a80510036002c018866708fe066c02c82e1028614243cd8461064a0dbc03a853916e613fc24a846706660be44a0822f12a500c6028834703ee01bc4924019824600f404d801b0b0e006401883470a1201640fb8051040101be1a3817e80b30b9423f40318136006c1bf83668033048c01e800907fa005e037834706820154028801b00160c8c00b8019006200ee2a589228063006c04d858708921aaa00cc3410ab1005e1a0847b0036002c19183ab072100260918003007a02d400c8059006204ac02a80510012248c000801703ee24da00bc05100aa04ac4918109016e005c07c8b610462157449d8181028605143588914801310240918003007a02d400c8059006204ac201840f0012000431a4009868202dc04d8051125a0be4238892100760694004872916da0ccc2a68930806304ac08480b700aa01440d180350062) (ReplayFast.packedGroup 6 0x15960e385648bb30c5c12e85868baf119c16645d5818203ba2e9c1c70a5d17360e481bb0051172622884530b0d070633181c08b8f035c1f245a9863e1632145c5a908a20a2a2e0c55f071d16f6324867500e2193a2cfc1af044916661e683fa826f0f5409b4031879e00c22c3c0eb0b0d162e164802a8b0f0364014457581ae00a2000c0d7000114461eb82d288e3065c28842b180fa0c92098c2c108e204c415843bb82c60b321c8c11907210dde14d849a832b14640ca42b7856e1be415b85750e1d0ade2c582b707761c0a1bac07110150dce1e682d28127024c04e819886e30dd41bb837306e226b21bbcad906ee26c21f7c58707de0dc41bb88ee86eb26cc573837515b50f162cc815a87130f1417742ff85fe0c92100c0ab00c9061e062820082d3025404e816902c6167c0c3838902b10aee2c182708003000415d438180020e021c8c001072106de00081b6849b00041264559800215622bec0010af903de00080f6830f00040c3401b8002006a169c00105a515ce00085728b7300045b1458d80021632222c001088913fe00084fe876f00041db437f80020dfa145c00105150e9600083a486cf00041b342df80020b7a1cdc00107350b1600082c48b670004347457b800215ea12bc00104ad16a60008b0a8b4b0004586409f8002027a014c0010051168e0008b048b3f000404e8525030d167625385fe8b37129c040822885cf000417342d585aa10f22ccc41b02b90eae00080e50755161e2c388ec8b2f0d14550459589462c3a2b3c51916ed03ee07480fb0b0112ae24f859481f713bc1f2400181f6000431340fb87fe000407d442981d20f94277826e8003122c24980010c21063e0c786f08493013c124439783c20e5a0a4c7a304061c9a0a2c1450292051c4f04145900e05144ce4419812a0b2215dcb0507c902e63d287b90f6e1ed420c8794805f02e4214802e844f089c4ad40c9812202741e4405d80ba0aec34840998ace032404c853b074900be0178808883b041c0b08a56816702cc1e443d3895610721c8c4ef07a20f4c162858080070e44001838c8b27070c1a0458b87761c621cec1af044507061ce83c880bb0aec02e41b7836e070401442bb85761a64160868a85770aec15b868c8ae3079c3858222849b093422245358c8a1a4c0be869a83230fc42b8819088f311e429a457f89c613a4277854c8193032409f453b86c614ea2b5c5170afd059e5ae81668a7f0a8429f40b9828a02e21a9c3530ad514ae17d830507c90e06026852a8097012c17e8381064916262f88ae08b0b04ac2c245478dc6122c37443a9875212da260c44f090d060628a8180824f12941258126895712ac3de84b10f8112ae25684af0f7510763df87c509561f0a13fc41d12b5043e52d8a2b021e259a0b6c16d04fe14c209bc431026d091612284c08343013c2a340af815e06822b4c5410ac110ee27d8508877312bc1dc428b84b60a2a135c4c304d610ea288c25305e10ee62d18510835b043c0d642e18a260b82158c5b90ad20ac202bc0570771161e4ba837312e5160e008802301dd15d615b82c10e790cb61a2857480bf0cb402f45758aea1c6a07bc0c301ed15fe25083288afb16340e683408aef29ac5258147137d15ce1d2802b09e103d61d780f48adf009c104456d92962af41a48ab88ad704941ec456585420d422aec30b069d156e24f85a48ab30e94138431b86360f922a9c4d7009a0a322a8c6cb0d820ec435d44c98a0e0baa263ca2713fe04344b144b58a32166a20fc0b316250d062528464855f080c15741cb839603ac13842bf883e0d0415f82c10cb911b626484c6876b00cc1a483b480bf0d1c02f43eb8c7a0ba213cc46d0969047e08f810707d60fdc13c454f867e0db22a6c1af041504f6057813c8a97110c1fd45358e121d1c15b872c88f311e437e82c10e2511e615f82bb0de50fa61f983e909e10cc619886a90d5e0b0435c433186621ab415b86b28683107c1a0866e883f107c32d43cb86660f2a1dac53507690d761b883b5092e16242be835c876b0dc41da441f883e1962222c43302e6027a1ecc0ad08f10eee15f83ba834b0f340d2411981d21c7208ac0db0e3903c625183190889023e252808e803f02541668114802b046400a806700420074006801f01de0f6407841738a02025c04a806d00d205ca210c06700d6108220eca51021e2882113c10d13f504d620e8134822b0454113454787c60c9a113c06700d60aa4125857f0a0e089a2a0c027004a099229fc1bf06a1001618c8005090d14ee01283db02770cbc09d82d88a7308a40528084878f06fc112439788ee12521bec37d014e0e5c1e3453783b607f20c1c29b030500c6197803105b1021e023808a807f00fc04342af85820aba297c28f0ab514b61b1830c8297052c0a481451331052e4c8814b147504d64c389df028e2742076c02301d902ee05d81348a4f06bc104405980b207ba292c091013a0f1a007c00f0a4904ee0b5813a8a4b009419242ff804e009413282fe840308040b081568a1f141c112450b8e7e07f227fc3a50052034413744dd81d215ba11fc4eb067e0cbc185823e89b3071c26b428d851a15ba26bc28d0ab513560af813a817302e409a44cd945217544b24469927211a44af44cb894a001423241a386d2127c0d18576893302042b640538a32)) (q (ReplayFast.packedGroup 6 0xb41e1829b04da138c02f82790a4e16b41e9849714ee2ac44da82130aa106860d083b503aa092c12985df048200b414d81ed092a079c139826d0b4a138c12f825d0a4e104c06f8117084a09dc1db823b07621dbc140875a84770a6c13684e3082609cc08b83a907860f4c3c485eb092e08ec4b3427784e6169413684e3022e097406f84ff09da09dc2084117822e0fea13bc3a104ee10c422241a1876a0754016829b079a100c12985df03da1254139826d034203ac27184ed074a104407c83650322027c2188598876b0754016829b076a177c19d83bf03da079c13c827304da0a6406f8412877f115c0d2825f04ba0c6a1dac02d076a0f0c14d847d064213421dac1d503da0a6c01683c304e60f8c23e84d083ab00b40ea822d845a0d760e38494845b0a6c21b41d58bbe075401683c3053608b4139826f00b607141908761074a0bce19d82bc845b177c116804d04d206e411fc0f705a60344209422d89ea0a6c13681fd09de11cc58b82e90826045c1fd817106f90756016829b0806075402d823f045a125211fcb1f17020ba2116c273038a177c0f0826f096e0a620eac02d0536075412e826903fa076c01681d5053603ac2ef83a5078611f419d876107c60af20eac0d901d6177c5998373092900b6247802c82372e0458f82e0805b09540164101962e09bc27784e30235030e27a801b08ed017e1ed8056805b0a6c016856d09ae096c08084d2805b145c14d82eb05e2058c25e8b1f033615ec144808d08260f342b684d7051a154c12d84f90c6206ac1f1856301b2115c2c6823f0aba116418382a709762d0c17981e107de030c016805f045a2a445478a8506ba2a2a02fcaa1154a0cb4551402d83aa08bc0168ac1076a2b12016c23d00be00b44d441d5845e2b24561832d158d030e06183bf068e0d240ea43bf845e0efa1f7c3ef0eed15b628b829b09ee0bc2273c4e70b922a62273c22f0ad908b6116868889a713e41714475822611d4083443f8a022c9426f84e7087e2cfc1fd80c502b1095e269825700a50d3e1f6858481f303e4012834e88f70f8c23d4257885a10ac12b414b829617641a2834915e9052e5788969068e2bba09ac1350f3a0d140a588070bba051c4e740b7816e144401445dd93ba0d144ef437d89ae0b320b4c17102d1090e08c80e9048501ee1c9807b0791033e06483c3004a0d8c1be835f165e033a1d8c76f0ea20ec43ad45d992d60d0c4b6444b87b601b417e846e875f112c33e83af0ce517460dc860a8b932a5454d83b5127116b61b8877889a30af43b0403d854a2eca01dc03d007511be1d2846e88970eb41d98676853f0a7c28982f0860313442258300886f09b412e853684770d1c21b423595762ae41a2894a819708d411e823b1569030e06180ca8b2f165c174459b81e609ca2cbc0c90599162625183150b6115f629282cc8aeb164416f84a88ab30e6405940cb928624f41a1893e8187030c1a48347153d030e2cb8aa2807b00f406540a38146020c07780f304be030c2db81ed09e2142e0b382ea89ef0eec17544cb87660a02238c04300ca03ac13943d58a3211c2122c4ad04890af62c483d5057a258a189c3e304870c4c121449795da2b9c24b8aae894313b4186445789da115422b846f8b0e09ba101c72104061af2227c6830f6205e435140cb81961dc21eec3ad0ef5033605980cd05e10f562e8834312b90a0614084c487a309b4137804d1629068623185d904d9013e02781a1004a03ba1bbcb1f0199048e3a483e3024507363a481cd034f069c13940a384960ddc0df80a301e500ee01d876c873716341cd8630877b2aac567849708de2b52070c0f106320f52069c3cf077a0bf4197400581e2001424380d301c2163204dc09b0bce07343a4826d01be0f420efc06b00ce08a204dc1cd094e09c404d84ed03bd026e0e685e704e21564276809a8247179c0e681230b5a0f7418f83a487a30c541d24243848609ba1dec3cf077a00d21e3c2c711610e9e22781a486ff10a408c831706fd0d9e07380d70b190b9e23e81c3094a1234173424f849e12841734285850a07f210dc4a503860d04265821b08a2039c2ba41bd838e06f2173c22504560a1428541cb890e03c42e480048247185c1e3834109da072a03bc367024601dc3a0424389de0b9a0dec243023206f2168c3d105a109e61d3827880bf0d1c02f432d80660cb21e3c5e70af90dfe1bf85e486cf1a54324817d0d39069e02780f2810b092c14d849b037e121405180f30536092c0d38084848704641b340a3808e01042b881fc810b092c1bb829b037e0d6c07584f70ae21c2c04280a304860f1a14cc4f509da0a641d2407f894e06fc24d862b04ba14b4079807f0aff082c114452d8416166a0d3c1bf034e1c2c27b433789de099c19b44f78c5606fc0fe873f0afe177214cc33b08ed040e12d84f7051e0764143810305320b121edc1c5009e09ca19bc2d105cd0c6e2c382c504e50b9e12e858706360e92011c2a1074a008a0e7c4670752073a0e8c455066e0c441ed852c804713fc01182e6837b03a407d83e503a206f22f6c4550821087610e864c8b8f0714363402f948a2b3c4ad8ad314a227ec20b802e87ab13ac2e3858c875717940e281b9075504e609b83d50272073a2f2c26d04e603941d243ab87560e9413742bb84ba0aea0dec1bd0b45) (ReplayFast.packedGroup 6 0x104a02dc00709b2001c27c80030536137412d855309ae133c02d8021011a025c1e4805f057a184a02fc4f903c20fe4143405b800e154c12d84f900060a6c26e84cf09ae0eac08185610e6212cc0f681e100b600ec572896715be0cb4574405b846a08bc2fb400780060a6c00381930ace12d4204805b09d20b34136842d03ba014c21f852080b7000c003829b096a159c28c81b1161e095c0b480030536001c20481b107560f5402d802507ae027c599810708560ce43e9405b80060a6c003840907fa06c41d583d5004a0f5c04f810708560ce402983fb05be16e427083210821001e14d8003000e13a413e826f01d2104c136803d8a0600f40a981ed0a1500f60f6829e800f177c00380030a7e001c001829b075606fc125802706b6017a003c0070916001c02d80030536001c1bf80db0825001e01e848f0536000c003803d0a2e0bc40c680850826145c21485550466120409787b90f6a1b0c3d982910e55021614d80030a2e0bc40c680e9082500f6001829b007a09bc07280d5000e0aa404280a2816f1cc41c784a88147125428883aa807b001c001829b007a063406d812d05d203fc166403d807a001c001829b08260216289829f05d60614166405f852e104a01ec25d04be138c1548003053603a4214844b0486017c11980c50b3205ac597842f05360aa4001842900be10041ad84ed09c612dc1cb400783da001a019c2271441001e12a829b000609b4154835b06a21794209825d0412090424180070656156402f833907ea12e43a98143059e00f4019878307660c7201ec6bf02921e8c05f8ab080671e0c1d984c50b42169c28e8423069610f401981ad144d001e14d800304da138c1ad835104e6104c24184ef0482001c0ba811307f6109401e803b0eb209ac3aa403d8f06132c38287270f421e9c16083b8800f0b8429983fb02e20622001c29b000e13a413681bf000500de089854a80070a6c0018519000e13a4136826f007a142c003829b09d20be2003c00709ae13e414d825b000600dc171819504b60ff41e84037800e000c14d83fd081213e412d84d707a2077414340078536000c06581950a320bc40c58475006e001c2ad80b7038e06e40e280cd04de03dc042830100060a6c0ca851905d6101c5c0876108f6000c14d81950a320bc40cb83fd01de028c0128b1d0579033614d8003019602dc0e281c70a320bc401b855b032a062c23a8007097a101c27784e3074a17442a5876105f604ac18084e68197095401bc037037e00dc001851905360aa4065819505e2062c23a80cd04de13bc271825f0a96101c0e382c506761252066c00301960aa401b804d0536065428c82f1031611d420381c7037203dc24a808589ea0212065c1ed006f000c14d80b7049600da05bc5df04da138c27782730a320bc421b8113010b02242a54037800600dc16e83fd0a3202142ca857d089a10b41be4085800601ce2038784806f0a6c139826d04ba082400183d50bbe097c27184ef0a320bb4089818b0a96027c19e85fd06721cd40ed831b006e032c2f540378006101c3c4400385360184001402d805609d40b381dd006d000e14d8003081e13cc200802d09ae096c109402d8006123c14d800309e6144c0168085016e01cc1b081910b1e10c40c485b309ed02de14d80030a261004207802d0b3a02dc0d081a6816f0a6c001802d0bbe13cc289840f0236033407e83bb05d6094c0f685b3027a066c139826d166e02da07ec5df09e60a7c170825303da0b3426d827304da2cdc0b880b789de2cf41c740858906000e01684ab010a000c2e98494810b0754001c003095600b2003c4210551000e003822d005a0214001829b067602dc139826f04be0b1205bc003000e0a6c044c023009a09a40dc846b016d008e23981fc800f000c003802d0536156407e802304e609bc152825f00be0e3c18182c4804700b400380030ab203f4011808881fb0034033806d05520e3c2f38522811317f412581b50112071c0e28523071e032407e40898bfa0a6c136808900be1702011c29b05f2000c19d8007074a171c2094003805a001c0018517093e0ca414d82f50306058c2098101170210ca001c0070bbe000c01684130b8e008c1ae80898536162424a40038902001c016829b011206e40e2816d04de13b41d281bf08fa13d40f68397044207042eb86630992000a110c53b08fa0d5c05c416d84d208fa044c4f5053609cc13684ef04be2c5c20980df022e022413b82e88113079c1d480c2810b05b41544007810a00b425583cd08060a6c2ef831307e6001c06c822101120e04134856084430cec1df416d894e0882042c02d095602141ae808983961252042c403005a0a6c2ef8313000e036407584ab010a02240f384f502da0ddc2cb416d847605b42cc827782e20b3211dc2e90992208c1ca408989ea177c1e68403039e030a016c29b0112135c12d84f9005a103c200821387a20b8a016c089005a174c24a81d58ba6135c31b810283130b34170408983120a6c0448513034307b427b829e83130a6c044802d0802103c15d848b052e092c25485fe811300b40ea824104a60ed40d0808903da177c14d827304da097402f84950b62141c20980df09fe0ce404f818905da0ad43c683d30a1a16ec29484c30f1502260ea81ed079a0ed40d085fd03aa092c12980890bbe))) (q (q (ReplayFast.packedGroup 6 0x110c277825f09aa0cfc22484e90a12138c22380930ec2152c02b80368083058423a4037858e00dc1e58054806f012425481a3017100be02080530052024c0118015005e071c2d2826d01e6138c009847d05ae00da017c0150052158c01183df1046111c02982c70ec200bc1e5804f00ab0e3c592814a805f0054014856300460f7c22380530126208c1908369017100a600a8407005e09bc12f82730372071401484ed09c613a427781c700460054029876100b20fd408380550642156c233839680b308dc3404055818a0fd408383df061a024404180ff0b220dec07c402f805e01062038014805f014c163802f091211f4259803b87960f4c56a402f8046013c0298023058e0054017803b0b06014c16380c507a20fc429880bd04d20604048809d023603bc10480fd03fa004c36483cb077a1ed2017c0230ec200bc02982c700770f2c13f8678805f014c16383d107ea14c427483cb0296150c292402387fa0056029819d0046023420c8043005a00540718097012a0674219802f04fe13342f485fb0bf21812017c5c30b9e176c2e285bf0262172a016c0e300ce01a411b82bf0dea16fa011c023037e00b431584e909de138c003812f00fe0f0c0e681a700a60b1c0ce8413090600bc3a98055057e0ebc463402f87ea12cc1e182c7057a00ea016c023093618ac12e858709d206fc27784e3000e04bc09183e3080218ac27480530ec2146c24a8b090676032a011c02d004609cc13781f3038a097c02f84130916014c163819d005e026402c8083054a024433180a7020e08dc15f804080b3017c0ce805d046e041c064805880bb0b1c0ce82bf0dea191a02cc05f020e119c08d8058807700ec15b8ad480b30b1c0ce8479008301dc06a8782805f104c245805f00a60b1c190808b005e04b43a9402f8786014c163819d018a0fd408380ff08ce0adc24186f5007614d452f4023805a008c02081f301e5008e0168583082613cc2458053058e1d4c01181c501de03dc0128327005e06d40418b37014e162c2b982bd011216da017c0530826122c07784f3033a01642ea84830b6d008e029805f0826122c01787530b0613cc13681a701e613bc009804700ba01bc04283fb0abe15640114085883e0a5a037c4830279017602f82c7033a0f0c09a812b00ab0b1c23c827e805f160c02983d10a6209a404880e4805b014c02a819d00de06e40e381c508de009401682d10116123c340802f0432041c11b80ad008500be02981c5038e06e40f9819d046e009406283f1005d00b603781b9038a11bc01281c700aa0f8c0168b750116020c05f849f07820e340598b25057900b602a8053033a00b41ec854300b30b1c0f18059040e07d40a3805c805b01bc0dc81c508de07cc1f18269038e02cc15e8303060e00b41f4406f80a60b1c02a827304da03ac1f1825d074a123c03780430e7e02b414e80a309021ccc0ed8a93047a2b52037c26d09c6123c13983e30912097427684e907c2014c2a1806f036a182c0fe406f858e067414e80a3027e09fc340405580aa07cc02a81b9038a11bc01285a3038e014c0ce806f010a0b4411b808b020616bc1db813a810b01540e3808509ea0332042c05504d2071c0dc81c50b46033422b808480df11bc01282c7020e100408083f701922cdc28d854904d200ac05b850880ab09b427484ef09c6149c276827301d6014c163805500861cfc05680ab0cc6043c243847d09160f4c0518af9156a01bc2a840a3833a0cc419980a2821f198c06681eb0531015613983e304da13bc271825d0c2e0c6c2768053058e0154243847d09160f0c25983d3027e043c15b83b115a1043e163819d021e0afc1d78af8827f06441fa80f90619015602a80b388021d8202ac27304da0f8c02a80cd04da13b427484ef00a6008c241830d057a146c17b83c280ab13bc1f184ed00aa04fc06640558786156402a80b2827f0f8c179413d871e17f415e4135858e0adc13f8670825f06fc240824e800f010c39f80ab000d04b61e1819d046e04ae15f83af0b7a26da08dc09104b1040e15f82c7033a04fc37a8648820311bc168808b0786009408380c502de0244238802f87ea0b1c0ce84010ec203fc1db8479005d03fe163813500ba052a07ec2590a6d039612c829681ab293c52f84bf14b90336200849481970f0c15e40bf8a7605cc014405380a6103400140b986e21dca029c053080a000a04fc3ff0f0901462998b8100a20fea029c053038e000c04f80a589261e12051c6a3089e0dd43be409f87fe000a042c06109e101561af830c80a7000c1aa80030922000c14d826d09ae097402981fd090a076a029c29b09ae000c13685df00a6179412984e30926123427684ef066a0d34186805500b70d7c1b280f880ab0d5c04f81370171014e00184930536000c246827300a603ac3c2405384e6000c1ff80f28087010c032804104e5000e14d8002807b127423240078a9a088a001c003000e07cc26b4007800607cc0018273008204840fc82e9059a0244092806480070a6c001800709ae154c01e8193036214642b384b50586015428282b3014a087404f82df0856014a02ac4b50586159c0d8828d01aa135c587828b04ae087c1ea809f085615d4029403d800e000c14d84dd00aa0a3426b805b007a104a02fc48f0825016e02d848f0006001c02a829b09ba) (ReplayFast.packedGroup 6 0x1560f880b480a702b4595401d803a15fa027c2c9013a0b1c0ec84bb117e079446d8060803b011c00e404389ca1192020c4eb06ce0f9201fc31f062e0e6a01dc2e505b600ac205402f84960b9c0c683eb01b900b61258b70805302ac1154027894a08aa011cacd15a20d1c4ad401d8416013a00ac0790161001e003852f03c2001c27c825b051e014c1418287020a0b22005c78f0be5001e0058489000e007400382a300a60f2c00a80070546014c15087a50e8a1ddc340817d05aa1e141d683ff0ec100560058491000e014c00a82a1041e001c0f88023066e1602010c029004205f434f4023800e0a8c1508412804319b401486968017014c00382a307960b1c00584b307a6232a005c47d0016001c151809e8017001c005801d85460082005c0070546002c24a400d803a192a005c00703f6001c1518053054207c400684130a360b1c00580271611002e005833704e20f34163826701b203ac00583cb03c60b4a006c00705460a84209800703d207c41508617001a005407480fb02320e442c084e309da008c02b834f00fa0f12011c1cf08ed005600382a300a60a8400a400d800e07c402982a3054200342c084e90a360a52006c00d0ec1005616383cb0029002e04b800a801b1ddc35087b70d861d143408177048e03d2003c007080e00340e38020801b003400380230a2a09b427485f506b6123c3c24023800e101c01184b300a60b1c01d400b896e002a013c3cb03c5008e003840708fa00861fe8784800f003402980070045002e03582c70c76178c30186430c820f2c3174009807e10d2003c007001a123c24480090016090c3c2400b800e0034244848f00810026006800700a60024248800b0912123c3b08481058e010417d832100560d6c2a181f300421ee43d984b10f69008657b8af9068e25c2005c053091e0f2a003c007001a009c010856f00a60b1c017800b04860c54016400b801a002c24684930081002e0068429005e001c01380210ade002c02982c70086122c016402f80a60f2c2458478804306fc296400b8676014c0068009000e120c1e5847d090a1d84163800b048612142418013004a0084061841303c20d42005c4550822121400980250042033c0a581eb0185001e0178335001a002401782fb0676014c16383050086122c02c8479001600ac29f81bf0c56138c003848b08520f0c1f682d900aa1d8c3ac875d0e9e1d7c0ff875680ab01543bf8787095e1e0a02cc00d005e0cec0298043091612a4163802b087500be0298009058e00bc2498485007500be02982c700560024006802f0086122c02c832101d213ec24d829480b3016402e862b00b5017627784a080b70034004802f008610a42458053004e082402e4043892a06f42b28412805f120c22a802f08fa0c8402181e106b5016602c8493001a0bf4214830900a6017c31581bf093614fc27484e3000e0f0c18482fd01f2016c09b81390a6209340fe857102a60af409a405f80b2122c0138209001a0bf4214805300bb0b1c23c802c80b30bf4185800d00120164246804080b3014c1e582c7078600bc1e98af715f22bcc1a183b08087004c0128021018501062148784805f10a423e84f5072e0d442094009801a014c0048023875604541074009801a002417d84290046123c020402380120cec259400b80da0c0c1d5400980a60b1c004802b0016127c29e400b8046014c163802f0056003400481430a362c2428481d7168612cc33183cb04b2010c121838b070a1e2c02c81090c5a036c1a8825f0e3a0f141d581d10ec207cc3d283b315662afc4db896d0422002a02cc00d0012090c029820f07560c442094043801a010c31680db09de13b438e830d0755010e0068053041e17b41d5402f801200bc247800d001200bc021862d09d211b2021c00d001201b41d582fd085200bc2488412805f0034029806d07560d8c01284b30cc6119c021848300a60b1c1e5851b005e1422021cb2f0706056418783c4805f13a40f181f304d90026004848f004600260298009058e00ac236400980121034006800906a215940218403064100260298009001a083c1d5802f0c5606fc27784ed06b60c341a68412805f014c163802b08da12cc24280530a360b1c015800d082606f414a40098012123c011400980a60034017862d09c6036c29f856500da0eac17e830900260e8c163840d0ec211e4004814b0bc20a240ae4009807e04a408e815500120fea021c3c30ec207cc15e402f805e124424284b2805f003403683ab05fa10a4209805f0047120c259400d801a008c0178043037e026c252804f0c560974105405592e22bcc1a48af8805f0034207802e809f14e4112403980720a12011c00d0812008a021c1c50d8900b644982030f01008e011840f0019008e01181c7005d008e006840d005a008c020c4890f09008e016800d04e60494136825d09c613bc06f80d100a60b1c1e5802f0f16010405f847d0b12008c39b811680830f0c568803796020ec2017c785005b100c0064015833a0052014c17902ee1d0a00ac07710c100360068015091a0292011cb2101f9007633f817b0cd900561ff800d801a010c031802303e6166a006c0150052003400e8053058e0254046819906f200b2014c023002a00a40e680728053008c0298015005200bc139826f038e07142038041033e)) (q (ReplayFast.packedGroup 6 0x29c047803e801b025c0ce800d14a6295400a8029003a0d4c493401187fa1004008801700360ffc1e180370806007604b819d001a295a008c02700720ffc0848401006e0f0c001801b0022004c04384a50039004e0478012803703a4200800f002e11f401f807c80330f8c00b8113017a0ffc20083fd080611fc1f885310042024404e801909da121c01e83410c3e007c00d872304ce099200cc03b073e116c00b80e3017a00ec1cf858d008e100c298845308fe0fc4010809d08a2013c2c3804107fe0ff4089839304321224200807707fe00dc3438577003200c2021c017079a13d41d380c1035609a4132403f80ee1b3c35286ed0da2022403a4017807e122c00b403b8a0a010a01ac1410dd900b656d896300522b8200bc03f091200b400380168067019c036805c80631dec3ba807f0ef9006e1e1803700362b9a017cadf00522b92015c9b3157a085453a401b95d6105c52440178d4a006c00b401586860052014c3450029007e20a8368802f1bb403b86d100ea1b3c368801708fa01ca00bc01b0dda1bac25988bd002e0a4c36940138026206a00cc36f06ae0d6400c8031003d009e201808c80371bb400d86ea804b128c18a808480470ff418c84a30bfa0ce403d85b4804300d400c401f81a616ba00dc4ad0a8d006600386e10802001c36d4017848e074a00ac0950916022a000c487063207240dd80010b99004e36c868700e21a92007c3ff005a0f34201801300ae100400a83fd07ca056c0138081002e13d40078097030e059403083fb008a0bec02d400f802600540ad8081005a006c017801b002600540ab818507fe005c27a815b00f2020420183cd00ae0f9401383fd080200b402d800f009614ac083859916ce0e1c00c808d006e131a00dc3ff0006005c27a8013002a056c0408157079a0f9402b802d167611f401582fe802f004c00a83ff02ae1004016801700362cec172803b00560a9c24a401b802e004c00a815b010200b40178015079a0ffc00980170806015c1f280270802018404d4017879a00541f2801302b602041ff840300ae009c1fe8401005a025c0c3816500c2011402d852b0fb209bc372401587fa0ffc00b80e9080200b400a82b5058e026400d84a7006e1bac2a382450dd900561f183ff00260f3402b801701d2035c200802d002a026400d850704960bbc0a9801f006600b41e684f506e609942a081af00bd006e00b8013079a015c07480d7005a008c00d824b0041006e00f801a80470ffc00b809907c61004016801f0065008601683cd09ea069413281a90b3d00561f183fd07fe100c00983cd00ae008400b80e9080200b404b83cb1596256c36b8349068a2b4456680150a8a0e641f983ed0ad2153c24c4021824201940508158802f1004009840307fe00b41e683fd07c6005c04b83cb078d005e28084df031e024c00b80510055005e11c81ef0a02050c19583f507da2c9415c82050a3e126405d85450aae09ec09980168027100400980e902a2035c073806908060ffc01683cd0046008427a801b004a080403081a504ca06a40d78029045100960168013029a008c01083eb058e00941e588b0804b01a400980e701ae006c27a80e902a200b41e681a504ca06a41ce4021804201a41ff80250067086c24a402587c6004a011c403005a025c00981510496053431e82ef0a0e0152010c01301d206ca009c02300420094009856b0a2e094404f4027855a0194050815c80270f341f2802105f60c5c1688013004a0ffc0118003080200b424a8403018a13d42cc816b16620bfa010c3ff00460f341f2840107fa100c01680330496018c192848903860f0c25280c5004e00840a78037011a002e005806e80c7008c1ff8003079a0f94200831f0dc900ce011824b0102129c0514023880600b406283ff004600b42008403012e0ff416383cb1162011401984a70102018c051cb5b0c1d011620083fd0462102a019c02d058e10042018097079a0f940a183ff041a0c9402d8045135600cc1f340238802100c04b83fd079a0f94062801305a20c5c17d80a302ba0c8c144815f01520b2c01187608147053c39f82370119027e20d83888137125404cc517054d016e15883e4805b00b401fc40100e500b601683fd007e10042058293046100fe01684a508020f340e1803f063e0ff4244840b07ca011c05a851a807f00fc016863108a212940e181df0736016c20581e70386114c105850e807f13b401f8593013500fe04c826300ce13a401f809b84b6042a04cc2610802096c04c81c304b61b9204cc57f0053129437240218e7e00a4032400d80420032011c3cb0045012e1e785af00960cba04bc00705550236003808c812b001c36a40938e7e04840ac408d8ca6122c32a408b800e1b5a044c54709621bb2042c45108c9020e2348966809f10541b6402d88fa1224259802b09d2137c0168b7105920b1c02781f7175101fe213821680fb001c3734077800e151a008c01101d901761b8861a8073001c02e402f88fa049c047824b038600bc01c4075855e0b0403a4073800e1b92031c15d00c6056a037c9e1125e0434508406b828a28fc0a2871113a5018e0af80ae80bf06dc111405b89f2016a02ec40707fa1b7a020c5a90081016e131843880b31b0432881790d09015e073824907c900de01b87ad07ba1dba029c05300c9) (q (ReplayFast.packedGroup 4 0x1004039840107fe00041fe85ab091200dc1e18017079a0f94201846308ba0234001801d012e003c002873f055a07e40158a570d8205f435b400388020004201808d079a0f94230845d063e0ffc1fe85ab091200dc1e180170006003c1198009018a09ec00284fd0015000e00083cd07ca118420083ff07fa16ac2448037078600340fd827b09fa0ffc00084030802005c00683cd07ca0ff42d58489078600dc22e81fb04f6000c046800b018a0e7c063811f012215e40358686801b10040008403011a0f341f2845d08c60ffc1fe85ab091200dc1e18017000a1cfc15681f914ae023c0158058800b27fc45c84c712c60e7c08880c7083900062448403000a00041b5800d063210041ff83cd08be07cc0f8806107d205fc03e84b307a607840084001801a0c6425180f10802100c002804d07fe038402981f100c2010c03e800103c2008c25983d3002300bc041400d88020ffc00883fd006e0f0c00680d701d2001400b8013006622e422f81f30b9a00b42a083e8802707c4002401188c60012006c005001a0124201840107fe005c1fe83c3006e00740018012801b070c002c489003600641ff84010022072c2518319000a1304243802500fa138422080770b32109400685b506ae00d2006c01708020ffc18c83fd09461104006807d1626) (ReplayFast.packedGroup 0 0x60004003848b0db9000e00386df0003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18807 : (runProg 6 (evenMask 217) (s18807,get4 s18807 0) p18807).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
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
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [57] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 27] [57] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 33] [57] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 39] [57] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 30] [57] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6133 := (m.poolC false [9, 30] [57] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6141 := (m.poolC false [9, 34] [57] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6257 := (m.poolC false [12, 30] [57] 0 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 33] [57] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 34] [57] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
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
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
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
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6609 := (m.poolC false [33, 39] [57] 0 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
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
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  intro h3 h23 h28 h30 h46 h54 h58 h61 h64 h84 h93 h94 h107 h108 h110 h116 h117 h127
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u8 := (R u23 (R u7 Z305 7) 23)
  have u5 := (R u23 (R u7 Z309 7) 23)
  have u15 := (R u23 (R u7 Z314 7) 23)
  have u39 := (R u23 (R u7 Z316 7) 23)
  have u20 := (R u84 Z970 84)
  have u87 := (R u23 Z1129 23)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u58 (R u57 Z2933 57) 58)
  have u49 := (R u58 (R u57 Z2935 57) 58)
  have u41 := (R u58 (R u57 Z2936 57) 58)
  have u25 := (R u58 (R u57 Z2937 57) 58)
  have u122 := (R u58 Z2965 58)
  have u62 := Z3177
  have u126 := Z3178
  have u60 := (R u62 (R u58 (R u57 Z2966 57) 58) 62)
  have u50 := (R u62 (R u58 (R u57 Z2970 57) 58) 62)
  have u42 := (R u62 (R u58 (R u57 Z2971 57) 58) 62)
  have u26 := (R u62 (R u58 (R u57 Z2972 57) 58) 62)
  have good : Claims4 f s18807 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u58 Z6009 58),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u23 Z1027 23),Z7145,(R u23 Z1027 23),(R u23 Z1027 23)⟩,(R u108 (R u107 Z2271 107) 108),(R Z4412 u93 93)⟩,⟨⟨Z293,Z6416,Z293,Z293⟩,⟨Z1388,Z7549,Z1388,Z1388⟩,(R u116 (R u84 Z2699 84) 116),(R (R Z4892 u50 50) u60 60)⟩,⟨⟨(R u107 Z529 107),Z6743,(R u107 Z529 107),(R u107 Z529 107)⟩,(R u65 Z1695 65),(R u126 (R u121 Z3156 121) 126),(R Z5441 u60 60)⟩,⟨⟨(R (R Z780 u8 8) u15 15),Z6888,(R (R Z780 u8 8) u15 15),(R (R Z780 u8 8) u15 15)⟩,Z1957,Z3663,(R (R (R Z5775 u42 42) u50 50) u117 117)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z6108,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1121,(R Z7248 u28 28),Z1121,Z1121⟩,(R Z2345 u110 110),(R (R Z4566 u42 42) u50 50)⟩,⟨⟨(R u71 Z361 71),(R Z6496 u28 28),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u84 Z1434 84),Z7607,(R u84 Z1434 84),(R u84 Z1434 84)⟩,(R u126 Z2813 126),(R (R Z5045 u50 50) u60 60)⟩,⟨⟨Z583,Z6779,Z583,Z583⟩,Z1759,Z3319,(R (R (R Z5545 u42 42) u50 50) u93 93)⟩,⟨⟨Z809,Z6952,Z809,Z809⟩,(R u71 Z2018 71),Z3828,(R Z5838 u50 50)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z6236,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1182,Z7325,Z1182,Z1182⟩,(R u108 Z2486 108),(R Z4724 u60 60)⟩,⟨⟨(R u65 Z421 65),Z6572,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1566,Z7705,Z1566,Z1566⟩,(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z5296 u60 60)⟩,⟨⟨(R Z651 u93 93),Z6812,(R Z651 u93 93),(R Z651 u93 93)⟩,Z1818,Z3413,(R Z5632 u50 50)⟩,⟨⟨(R u84 Z902 84),Z7040,(R u84 Z902 84),(R u84 Z902 84)⟩,Z2072,Z3982,(R (R Z5869 u60 60) u117 117)⟩⟩,⟨⟨⟨(R (R (R Z166 u3 3) u8 8) u20 20),(R u58 Z6313 58),(R (R (R Z166 u3 3) u8 8) u20 20),(R (R (R Z166 u3 3) u8 8) u20 20)⟩,⟨(R u121 Z1276 121),Z7461,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u116 Z2598 116),(R Z4818 u93 93)⟩,⟨⟨Z481,Z6713,Z481,Z481⟩,⟨Z1649,(R Z7749 u28 28),Z1649,Z1649⟩,(R u121 Z2955 121),(R (R Z5395 u26 26) u60 60)⟩,⟨⟨(R u71 Z736 71),(R Z6842 u28 28),(R u71 Z736 71),(R u71 Z736 71)⟩,Z1899,Z3489,(R (R Z5696 u50 50) u60 60)⟩,⟨⟨(R u116 (R u84 Z1000 84) 116),Z7077,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,(R u108 Z2166 108),(R Z4240 u117 117),Z5964⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z6032,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R (R Z1074 u93 93) u117 117),Z7164,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,(R u108 (R u107 Z2275 107) 108),(R Z4462 u60 60)⟩,⟨⟨Z297,Z6432,Z297,Z297⟩,⟨Z1392,Z7577,Z1392,Z1392⟩,(R u116 (R u84 Z2705 84) 116),(R Z4952 u93 93)⟩,⟨⟨Z546,(R Z6754 u28 28),Z546,Z546⟩,(R u65 Z1703 65),(R u126 (R (R (R Z3210 u94 94) u110 110) u122 122) 126),(R (R Z5498 u50 50) u127 127)⟩,⟨⟨Z790,(R Z6907 u28 28),Z790,Z790⟩,Z1966,Z3690,(R (R (R Z5784 u42 42) u60 60) u117 117)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z6128,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1127 u94 94),(R Z7254 u28 28),(R Z1127 u94 94),(R Z1127 u94 94)⟩,(R u107 Z2428 107),(R (R Z4584 u42 42) u60 60)⟩,⟨⟨(R u71 Z365 71),Z6512,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1439,Z7640,Z1439,Z1439⟩,(R Z2821 u117 117),Z5209⟩,⟨⟨(R u108 Z590 108),Z6785,(R u108 Z590 108),(R u108 Z590 108)⟩,Z1764,Z3335,(R (R Z5568 u93 93) u117 117)⟩,⟨⟨(R u65 Z845 65),Z6991,(R u65 Z845 65),(R u65 Z845 65)⟩,(R u71 Z2023 71),Z3832,Z5844⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6248,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1208 u8 8) u20 20),(R Z7357 u28 28),(R (R Z1208 u8 8) u20 20),(R (R Z1208 u8 8) u20 20)⟩,(R u108 Z2499 108),(R Z4745 u50 50)⟩,⟨⟨(R u65 Z430 65),Z6584,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R Z1603 u87 87) u93 93) u127 127),Z7718,(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R (R Z1603 u87 87) u93 93) u127 127)⟩,(R u116 Z2909 116),(R (R Z5309 u117 117) u127 127)⟩,⟨⟨Z657,Z6818,Z657,Z657⟩,Z1831,Z3425,(R (R Z5648 u60 60) u117 117)⟩,⟨⟨(R u84 Z906 84),Z7048,(R u84 Z906 84),(R u84 Z906 84)⟩,Z2081,(R Z4010 u42 42),(R u58 Z5886 58)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z6324,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1322,Z7471,Z1322,Z1322⟩,Z2632,(R (R Z4825 u93 93) u127 127)⟩,⟨⟨Z485,Z6720,Z485,Z485⟩,⟨(R Z1653 u94 94),(R Z7758 u28 28),(R Z1653 u94 94),(R Z1653 u94 94)⟩,(R u121 Z2960 121),(R (R (R Z5413 u26 26) u60 60) u117 117)⟩,⟨⟨(R u71 Z745 71),Z6848,(R u71 Z745 71),(R u71 Z745 71)⟩,(R Z1921 u117 117),Z3591,(R Z5701 u127 127)⟩,⟨⟨(R u116 (R u84 Z1005 84) 116),Z7096,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,(R u108 (R u107 Z2217 107) 108),Z4320,Z5976⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z6056,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1079,Z7197,Z1079,Z1079⟩,(R u108 Z2281 108),(R Z4490 u50 50)⟩,⟨⟨(R u71 Z320 71),(R Z6456 u28 28),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1423,Z7587,Z1423,Z1423⟩,(R u116 (R u84 Z2711 84) 116),(R (R Z4978 u93 93) u127 127)⟩,⟨⟨Z557,Z6763,Z557,Z557⟩,Z1739,(R (R Z3235 u61 61) u64 64),(R Z5513 u93 93)⟩,⟨⟨Z799,Z6924,Z799,Z799⟩,(R Z1974 u110 110),Z3756,Z5820⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u58 Z6149 58),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u23 (R u7 Z1137 7) 23),Z7269,(R u23 (R u7 Z1137 7) 23),(R u23 (R u7 Z1137 7) 23)⟩,(R u107 Z2440 107),(R Z4644 u60 60)⟩,⟨⟨(R u71 Z369 71),(R Z6536 u28 28),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R (R Z1470 u25 25) u30 30) u61 61),(R Z7651 u28 28),(R (R (R Z1470 u25 25) u30 30) u61 61),(R (R (R Z1470 u25 25) u30 30) u61 61)⟩,Z2836,(R (R Z5231 u93 93) u117 117)⟩,⟨⟨Z609,Z6792,Z609,Z609⟩,(R (R (R Z1790 u3 3) u39 39) u43 43),Z3353,(R Z5578 u93 93)⟩,⟨⟨(R u65 Z856 65),(R Z6995 u28 28),(R u65 Z856 65),(R u65 Z856 65)⟩,Z2044,Z3868,(R (R Z5852 u60 60) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z6260,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1223,(R Z7444 u28 28),Z1223,Z1223⟩,(R u121 Z2541 121),(R Z4782 u60 60)⟩,⟨⟨Z469,Z6632,Z469,Z469⟩,⟨Z1614,(R Z7736 u28 28),Z1614,Z1614⟩,(R u116 Z2916 116),(R (R (R Z5338 u26 26) u60 60) u93 93)⟩,⟨⟨Z683,Z6832,Z683,Z683⟩,(R u116 (R u108 Z1861 108) 116),Z3441,(R Z5661 u60 60)⟩,⟨⟨Z910,Z7061,Z910,Z910⟩,(R u121 Z2117 121),(R Z4026 u50 50),(R u58 Z5910 58)⟩⟩,⟨⟨⟨Z267,Z6356,Z267,Z267⟩,⟨(R (R Z1339 u94 94) u122 122),Z7513,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,(R u116 Z2647 116),(R Z4839 u42 42)⟩,⟨⟨Z490,Z6726,Z490,Z490⟩,⟨(R Z1658 u94 94),Z7771,(R Z1658 u94 94),(R Z1658 u94 94)⟩,(R (R u121 Z2964 121) u122 122),(R Z5423 u93 93)⟩,⟨⟨(R u71 Z751 71),Z6855,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1925,Z3619,(R Z5706 u127 127)⟩,⟨⟨(R u116 (R u84 Z1011 84) 116),Z7111,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,(R u108 (R u107 Z2222 107) 108),Z4358,(R u58 (R Z5989 u28 28) 58)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z6068,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1105,Z7222,Z1105,Z1105⟩,(R (R (R Z2316 u41 41) u46 46) u61 61),Z4542⟩,⟨⟨(R u71 Z327 71),Z6472,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u84 Z1429 84),(R Z7591 u28 28),(R u84 Z1429 84),(R u84 Z1429 84)⟩,(R (R (R Z2740 u49 49) u54 54) u61 61),(R Z4990 u127 127)⟩,⟨⟨Z578,(R Z6769 u28 28),Z578,Z578⟩,Z1755,(R u126 Z3306 126),(R (R Z5531 u93 93) u127 127)⟩,⟨⟨Z805,Z6938,Z805,Z805⟩,(R u71 Z2010 71),Z3803,Z5829⟩⟩,⟨⟨⟨(R u1 Z42 1),Z6188,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u23 (R u7 Z1145 7) 23),Z7298,(R u23 (R u7 Z1145 7) 23),(R u23 (R u7 Z1145 7) 23)⟩,(R (R (R Z2475 u44 44) u46 46) u64 64),Z4698⟩,⟨⟨(R u1 Z392 1),(R Z6552 u28 28),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u23 Z1555 23),(R Z7689 u28 28),(R u23 Z1555 23),(R u23 Z1555 23)⟩,(R (R Z2876 u87 87) u127 127),(R Z5246 u127 127)⟩,⟨⟨Z632,(R Z6808 u28 28),Z632,Z632⟩,(R u107 Z1802 107),Z3375,(R (R (R Z5583 u93 93) u117 117) u127 127)⟩,⟨⟨(R u84 Z892 84),Z7009,(R u84 Z892 84),(R u84 Z892 84)⟩,(R (R Z2055 u8 8) u39 39),Z3882,(R (R (R Z5862 u50 50) u60 60) u127 127)⟩⟩,⟨⟨⟨Z141,Z6292,Z141,Z141⟩,⟨(R Z1232 u87 87),(R Z7450 u28 28),(R Z1232 u87 87),(R Z1232 u87 87)⟩,(R Z2556 u117 117),Z4800⟩,⟨⟨Z476,Z6656,Z476,Z476⟩,⟨Z1637,(R Z7742 u28 28),Z1637,Z1637⟩,(R u116 Z2923 116),(R (R Z5371 u26 26) u60 60)⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z6838,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,Z1879,Z3469,(R Z5687 u50 50)⟩,⟨⟨(R u84 Z952 84),(R Z7072 u28 28),(R u84 Z952 84),(R u84 Z952 84)⟩,(R u121 (R u107 Z2125 107) 121),(R Z4046 u127 127),(R u58 Z5942 58)⟩⟩,⟨⟨⟨Z287,Z6400,Z287,Z287⟩,⟨Z1370,Z7539,Z1370,Z1370⟩,(R u116 Z2693 116),(R (R Z4866 u42 42) u60 60)⟩,⟨⟨(R (R (R Z515 u3 3) u15 15) u43 43),Z6737,(R (R (R Z515 u3 3) u15 15) u43 43),(R (R (R Z515 u3 3) u15 15) u43 43)⟩,⟨(R u1 Z1672 1),Z7790,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u121 (R u107 Z3060 107) 121),Z5431⟩,⟨⟨Z771,Z6862,Z771,Z771⟩,Z1951,Z3645,(R (R Z5748 u60 60) u117 117)⟩,⟨⟨(R u116 (R u84 Z1015 84) 116),Z7123,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,(R u107 Z2230 107),(R Z4392 u93 93),Z6000⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z6012,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1032,Z7147,Z1032,Z1032⟩,(R u108 (R u107 Z2272 107) 108),(R (R Z4416 u60 60) u93 93)⟩,⟨⟨Z294,Z6420,Z294,Z294⟩,⟨Z1389,Z7558,Z1389,Z1389⟩,(R u116 (R u84 Z2701 84) 116),(R (R Z4903 u60 60) u127 127)⟩,⟨⟨(R u107 Z535 107),Z6747,(R u107 Z535 107),(R u107 Z535 107)⟩,(R u65 Z1698 65),(R u126 Z3195 126),(R Z5453 u127 127)⟩,⟨⟨(R (R Z783 u8 8) u15 15),Z6890,(R (R Z783 u8 8) u15 15),(R (R Z783 u8 8) u15 15)⟩,Z1960,Z3665,(R (R Z5776 u42 42) u50 50)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z6112,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1123 u94 94),(R Z7249 u28 28),(R Z1123 u94 94),(R Z1123 u94 94)⟩,(R Z2346 u110 110),(R Z4570 u42 42)⟩,⟨⟨(R u71 Z362 71),Z6500,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u84 Z1435 84),Z7613,(R u84 Z1435 84),(R u84 Z1435 84)⟩,(R u126 Z2815 126),(R (R Z5056 u60 60) u127 127)⟩,⟨⟨(R u108 Z585 108),Z6780,(R u108 Z585 108),(R u108 Z585 108)⟩,Z1760,Z3321,(R (R Z5562 u93 93) u117 117)⟩,⟨⟨Z810,Z6964,Z810,Z810⟩,(R u71 Z2019 71),Z3829,(R (R Z5839 u50 50) u117 117)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z6240,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u23 Z1184 23),Z7346,(R u23 Z1184 23),(R u23 Z1184 23)⟩,(R u108 Z2487 108),(R (R Z4732 u60 60) u127 127)⟩,⟨⟨(R u65 Z422 65),Z6576,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1585,Z7707,Z1585,Z1585⟩,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R Z5301 u50 50) u60 60)⟩,⟨⟨Z652,Z6813,Z652,Z652⟩,Z1819,Z3415,(R Z5636 u60 60)⟩,⟨⟨(R u84 Z903 84),Z7042,(R u84 Z903 84),(R u84 Z903 84)⟩,Z2077,Z3992,(R (R (R Z5871 u60 60) u117 117) u127 127)⟩⟩,⟨⟨⟨(R u84 Z179 84),Z6316,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u121 Z1277 121),Z7463,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u116 Z2602 116),(R Z4819 u93 93)⟩,⟨⟨Z482,Z6715,Z482,Z482⟩,⟨Z1650,(R Z7751 u28 28),Z1650,Z1650⟩,(R u121 Z2957 121),(R (R (R Z5404 u26 26) u50 50) u117 117)⟩,⟨⟨(R u71 Z739 71),(R Z6843 u28 28),(R u71 Z739 71),(R u71 Z739 71)⟩,Z1902,Z3503,(R (R Z5697 u50 50) u127 127)⟩,⟨⟨(R u84 Z1001 84),Z7082,(R u84 Z1001 84),(R u84 Z1001 84)⟩,(R u108 Z2177 108),(R Z4248 u60 60),Z5968⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u58 Z6041 58),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R (R Z1075 u87 87) u93 93) u117 117),(R Z7192 u28 28),(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,(R u108 (R u107 Z2276 107) 108),(R Z4468 u127 127)⟩,⟨⟨Z298,Z6440,Z298,Z298⟩,⟨Z1393,Z7580,Z1393,Z1393⟩,(R u116 (R u84 Z2707 84) 116),Z4953⟩,⟨⟨Z547,Z6756,Z547,Z547⟩,(R u65 Z1704 65),(R (R (R Z3232 u59 59) u61 61) u64 64),(R (R Z5505 u117 117) u127 127)⟩,⟨⟨Z794,Z6909,Z794,Z794⟩,Z1969,Z3691,(R (R Z5786 u42 42) u60 60)⟩⟩,⟨⟨⟨Z35,(R u58 Z6133 58),Z35,Z35⟩,⟨(R Z1128 u94 94),(R Z7256 u28 28),(R Z1128 u94 94),(R Z1128 u94 94)⟩,(R u107 Z2432 107),Z4624⟩,⟨⟨(R u71 Z366 71),Z6516,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1443,(R Z7643 u28 28),Z1443,Z1443⟩,Z2826,(R Z5218 u117 117)⟩,⟨⟨(R u108 Z591 108),Z6786,(R u108 Z591 108),(R u108 Z591 108)⟩,Z1765,Z3337,(R (R (R Z5575 u50 50) u60 60) u93 93)⟩,⟨⟨(R u65 Z847 65),(R Z6992 u28 28),(R u65 Z847 65),(R u65 Z847 65)⟩,Z2030,Z3854,(R Z5846 u127 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6252,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1219 84),Z7383,(R u84 Z1219 84),(R u84 Z1219 84)⟩,Z2500,(R Z4749 u60 60)⟩,⟨⟨Z440,(R u58 Z6597 58),Z440,Z440⟩,⟨(R (R Z1604 u87 87) u127 127),(R Z7733 u28 28),(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,(R u116 Z2910 116),(R Z5310 u60 60)⟩,⟨⟨Z663,(R Z6829 u28 28),Z663,Z663⟩,(R (R Z1843 u44 44) u52 52),Z3427,(R (R Z5649 u117 117) u127 127)⟩,⟨⟨Z907,Z7050,Z907,Z907⟩,Z2082,Z4020,(R u58 Z5890 58)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R u58 Z6329 58),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1328,Z7474,Z1328,Z1328⟩,(R u116 Z2642 116),(R Z4832 u50 50)⟩,⟨⟨Z486,(R Z6721 u28 28),Z486,Z486⟩,⟨(R Z1654 u94 94),(R Z7760 u28 28),(R Z1654 u94 94),(R Z1654 u94 94)⟩,(R u121 Z2961 121),(R (R Z5415 u26 26) u60 60)⟩,⟨⟨(R u71 Z746 71),Z6849,(R u71 Z746 71),(R u71 Z746 71)⟩,(R Z1922 u117 117),Z3594,(R Z5702 u117 117)⟩,⟨⟨(R u116 (R u84 Z1006 84) 116),(R Z7097 u28 28),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,(R u108 (R u107 Z2219 107) 108),(R Z4332 u42 42),Z5980⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z6060,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1082,Z7208,Z1082,Z1082⟩,(R u108 Z2294 108),(R Z4492 u50 50)⟩,⟨⟨(R u71 Z322 71),(R u58 Z6457 58),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u84 Z1425 84),(R Z7588 u28 28),(R u84 Z1425 84),(R u84 Z1425 84)⟩,(R u116 (R u84 Z2712 84) 116),Z4979⟩,⟨⟨Z573,Z6764,Z573,Z573⟩,Z1743,(R u126 Z3303 126),(R (R Z5515 u50 50) u93 93)⟩,⟨⟨Z800,Z6925,Z800,Z800⟩,(R Z1975 u110 110),Z3758,(R Z5822 u127 127)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z6172,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u23 (R u7 Z1139 7) 23),Z7273,(R u23 (R u7 Z1139 7) 23),(R u23 (R u7 Z1139 7) 23)⟩,(R Z2451 u127 127),Z4654⟩,⟨⟨(R u71 Z370 71),(R Z6544 u28 28),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R (R Z1472 u25 25) u30 30) u61 61),Z7655,(R (R (R Z1472 u25 25) u30 30) u61 61),(R (R (R Z1472 u25 25) u30 30) u61 61)⟩,(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R Z5234 u93 93) u127 127)⟩,⟨⟨(R (R Z620 u5 5) u15 15),(R Z6796 u28 28),(R (R Z620 u5 5) u15 15),(R (R Z620 u5 5) u15 15)⟩,(R (R (R Z1791 u3 3) u39 39) u43 43),Z3357,(R (R Z5580 u93 93) u127 127)⟩,⟨⟨(R (R Z887 u20 20) u50 50),(R Z6996 u28 28),(R (R Z887 u20 20) u50 50),(R (R Z887 u20 20) u50 50)⟩,Z2047,Z3875,(R (R Z5855 u50 50) u60 60)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z6268,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1225 84),(R Z7445 u28 28),(R u84 Z1225 84),(R u84 Z1225 84)⟩,(R u121 Z2542 121),(R (R Z4793 u26 26) u50 50)⟩,⟨⟨Z470,(R u58 Z6633 58),Z470,Z470⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z7738 u28 28),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,Z2920,(R (R Z5350 u26 26) u60 60)⟩,⟨⟨Z689,Z6833,Z689,Z689⟩,(R u108 Z1862 108),Z3443,(R (R Z5666 u42 42) u50 50)⟩,⟨⟨(R u23 Z928 23),Z7063,(R u23 Z928 23),(R u23 Z928 23)⟩,(R u121 Z2119 121),Z4030,(R u58 Z5918 58)⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u8 8),Z6360,(R (R Z268 u5 5) u8 8),(R (R Z268 u5 5) u8 8)⟩,⟨(R (R Z1340 u94 94) u122 122),(R Z7524 u28 28),(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,(R u116 Z2649 116),Z4852⟩,⟨⟨Z492,Z6732,Z492,Z492⟩,⟨Z1659,Z7775,Z1659,Z1659⟩,(R u121 (R u107 Z3047 107) 121),(R (R Z5425 u50 50) u93 93)⟩,⟨⟨Z754,Z6857,Z754,Z754⟩,Z1928,Z3620,(R (R Z5715 u42 42) u60 60)⟩,⟨⟨(R u116 (R u84 Z1012 84) 116),(R Z7118 u28 28),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,(R u108 (R u107 Z2223 107) 108),(R Z4364 u60 60),(R Z5992 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u58 Z6081 58),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1108,Z7240,Z1108,Z1108⟩,Z2336,(R Z4548 u60 60)⟩,⟨⟨(R u71 Z329 71),Z6476,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u84 Z1431 84),(R Z7592 u28 28),(R u84 Z1431 84),(R u84 Z1431 84)⟩,(R (R (R Z2741 u49 49) u54 54) u61 61),Z4995⟩,⟨⟨(R u108 Z579 108),Z6771,(R u108 Z579 108),(R u108 Z579 108)⟩,Z1756,(R Z3315 u127 127),(R Z5537 u93 93)⟩,⟨⟨Z806,Z6939,Z806,Z806⟩,(R u71 Z2012 71),Z3806,(R Z5831 u127 127)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z6192,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u23 (R u7 Z1146 7) 23),Z7299,(R u23 (R u7 Z1146 7) 23),(R u23 (R u7 Z1146 7) 23)⟩,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R Z4716 u60 60) u117 117)⟩,⟨⟨(R u1 Z398 1),(R Z6560 u28 28),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1557,(R Z7690 u28 28),Z1557,Z1557⟩,(R (R (R Z2877 u87 87) u117 117) u127 127),(R Z5266 u60 60)⟩,⟨⟨(R Z646 u93 93),Z6809,(R Z646 u93 93),(R Z646 u93 93)⟩,(R u107 Z1805 107),Z3376,(R (R (R Z5586 u60 60) u93 93) u127 127)⟩,⟨⟨(R u84 Z894 84),Z7013,(R u84 Z894 84),(R u84 Z894 84)⟩,Z2058,Z3884,(R (R Z5864 u60 60) u117 117)⟩⟩,⟨⟨⟨(R (R (R Z162 u3 3) u8 8) u20 20),Z6300,(R (R (R Z162 u3 3) u8 8) u20 20),(R (R (R Z162 u3 3) u8 8) u20 20)⟩,⟨(R u121 Z1265 121),(R Z7452 u28 28),(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R u116 Z2587 116),(R Z4812 u127 127)⟩,⟨⟨Z478,Z6672,Z478,Z478⟩,⟨Z1638,(R Z7743 u28 28),Z1638,Z1638⟩,Z2924,(R (R Z5374 u26 26) u42 42)⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z6839 u28 28),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,(R (R Z1893 u5 5) u39 39),Z3470,(R Z5691 u60 60)⟩,⟨⟨(R Z969 u87 87),Z7073,(R Z969 u87 87),(R Z969 u87 87)⟩,(R u121 Z2126 121),(R Z4048 u127 127),Z5956⟩⟩,⟨⟨⟨Z288,Z6404,Z288,Z288⟩,⟨Z1372,Z7541,Z1372,Z1372⟩,(R u116 Z2694 116),(R Z4883 u50 50)⟩,⟨⟨(R (R (R Z518 u3 3) u15 15) u43 43),(R Z6738 u28 28),(R (R (R Z518 u3 3) u15 15) u43 43),(R (R (R Z518 u3 3) u15 15) u43 43)⟩,⟨(R u65 Z1689 65),Z7800,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u116 (R u108 Z3114 108) 116),Z5435⟩,⟨⟨Z774,Z6864,Z774,Z774⟩,Z1953,Z3647,(R Z5750 u60 60)⟩,⟨⟨(R u116 (R u84 Z1016 84) 116),(R Z7128 u28 28),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,(R u107 Z2241 107),(R Z4396 u93 93),(R u58 Z6001 58)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z6020,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u23 Z1038 23),Z7149,(R u23 Z1038 23),(R u23 Z1038 23)⟩,(R u108 (R u107 Z2273 107) 108),(R (R Z4420 u93 93) u127 127)⟩,⟨⟨Z295,Z6424,Z295,Z295⟩,⟨Z1390,Z7567,Z1390,Z1390⟩,(R u116 (R u84 Z2702 84) 116),(R Z4935 u60 60)⟩,⟨⟨(R u107 Z538 107),Z6751,(R u107 Z538 107),(R u107 Z538 107)⟩,(R u65 Z1700 65),(R u126 Z3197 126),(R Z5466 u42 42)⟩,⟨⟨Z787,Z6892,Z787,Z787⟩,Z1962,Z3670,(R (R (R Z5777 u42 42) u50 50) u60 60)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z6120,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1124 u94 94),(R Z7250 u28 28),(R Z1124 u94 94),(R Z1124 u94 94)⟩,Z2401,(R Z4578 u42 42)⟩,⟨⟨(R u71 Z363 71),Z6504,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u84 Z1437 84),Z7618,(R u84 Z1437 84),(R u84 Z1437 84)⟩,(R u126 Z2816 126),(R (R Z5206 u26 26) u60 60)⟩,⟨⟨(R u108 Z587 108),Z6782,(R u108 Z587 108),(R u108 Z587 108)⟩,Z1761,Z3322,(R (R Z5565 u93 93) u127 127)⟩,⟨⟨(R u1 Z814 1),(R Z6972 u28 28),(R u1 Z814 1),(R u1 Z814 1)⟩,(R u71 Z2021 71),Z3830,(R (R Z5841 u50 50) u60 60)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z6244,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u23 Z1191 23),(R Z7353 u28 28),(R u23 Z1191 23),(R u23 Z1191 23)⟩,(R u108 Z2497 108),Z4739⟩,⟨⟨(R u65 Z424 65),Z6580,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1600 u87 87) u93 93),Z7712,(R (R Z1600 u87 87) u93 93),(R (R Z1600 u87 87) u93 93)⟩,(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z5303 u117 117)⟩,⟨⟨Z653,Z6815,Z653,Z653⟩,Z1822,Z3422,(R (R Z5641 u50 50) u60 60)⟩,⟨⟨(R u84 Z904 84),(R Z7043 u28 28),(R u84 Z904 84),(R u84 Z904 84)⟩,Z2078,(R Z3996 u93 93),(R (R Z5872 u60 60) u127 127)⟩⟩,⟨⟨⟨Z189,(R u58 Z6317 58),Z189,Z189⟩,⟨(R Z1282 u93 93),Z7465,(R Z1282 u93 93),(R Z1282 u93 93)⟩,(R Z2611 u122 122),(R (R Z4822 u93 93) u117 117)⟩,⟨⟨Z483,Z6716,Z483,Z483⟩,⟨Z1651,(R Z7753 u28 28),Z1651,Z1651⟩,(R u121 Z2958 121),(R (R (R Z5406 u26 26) u50 50) u60 60)⟩,⟨⟨(R u71 Z740 71),(R Z6845 u28 28),(R u71 Z740 71),(R u71 Z740 71)⟩,Z1908,Z3505,(R Z5698 u117 117)⟩,⟨⟨(R u84 Z1002 84),Z7084,(R u84 Z1002 84),(R u84 Z1002 84)⟩,(R (R Z2187 u110 110) u122 122),(R (R Z4274 u26 26) u42 42),(R u58 Z5969 58)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z6048,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1076,Z7194,Z1076,Z1076⟩,(R u108 (R u107 Z2277 107) 108),(R Z4474 u42 42)⟩,⟨⟨(R u71 Z318 71),Z6448,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1421,Z7581,Z1421,Z1421⟩,(R u116 (R u84 Z2708 84) 116),(R Z4965 u127 127)⟩,⟨⟨Z548,Z6759,Z548,Z548⟩,Z1706,(R (R (R Z3233 u59 59) u61 61) u64 64),(R (R Z5508 u60 60) u127 127)⟩,⟨⟨Z796,Z6910,Z796,Z796⟩,(R Z1971 u110 110),Z3696,(R (R (R Z5788 u42 42) u60 60) u127 127)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z6136,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u23 (R u7 Z1132 7) 23),Z7265,(R u23 (R u7 Z1132 7) 23),(R u23 (R u7 Z1132 7) 23)⟩,(R u107 Z2434 107),Z4632⟩,⟨⟨(R u71 Z367 71),Z6524,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1461,(R Z7645 u28 28),Z1461,Z1461⟩,Z2827,(R Z5221 u127 127)⟩,⟨⟨Z593,Z6787,Z593,Z593⟩,(R (R (R Z1787 u3 3) u39 39) u43 43),Z3351,(R (R (R Z5576 u50 50) u93 93) u127 127)⟩,⟨⟨(R u65 Z849 65),(R Z6993 u28 28),(R u65 Z849 65),(R u65 Z849 65)⟩,Z2041,Z3861,(R Z5850 u60 60)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z6256 u28 28),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1220 84),Z7416,(R u84 Z1220 84),(R u84 Z1220 84)⟩,(R Z2504 u110 110),(R Z4770 u93 93)⟩,⟨⟨(R Z461 u26 26),Z6600,(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R (R (R Z1605 u87 87) u93 93) u127 127),(R Z7734 u28 28),(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R (R Z1605 u87 87) u93 93) u127 127)⟩,(R u116 Z2911 116),(R (R Z5323 u26 26) u117 117)⟩,⟨⟨Z679,Z6830,Z679,Z679⟩,(R u116 (R u108 Z1858 108) 116),Z3428,(R (R Z5652 u60 60) u127 127)⟩,⟨⟨Z908,Z7059,Z908,Z908⟩,(R u121 (R u107 Z2112 107) 121),Z4022,(R u58 Z5902 58)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z6348,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1336 u94 94) u122 122),Z7480,(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,(R u116 Z2645 116),(R Z4836 u60 60)⟩,⟨⟨Z487,Z6723,Z487,Z487⟩,⟨(R Z1655 u94 94),(R Z7762 u28 28),(R Z1655 u94 94),(R Z1655 u94 94)⟩,(R u121 Z2962 121),(R (R (R Z5417 u26 26) u60 60) u127 127)⟩,⟨⟨(R u71 Z748 71),Z6851,(R u71 Z748 71),(R u71 Z748 71)⟩,(R Z1923 u117 117),Z3613,(R (R Z5704 u117 117) u127 127)⟩,⟨⟨(R u116 (R u84 Z1009 84) 116),Z7100,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,(R u108 (R u107 Z2220 107) 108),Z4342,Z5984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z6064 u28 28),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1088,Z7219,Z1088,Z1088⟩,Z2295,(R Z4506 u60 60)⟩,⟨⟨(R u71 Z324 71),Z6460,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1426,(R Z7589 u28 28),Z1426,Z1426⟩,(R u116 Z2713 116),(R Z4985 u50 50)⟩,⟨⟨Z575,Z6766,Z575,Z575⟩,Z1744,(R u126 Z3304 126),(R (R Z5517 u93 93) u117 117)⟩,⟨⟨Z803,Z6927,Z803,Z803⟩,(R Z1976 u110 110),Z3762,(R (R Z5826 u50 50) u60 60)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z6176,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u23 (R u7 Z1141 7) 23),Z7275,(R u23 (R u7 Z1141 7) 23),(R u23 (R u7 Z1141 7) 23)⟩,Z2454,(R Z4666 u60 60)⟩,⟨⟨Z387,(R Z6548 u28 28),Z387,Z387⟩,⟨Z1553,Z7659,Z1553,Z1553⟩,(R (R Z2874 u87 87) u117 117),(R Z5243 u117 117)⟩,⟨⟨(R (R Z621 u5 5) u15 15),Z6806,(R (R Z621 u5 5) u15 15),(R (R Z621 u5 5) u15 15)⟩,(R u107 Z1793 107),Z3372,(R (R Z5581 u93 93) u117 117)⟩,⟨⟨(R (R (R Z888 u20 20) u26 26) u50 50),(R Z7000 u28 28),(R (R (R Z888 u20 20) u26 26) u50 50),(R (R (R Z888 u20 20) u26 26) u50 50)⟩,(R (R Z2053 u8 8) u39 39),Z3880,(R (R (R Z5858 u50 50) u60 60) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z6272,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1226 84),(R Z7446 u28 28),(R u84 Z1226 84),(R u84 Z1226 84)⟩,(R u121 Z2547 121),(R (R Z4797 u26 26) u60 60)⟩,⟨⟨Z472,Z6636,Z472,Z472⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z7740 u28 28),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R u116 Z2921 116),(R (R Z5357 u26 26) u50 50)⟩,⟨⟨(R Z699 u94 94),Z6834,(R Z699 u94 94),(R Z699 u94 94)⟩,(R u116 (R u108 Z1864 108) 116),Z3445,(R Z5669 u42 42)⟩,⟨⟨(R u23 Z935 23),Z7069,(R u23 Z935 23),(R u23 Z935 23)⟩,(R u121 (R u107 Z2121 107) 121),Z4038,(R u58 Z5926 58)⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u8 8),(R Z6364 u28 28),(R (R Z269 u5 5) u8 8),(R (R Z269 u5 5) u8 8)⟩,⟨Z1341,(R Z7526 u28 28),Z1341,Z1341⟩,Z2658,(R Z4853 u50 50)⟩,⟨⟨Z493,Z6733,Z493,Z493⟩,⟨(R u1 Z1663 1),Z7777,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u121 (R u107 Z3058 107) 121),(R (R Z5427 u93 93) u117 117)⟩,⟨⟨Z758,Z6858,Z758,Z758⟩,Z1931,Z3642,(R Z5736 u60 60)⟩,⟨⟨(R u84 Z1013 84),Z7121,(R u84 Z1013 84),(R u84 Z1013 84)⟩,(R u108 (R u107 Z2224 107) 108),(R Z4368 u127 127),Z5996⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z6100,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1114,Z7241,Z1114,Z1114⟩,(R Z2342 u110 110),(R Z4562 u42 42)⟩,⟨⟨(R u71 Z331 71),Z6484,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1432,(R Z7596 u28 28),Z1432,Z1432⟩,(R u126 Z2809 126),(R Z5036 u50 50)⟩,⟨⟨(R u108 Z581 108),Z6774,(R u108 Z581 108),(R u108 Z581 108)⟩,Z1757,Z3317,(R (R Z5538 u93 93) u117 117)⟩,⟨⟨Z807,Z6941,Z807,Z807⟩,(R u71 Z2013 71),Z3823,(R Z5832 u117 117)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z6200,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u23 (R u7 Z1148 7) 23),Z7300,(R u23 (R u7 Z1148 7) 23),(R u23 (R u7 Z1148 7) 23)⟩,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R Z4720 u117 117) u127 127)⟩,⟨⟨(R u65 Z415 65),(R u58 (R Z6565 u28 28) 58),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u23 Z1558 23),(R Z7692 u28 28),(R u23 Z1558 23),(R u23 Z1558 23)⟩,Z2878,(R (R Z5271 u42 42) u50 50)⟩,⟨⟨(R Z649 u93 93),Z6810,(R Z649 u93 93),(R Z649 u93 93)⟩,(R u107 Z1808 107),Z3380,(R Z5597 u127 127)⟩,⟨⟨Z899,Z7016,Z899,Z899⟩,Z2070,Z3886,(R Z5866 u60 60)⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u8 8),Z6304,(R (R Z163 u3 3) u8 8),(R (R Z163 u3 3) u8 8)⟩,⟨(R u121 Z1270 121),Z7456,(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R u116 Z2589 116),(R Z4813 u93 93)⟩,⟨⟨Z479,Z6688,Z479,Z479⟩,⟨Z1640,(R Z7745 u28 28),Z1640,Z1640⟩,Z2928,(R (R (R Z5376 u26 26) u42 42) u50 50)⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z6840 u28 28),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,(R (R Z1894 u5 5) u39 39),Z3471,(R (R Z5694 u50 50) u117 117)⟩,⟨⟨(R u84 Z997 84),Z7074,(R u84 Z997 84),(R u84 Z997 84)⟩,(R u121 Z2128 121),(R Z4116 u60 60),(R u58 Z5957 58)⟩⟩,⟨⟨⟨Z290,Z6408,Z290,Z290⟩,⟨Z1373,Z7543,Z1373,Z1373⟩,(R u116 (R u84 Z2696 84) 116),Z4886⟩,⟨⟨(R (R (R Z519 u3 3) u15 15) u43 43),Z6740,(R (R (R Z519 u3 3) u15 15) u43 43),(R (R (R Z519 u3 3) u15 15) u43 43)⟩,⟨(R u65 Z1692 65),Z7809,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u108 Z3116 108),(R Z5437 u50 50)⟩,⟨⟨Z777,Z6869,Z777,Z777⟩,Z1954,Z3651,(R (R Z5752 u60 60) u127 127)⟩,⟨⟨(R u84 Z1017 84),(R Z7130 u28 28),(R u84 Z1017 84),(R u84 Z1017 84)⟩,(R u108 (R u107 Z2269 107) 108),(R (R Z4406 u93 93) u117 117),Z6004⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R u58 Z6029 58),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R (R Z1073 u87 87) u93 93) u117 117),Z7155,(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,(R u108 (R u107 Z2274 107) 108),Z4426⟩,⟨⟨Z296,Z6428,Z296,Z296⟩,⟨Z1391,(R Z7568 u28 28),Z1391,Z1391⟩,(R u116 Z2703 116),(R (R Z4950 u26 26) u60 60)⟩,⟨⟨Z540,Z6753,Z540,Z540⟩,(R u65 Z1701 65),(R u126 Z3201 126),(R Z5487 u127 127)⟩,⟨⟨Z788,Z6894,Z788,Z788⟩,Z1963,Z3689,(R (R (R Z5778 u42 42) u50 50) u127 127)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z6124,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1126 u94 94),(R Z7252 u28 28),(R Z1126 u94 94),(R Z1126 u94 94)⟩,Z2404,(R (R Z4582 u42 42) u60 60)⟩,⟨⟨(R u71 Z364 71),Z6508,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u84 Z1438 84),Z7636,(R u84 Z1438 84),(R u84 Z1438 84)⟩,(R u126 Z2818 126),(R Z5208 u93 93)⟩,⟨⟨(R u108 Z588 108),(R Z6783 u28 28),(R u108 Z588 108),(R u108 Z588 108)⟩,Z1762,Z3327,(R (R Z5566 u50 50) u93 93)⟩,⟨⟨(R u65 Z843 65),Z6983,(R u65 Z843 65),(R u65 Z843 65)⟩,(R u71 Z2022 71),Z3831,(R (R Z5842 u50 50) u127 127)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u58 Z6245 58),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1197,(R Z7355 u28 28),Z1197,Z1197⟩,(R u108 Z2498 108),(R Z4741 u42 42)⟩,⟨⟨(R u65 Z427 65),(R u58 Z6581 58),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R Z1601 u87 87) u93 93) u127 127),Z7713,(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127)⟩,(R u116 Z2905 116),(R Z5307 u117 117)⟩,⟨⟨Z654,Z6817,Z654,Z654⟩,Z1825,Z3424,(R (R Z5642 u50 50) u127 127)⟩,⟨⟨(R u84 Z905 84),Z7046,(R u84 Z905 84),(R u84 Z905 84)⟩,Z2079,Z4006,(R u58 Z5874 58)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R u58 Z6321 58),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1317,Z7469,Z1317,Z1317⟩,Z2613,(R Z4823 u93 93)⟩,⟨⟨Z484,Z6718,Z484,Z484⟩,⟨Z1652,(R Z7754 u28 28),Z1652,Z1652⟩,(R u121 Z2959 121),(R (R Z5410 u26 26) u60 60)⟩,⟨⟨(R u71 Z742 71),(R Z6847 u28 28),(R u71 Z742 71),(R u71 Z742 71)⟩,(R Z1920 u117 117),Z3547,Z5699⟩,⟨⟨(R u116 (R u84 Z1003 84) 116),Z7088,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,(R u108 (R u107 Z2216 107) 108),(R (R Z4308 u26 26) u60 60),Z5972⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6052,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1077,Z7195,Z1077,Z1077⟩,(R u108 (R u107 Z2278 107) 108),(R Z4476 u42 42)⟩,⟨⟨(R u71 Z319 71),Z6452,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u84 Z1422 84),Z7582,(R u84 Z1422 84),(R u84 Z1422 84)⟩,(R u116 (R u84 Z2710 84) 116),(R Z4966 u93 93)⟩,⟨⟨Z551,Z6761,Z551,Z551⟩,Z1712,(R (R (R Z3234 u59 59) u61 61) u64 64),(R Z5509 u93 93)⟩,⟨⟨Z798,Z6923,Z798,Z798⟩,(R Z1972 u110 110),Z3738,(R Z5819 u117 117)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u58 Z6141 58),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u23 (R u7 Z1135 7) 23),Z7267,(R u23 (R u7 Z1135 7) 23),(R u23 (R u7 Z1135 7) 23)⟩,(R u107 Z2438 107),(R Z4636 u117 117)⟩,⟨⟨(R u71 Z368 71),Z6532,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R (R Z1469 u25 25) u30 30) u61 61),(R Z7647 u28 28),(R (R (R Z1469 u25 25) u30 30) u61 61),(R (R (R Z1469 u25 25) u30 30) u61 61)⟩,Z2830,(R Z5222 u93 93)⟩,⟨⟨Z599,Z6788,Z599,Z599⟩,(R (R Z1788 u3 3) u39 39),Z3352,(R (R Z5577 u93 93) u117 117)⟩,⟨⟨(R u65 Z854 65),(R Z6994 u28 28),(R u65 Z854 65),(R u65 Z854 65)⟩,Z2042,Z3866,(R Z5851 u127 127)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u58 Z6257 58),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1221 84),Z7435,(R u84 Z1221 84),(R u84 Z1221 84)⟩,(R u121 Z2535 121),(R Z4778 u50 50)⟩,⟨⟨(R Z462 u42 42),(R u58 Z6609 58),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1606,(R Z7735 u28 28),Z1606,Z1606⟩,Z2914,(R (R Z5325 u26 26) u60 60)⟩,⟨⟨Z680,Z6831,Z680,Z680⟩,(R u108 Z1859 108),Z3430,(R Z5657 u50 50)⟩,⟨⟨Z909,Z7060,Z909,Z909⟩,(R u121 Z2115 121),Z4024,(R u58 Z5906 58)⟩⟩,⟨⟨⟨Z247,Z6352,Z247,Z247⟩,⟨(R (R Z1337 u94 94) u122 122),Z7494,(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,(R u116 Z2646 116),(R Z4837 u127 127)⟩,⟨⟨Z488,Z6725,Z488,Z488⟩,⟨(R Z1656 u94 94),Z7769,(R Z1656 u94 94),(R Z1656 u94 94)⟩,(R u121 Z2963 121),(R Z5419 u93 93)⟩,⟨⟨(R u71 Z749 71),Z6853,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1924,Z3618,(R Z5705 u60 60)⟩,⟨⟨(R u84 Z1010 84),Z7102,(R u84 Z1010 84),(R u84 Z1010 84)⟩,(R u108 (R u107 Z2221 107) 108),Z4350,Z5988⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u58 Z6065 58),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1103,Z7220,Z1103,Z1103⟩,Z2310,(R Z4516 u42 42)⟩,⟨⟨(R u71 Z326 71),Z6468,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u84 Z1428 84),(R Z7590 u28 28),(R u84 Z1428 84),(R u84 Z1428 84)⟩,Z2735,(R Z4989 u60 60)⟩,⟨⟨(R u108 Z576 108),Z6768,(R u108 Z576 108),(R u108 Z576 108)⟩,Z1746,(R u126 Z3305 126),(R (R Z5519 u60 60) u93 93)⟩,⟨⟨Z804,Z6937,Z804,Z804⟩,(R u71 Z2007 71),Z3763,(R Z5828 u117 117)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z6184,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u23 (R u7 Z1143 7) 23),Z7284,(R u23 (R u7 Z1143 7) 23),(R u23 (R u7 Z1143 7) 23)⟩,Z2463,(R (R Z4688 u50 50) u60 60)⟩,⟨⟨(R u1 Z389 1),(R u58 (R Z6549 u28 28) 58),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1554,Z7672,Z1554,Z1554⟩,(R (R (R Z2875 u87 87) u117 117) u127 127),(R Z5245 u60 60)⟩,⟨⟨Z629,Z6807,Z629,Z629⟩,Z1794,Z3373,(R (R (R Z5582 u60 60) u93 93) u117 117)⟩,⟨⟨(R u84 Z891 84),Z7004,(R u84 Z891 84),(R u84 Z891 84)⟩,(R (R Z2054 u8 8) u39 39),Z3881,(R (R Z5860 u50 50) u60 60)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z6276,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1228,(R Z7448 u28 28),Z1228,Z1228⟩,(R u121 Z2548 121),(R Z4799 u93 93)⟩,⟨⟨Z473,Z6652,Z473,Z473⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z7741 u28 28),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R u116 Z2922 116),(R (R Z5361 u26 26) u60 60)⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z6836,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,Z1871,Z3449,(R Z5681 u50 50)⟩,⟨⟨(R (R Z941 u3 3) u20 20),Z7071,(R (R Z941 u3 3) u20 20),(R (R Z941 u3 3) u20 20)⟩,(R u121 (R u107 Z2123 107) 121),(R Z4042 u60 60),(R u58 Z5930 58)⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u8 8),Z6368,(R (R Z270 u5 5) u8 8),(R (R Z270 u5 5) u8 8)⟩,⟨Z1358,(R Z7530 u28 28),Z1358,Z1358⟩,Z2665,Z4856⟩,⟨⟨(R (R Z514 u3 3) u15 15),Z6735,(R (R Z514 u3 3) u15 15),(R (R Z514 u3 3) u15 15)⟩,⟨(R u1 Z1666 1),Z7781,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u121 Z3059 121),(R (R Z5429 u60 60) u93 93)⟩,⟨⟨Z770,Z6860,Z770,Z770⟩,Z1937,Z3644,(R (R Z5741 u50 50) u60 60)⟩,⟨⟨(R u116 (R u84 Z1014 84) 116),Z7122,(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,(R u108 (R u107 Z2225 107) 108),(R Z4376 u93 93),(R u58 Z5997 58)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z6104,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1115,Z7243,Z1115,Z1115⟩,(R Z2344 u110 110),(R Z4564 u42 42)⟩,⟨⟨(R (R u71 Z333 71) u87 87),Z6492,(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨Z1433,Z7605,Z1433,Z1433⟩,(R u126 Z2812 126),(R Z5040 u60 60)⟩,⟨⟨(R u108 Z582 108),Z6778,(R u108 Z582 108),(R u108 Z582 108)⟩,Z1758,Z3318,(R (R Z5541 u93 93) u127 127)⟩,⟨⟨Z808,Z6950,Z808,Z808⟩,(R u71 Z2016 71),Z3826,(R Z5836 u127 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z6232,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u23 (R u7 Z1149 7) 23),Z7302,(R u23 (R u7 Z1149 7) 23),(R u23 (R u7 Z1149 7) 23)⟩,(R u108 Z2485 108),(R Z4722 u60 60)⟩,⟨⟨(R u65 Z418 65),(R Z6568 u28 28),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1560,Z7700,Z1560,Z1560⟩,Z2888,(R Z5292 u50 50)⟩,⟨⟨(R Z650 u93 93),Z6811,(R Z650 u93 93),(R Z650 u93 93)⟩,Z1814,Z3412,(R Z5631 u127 127)⟩,⟨⟨(R u84 Z901 84),Z7022,(R u84 Z901 84),(R u84 Z901 84)⟩,Z2071,Z3976,(R (R Z5868 u60 60) u127 127)⟩⟩,⟨⟨⟨(R (R (R Z164 u3 3) u8 8) u20 20),Z6308,(R (R (R Z164 u3 3) u8 8) u20 20),(R (R (R Z164 u3 3) u8 8) u20 20)⟩,⟨(R u121 Z1271 121),Z7460,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u116 Z2590 116),(R Z4815 u93 93)⟩,⟨⟨Z480,Z6708,Z480,Z480⟩,⟨Z1642,(R Z7747 u28 28),Z1642,Z1642⟩,(R u121 Z2954 121),(R (R (R Z5380 u26 26) u42 42) u60 60)⟩,⟨⟨(R u71 Z733 71),(R Z6841 u28 28),(R u71 Z733 71),(R u71 Z733 71)⟩,Z1898,Z3472,(R Z5695 u50 50)⟩,⟨⟨(R u84 Z998 84),Z7075,(R u84 Z998 84),(R u84 Z998 84)⟩,(R u108 Z2164 108),(R Z4200 u93 93),Z5960⟩⟩,⟨⟨⟨Z292,(R Z6412 u28 28),Z292,Z292⟩,⟨Z1384,Z7547,Z1384,Z1384⟩,(R u116 Z2698 116),(R Z4887 u60 60)⟩,⟨⟨(R u107 Z526 107),Z6741,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R u65 Z1694 65),Z7824,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u116 (R u108 Z3117 108) 116),(R Z5439 u117 117)⟩,⟨⟨(R (R Z779 u8 8) u15 15),Z6882,(R (R Z779 u8 8) u15 15),(R (R Z779 u8 8) u15 15)⟩,Z1956,Z3654,(R (R Z5774 u42 42) u50 50)⟩,⟨⟨Z1023,(R Z7132 u28 28),Z1023,Z1023⟩,(R u108 (R u107 Z2270 107) 108),(R (R Z4408 u93 93) u117 117),Z6008⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18807 ok18807)
