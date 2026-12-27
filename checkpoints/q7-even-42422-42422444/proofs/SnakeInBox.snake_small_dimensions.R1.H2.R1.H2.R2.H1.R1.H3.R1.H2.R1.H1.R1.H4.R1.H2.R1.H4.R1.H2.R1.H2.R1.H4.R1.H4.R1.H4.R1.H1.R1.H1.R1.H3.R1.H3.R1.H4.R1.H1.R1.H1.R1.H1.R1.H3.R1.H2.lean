import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s34447 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457387) (lf 108861986488346) (lf 57349)) (node (lf 53330676293657) (lf 8412535036313332006936) (lf 53330676293657) (lf 53330676293657)) (node (lf 9445602264933595480224) (lf 1080963973644107830) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 13208400242012121219142) (lf 1130507970812559392) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 13490004101) (lf 963856091493089308) (lf 7674755355251759988778) (lf 13490004101)) (node (lf 11208532105) (lf 8855256896282189807644) (lf 11208532105) (lf 11208532105)) (node (lf 13490512009) (lf 8412697192288196706376) (lf 13490512009) (lf 13490512009)) (node (lf 1085498367919390896) (lf 1130534363252768862) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 14027071633) (lf 1116992772206690358) (lf 14027071633) (lf 14027071633)) (node (lf 35737416622125) (lf 864785691555921964) (lf 35737416622125) (lf 35737416622125)) (node (lf 1080978823360086160) (lf 1080981565830070358) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 3195139) (lf 6272586616372495335436) (lf 3195139) (lf 3195139))) (node (node (lf 10268893321) (lf 117656804900950) (lf 10268893321) (lf 10268893321)) (node (lf 16711606453) (lf 98964502839348) (lf 16711606453) (lf 16711606453)) (node (lf 745549) (lf 1130512367248523272) (lf 745549) (lf 745549)) (node (lf 3391789) (lf 104463537258516) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1597573) (lf 3408249) (lf 7453340377673756033056) (lf 1597573)) (node (lf 12013838499) (lf 1035911484024651800) (lf 12013838499) (lf 12013838499)) (node (lf 1613893) (lf 1026926274868248640) (lf 1613893) (lf 1613893)) (node (lf 1630363545429098570) (lf 1130496976098770982) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 81000834017453136196747268) (lf 94567328907308) (lf 108864402407486) (lf 81000834017453136196747268)) (node (lf 95669055742090) (lf 900805693824106524) (lf 95669055742090) (lf 95669055742090)) (node (lf 119860593516682) (lf 1035937873914544200) (lf 119860593516682) (lf 119860593516682)) (node (lf 1859795) (lf 7305604282303086018568) (lf 1859795) (lf 1859795))) (node (node (lf 14161240211) (lf 1035933474257108999) (lf 14161240211) (lf 14161240211)) (node (lf 12953460909) (lf 8043744281021662281772) (lf 12953460909) (lf 12953460909)) (node (lf 14698569875) (lf 8486529214475047567450) (lf 14698569875) (lf 14698569875)) (node (lf 3293449) (lf 90169349013516) (lf 3293449) (lf 3293449))) (node (node (lf 120407060603027) (lf 126452897726560) (lf 120407060603027) (lf 120407060603027)) (node (lf 3422904347) (lf 1116991672091082804) (lf 3422904347) (lf 3422904347)) (node (lf 69825364418591) (lf 1130514566540247052) (lf 69825364418591) (lf 69825364418591)) (node (lf 3522871) (lf 87970996813846) (lf 3522871) (lf 3522871)))) (node (node (node (lf 4630585349) (lf 9060483083) (lf 122056528871456) (lf 4630585349)) (node (lf 12148056227) (lf 83569998037016) (lf 12148056227) (lf 12148056227)) (node (lf 47834058006599) (lf 1035933474257371200) (lf 47834058006599) (lf 47834058006599)) (node (lf 69826572574767) (lf 1130525563669954602) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 385055) (lf 981883684142137396) (lf 122059079008326) (lf 385055)) (node (lf 130304007577741) (lf 981870487116922908) (lf 130304007577741) (lf 130304007577741)) (node (lf 5302214727) (lf 1035947767908483148) (lf 5302214727) (lf 5302214727)) (node (lf 16712130775) (lf 7305703361494888349704) (lf 16712130775) (lf 16712130775))) (node (node (lf 6641530511650192507012) (lf 1035937874518523976) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12148170899) (lf 1080958476085968940) (lf 12148170899) (lf 12148170899)) (node (lf 14967038103) (lf 136347495776352) (lf 14967038103) (lf 14967038103)) (node (lf 3162391) (lf 7453367388276404027404) (lf 3162391) (lf 3162391))) (node (node (lf 88521223397517) (lf 126452897923174) (lf 88521223397517) (lf 88521223397517)) (node (lf 8523358271) (lf 900819989488533558) (lf 8523358271) (lf 8523358271)) (node (lf 6913040483) (lf 1130525562193559572) (lf 6913040483) (lf 6913040483)) (node (lf 3211591) (lf 8191246163922941165590) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13221798021) (lf 1035911486239457304) (lf 108862791794726) (lf 13221798021)) (node (lf 1368103) (lf 774704904257503260) (lf 1368103) (lf 1368103)) (node (lf 8486466154191170060422) (lf 1080969472141819968) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1080995317645164718) (lf 1130534361105285182) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 3288473613) (lf 900819990092513334) (lf 3288473613) (lf 3288473613)) (node (lf 7449468971) (lf 810742496027377708) (lf 7449468971) (lf 7449468971)) (node (lf 8781650092566125297862) (lf 1117019159478976588) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2056381) (lf 8191291192222633558024) (lf 2056381) (lf 2056381))) (node (node (lf 963870385950048390) (lf 9329000524) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 30239992635415) (lf 864790092957876276) (lf 30239992635415) (lf 30239992635415)) (node (lf 136353804779672) (lf 1117019159881777254) (lf 136353804779672) (lf 136353804779672)) (node (lf 3244321) (lf 7010456383720266088468) (lf 3244321) (lf 3244321))) (node (node (lf 4228112411) (lf 702645111196188696) (lf 4228112411) (lf 4228112411)) (node (lf 35738356162593) (lf 8412697182392592056374) (lf 35738356162593) (lf 35738356162593)) (node (lf 195719848296484) (lf 1130493676758532122) (lf 195719848296484) (lf 195719848296484)) (node (lf 3277151) (lf 7674566195271317061658) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 548869) (lf 3309935) (lf 114359544709146) (lf 548869)) (node (lf 87046201075363972919820304) (lf 8486367048604578218008) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 5570601027) (lf 1080963974583681078) (lf 5570601027) (lf 5570601027)) (node (lf 127008828350631) (lf 1130525562998865952) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 352267) (lf 85771235885084) (lf 114360618450986) (lf 352267)) (node (lf 11879620745) (lf 864776895462899740) (lf 11879620745) (lf 11879620745)) (node (lf 14027399305) (lf 9150566955237920948296) (lf 14027399305) (lf 14027399305)) (node (lf 974947) (lf 76974940848136) (lf 974947) (lf 974947))) (node (node (lf 1543675923) (lf 900825487650652224) (lf 1543675923) (lf 1543675923)) (node (lf 62125695672337) (lf 864785693569187884) (lf 62125695672337) (lf 62125695672337)) (node (lf 6107619411) (lf 1026938369899003990) (lf 6107619411) (lf 6107619411)) (node (lf 3293443) (lf 7674539165976971395084) (lf 3293443) (lf 3293443))) (node (node (lf 10805780629) (lf 119856096346202) (lf 10805780629) (lf 10805780629)) (node (lf 1499289) (lf 981883681256456244) (lf 1499289) (lf 1499289)) (node (lf 630813) (lf 16845438984) (lf 630813) (lf 630813)) (node (lf 3211569) (lf 7674755343157132083220) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1597575) (lf 3506553) (lf 7453367399271520305184) (lf 1597575)) (node (lf 15235080355) (lf 83571340050456) (lf 15235080355) (lf 15235080355)) (node (lf 11953940559313576148996) (lf 1116998268757835840) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16175177957) (lf 1130512369261789222) (lf 16175177957) (lf 16175177957))) (node (node (lf 702640716170477700) (lf 1116987274916986924) (lf 111063425695806) (lf 702640716170477700)) (node (lf 26941055131685) (lf 963856087936237596) (lf 26941055131685) (lf 26941055131685)) (node (lf 5436448843) (lf 9150666034429723279432) (lf 5436448843) (lf 5436448843)) (node (lf 2023543) (lf 7305631303900850290696) (lf 2023543) (lf 2023543))) (node (node (lf 29138736029715) (lf 105562445267008) (lf 29138736029715) (lf 29138736029715)) (node (lf 132503030833297) (lf 981879283209945132) (lf 132503030833297) (lf 132503030833297)) (node (lf 1613973) (lf 8855473103149164445786) (lf 1613973) (lf 1613973)) (node (lf 3293453) (lf 7010528436916257636364) (lf 3293453) (lf 3293453))) (node (node (lf 119857170497674) (lf 131948912312331) (lf 119857170497674) (lf 119857170497674)) (node (lf 172626681348122) (lf 8043645207327418089526) (lf 172626681348122) (lf 172626681348122)) (node (lf 122610245099727) (lf 1130534357749841932) (lf 122610245099727) (lf 122610245099727)) (node (lf 3473723) (lf 91269531746326) (lf 3473723) (lf 3473723)))) (node (node (node (lf 2483200005) (lf 702645114081869848) (lf 96768029491236) (lf 2483200005)) (node (lf 125906229436579) (lf 8486529178191163850776) (lf 125906229436579) (lf 125906229436579)) (node (lf 56630687948871) (lf 105561572769856) (lf 56630687948871) (lf 56630687948871)) (node (lf 69826438324303) (lf 1130512369932877872) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1187975) (lf 98965375418420) (lf 122059750096976) (lf 1187975)) (node (lf 8707709976289488486564) (lf 981870489130188828) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 7449731143) (lf 125351037239372) (lf 7449731143) (lf 7449731143)) (node (lf 16577650871) (lf 8191210127429340741640) (lf 16577650871) (lf 16577650871))) (node (node (lf 47830836387863) (lf 109959619084299) (lf 47830836387863) (lf 47830836387863)) (node (lf 1482805) (lf 7379517383576880857140) (lf 1482805) (lf 1482805)) (node (lf 135804653068487) (lf 136347898544224) (lf 135804653068487) (lf 135804653068487)) (node (lf 3293463) (lf 108861046964236) (lf 3293463) (lf 3293463))) (node (node (lf 103914654638221) (lf 136348770959466) (lf 103914654638221) (lf 103914654638221)) (node (lf 4228309023) (lf 1026920777310109750) (lf 4228309023) (lf 4228309023)) (node (lf 15504023779) (lf 1130493676490096662) (lf 15504023779) (lf 15504023779)) (node (lf 3424585) (lf 8191264178321450680342) (lf 3424585) (lf 3424585)))) (node (node (node (lf 319495) (lf 1116976279532273688) (lf 130853024677926) (lf 319495)) (node (lf 10847144907794593103878) (lf 810733699934355484) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 44535120453701) (lf 109957605851208) (lf 44535120453701) (lf 44535120453701)) (node (lf 1974385) (lf 1130517868967493702) (lf 1974385) (lf 1974385))) (node (node (lf 5435957257) (lf 963870381587218443) (lf 5435957257) (lf 5435957257)) (node (lf 11879702699) (lf 9150395803058917769260) (lf 11879702699) (lf 11879702699)) (node (lf 62128917192783) (lf 8456585292) (lf 62128917192783) (lf 62128917192783)) (node (lf 140754267504828) (lf 130851011411976) (lf 140754267504828) (lf 140754267504828))) (node (node (lf 18143619768329) (lf 136347495530507) (lf 18143619768329) (lf 18143619768329)) (node (lf 11437512780695877238806) (lf 8412616116499787612212) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6376087579) (lf 1117024657439916144) (lf 6376087579) (lf 6376087579)) (node (lf 3260709) (lf 6272613642368306118676) (lf 3260709) (lf 3260709))) (node (node (lf 6375858207) (lf 7084324427007554584600) (lf 6375858207) (lf 6375858207)) (node (lf 12953575613) (lf 981884782781349942) (lf 12953575613) (lf 12953575613)) (node (lf 129757741859012) (lf 1130507970409906202) (lf 129757741859012) (lf 129757741859012)) (node (lf 3375461) (lf 7010528444612839030810) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 286739) (lf 3457393) (lf 7305676353091263610912) (lf 286739)) (node (lf 105563922071704) (lf 900803493458673688) (lf 105563922071704) (lf 105563922071704)) (node (lf 14161584323) (lf 900825485033406528) (lf 14161584323) (lf 14161584323)) (node (lf 1108016365720846534) (lf 1130496975964553252) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 1400971) (lf 819749693805658123) (lf 108863462883376) (lf 1400971)) (node (lf 1400875) (lf 8412580074508629049372) (lf 1400875) (lf 1400875)) (node (lf 58829979639883) (lf 109958277103688) (lf 58829979639883) (lf 58829979639883)) (node (lf 1666396739890462770) (lf 8191020976244990836744) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 5570224147) (lf 963875882433953856) (lf 5570224147) (lf 5570224147)) (node (lf 91882494649641645491191824) (lf 8043681230626878980140) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1761491) (lf 1080981565830152278) (lf 1761491) (lf 1761491)) (node (lf 3482023) (lf 6272613637970259607564) (lf 3482023) (lf 3482023))) (node (node (lf 10805780617) (lf 119856096428122) (lf 10805780617) (lf 10805780617)) (node (lf 1482905) (lf 1080962874132398132) (lf 1482905) (lf 1482905)) (node (lf 69825498701915) (lf 1130488178260787212) (lf 69825498701915) (lf 69825498701915)) (node (lf 3391797) (lf 6272586621870053474326) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1335443) (lf 3416479) (lf 8191246169420499304480) (lf 1335443)) (node (lf 1351717) (lf 8486466127796380549144) (lf 1351717) (lf 1351717)) (node (lf 15369576645) (lf 963875880487796800) (lf 15369576645) (lf 15369576645)) (node (lf 1957999) (lf 16845684774) (lf 1957999) (lf 1957999))) (node (node (lf 139275) (lf 819754091852234763) (lf 108864805060676) (lf 139275)) (node (lf 1351106279510458404) (lf 1035913683047907356) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 5436448837) (lf 117654187327564) (lf 5436448837) (lf 5436448837)) (node (lf 8121147447) (lf 87970057289736) (lf 8121147447) (lf 8121147447))) (node (node (lf 99516339626131) (lf 105561572507659) (lf 99516339626131) (lf 99516339626131)) (node (lf 8855301943827497320592) (lf 94565114314796) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 52232641470487) (lf 1080983765792981082) (lf 52232641470487) (lf 52232641470487)) (node (lf 3244303) (lf 93467883945996) (lf 3244303) (lf 3244303))) (node (node (lf 2214830107) (lf 136348770959456) (lf 2214830107) (lf 2214830107)) (node (lf 12685058221) (lf 864791191127326774) (lf 12685058221) (lf 12685058221)) (node (lf 14967029966) (lf 1130493676355878932) (lf 14967029966) (lf 14967029966)) (node (lf 3408193) (lf 7305766419586253045782) (lf 3408193) (lf 3408193)))) (node (node (node (lf 10000343173) (lf 864774700399067160) (lf 7674755351953225105444) (lf 10000343173)) (node (lf 12148056197) (lf 1116976278525526040) (lf 12148056197) (lf 12148056197)) (node (lf 98531217821735768159698950) (lf 1026926276613275712) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 110620845065368920025317422) (lf 16845766704) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1695883) (lf 1035926879402246196) (lf 1695883) (lf 1695883)) (node (lf 8707709976289488437388) (lf 1080949679992864796) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14966989007) (lf 136347495694412) (lf 14966989007) (lf 14966989007)) (node (lf 25233924214) (lf 7453376393276635529224) (lf 25233924214) (lf 25233924214))) (node (node (lf 84022336846697872777953286) (lf 119856096297036) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 169328347742228) (lf 9150404814656219037748) (lf 169328347742228) (lf 169328347742228)) (node (lf 2040023) (lf 1080989262411546724) (lf 2040023) (lf 2040023)) (node (lf 3195163) (lf 8781650055176219508748) (lf 3195163) (lf 3195163))) (node (node (lf 846764701413228684) (lf 136347898544135) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 69823216672815) (lf 100064014467126) (lf 69823216672815) (lf 69823216672815)) (node (lf 15504007331) (lf 1130507970141470742) (lf 15504007331) (lf 15504007331)) (node (lf 3342667) (lf 114359276273686) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1368199) (lf 810733704162213916) (lf 8191210146121038413866) (lf 1368199)) (node (lf 15503515811) (lf 9150395794262824747036) (lf 15503515811) (lf 15503515811)) (node (lf 1477224663142154308) (lf 1080973869248512072) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 202317723467824) (lf 1130517869235929162) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 9731940489) (lf 100062001020939) (lf 9731940489) (lf 9731940489)) (node (lf 11745452199) (lf 819749695282135084) (lf 11745452199) (lf 11745452199)) (node (lf 62128917192777) (lf 981902372954128470) (lf 62128917192777) (lf 62128917192777)) (node (lf 1720444884563509310) (lf 7453151215494289850380) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1261025489527685128) (lf 9329164364) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 12819292327) (lf 963869282075770932) (lf 12819292327) (lf 12819292327)) (node (lf 122610245066907) (lf 1130488177992351752) (lf 122610245066907) (lf 122610245066907)) (node (lf 3260711) (lf 8191075026037589147668) (lf 3260711) (lf 3260711))) (node (node (lf 53328528793625) (lf 8412490000317058220056) (lf 53328528793625) (lf 53328528793625)) (node (lf 17248559295) (lf 1116992771199860790) (lf 17248559295) (lf 17248559295)) (node (lf 129757741613220) (lf 1130517866014703642) (lf 129757741613220) (lf 129757741613220)) (node (lf 3506533) (lf 93468823470106) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 1106053) (lf 3424627) (lf 7305703374689027883040) (lf 1106053)) (node (lf 2617548835) (lf 963853888912982040) (lf 2617548835) (lf 2617548835)) (node (lf 15235342531) (lf 900825487046672448) (lf 15235342531) (lf 15235342531)) (node (lf 1108016365720617126) (lf 1130517866685792292) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 80999653353768227677749252) (lf 963864887586111532) (lf 7305793463174249873470) (lf 80999653353768227677749252)) (node (lf 7181000739) (lf 9150449837458353291292) (lf 7181000739) (lf 7181000739)) (node (lf 99740291233317385788735498) (lf 1026930674659786824) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2023603) (lf 7453160220494521352200) (lf 2023603) (lf 2023603))) (node (node (lf 14161191059) (lf 981890281211904064) (lf 14161191059) (lf 14161191059)) (node (lf 106114751783085) (lf 94564443062316) (lf 106114751783085) (lf 106114751783085)) (node (lf 14698602707) (lf 119853881753690) (lf 14698602707) (lf 14698602707)) (node (lf 3178761) (lf 7674566187574735667212) (lf 3178761) (lf 3178761))) (node (node (lf 1269787) (lf 119855223881739) (lf 1269787) (lf 1269787)) (node (lf 2039961) (lf 1026919679543509044) (lf 2039961) (lf 2039961)) (node (lf 52232909938767) (lf 1130496974353940492) (lf 52232909938767) (lf 52232909938767)) (node (lf 3359031) (lf 7305631311597431685142) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1089541) (lf 3441023) (lf 111061412429856) (lf 1089541)) (node (lf 55528894275589) (lf 9150566928849641881624) (lf 55528894275589) (lf 55528894275589)) (node (lf 1026930679425286276) (lf 981890278997311552) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 62129856929839) (lf 1130511270018580522) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 647185) (lf 98961147199495) (lf 130855037943876) (lf 647185)) (node (lf 97318390292621) (lf 85770363306012) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436465227) (lf 1117010363385823308) (lf 5436465227) (lf 5436465227)) (node (lf 7986798679) (lf 8191102041038283653128) (lf 7986798679) (lf 7986798679))) (node (node (lf 99516339626117) (lf 981894678989979720) (lf 99516339626117) (lf 99516339626117)) (node (lf 450611) (lf 1026915281496997932) (lf 450611) (lf 450611)) (node (lf 12618104422856248672278) (lf 126450951569504) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3178773) (lf 7305766414088694906892) (lf 3178773) (lf 3178773))) (node (node (lf 18143888187405) (lf 125352782102539) (lf 18143888187405) (lf 18143888187405)) (node (lf 1564735) (lf 7896107283534492270646) (lf 1564735) (lf 1564735)) (node (lf 53332689952801) (lf 1130507970007253012) (lf 53332689952801) (lf 53332689952801)) (node (lf 3547567) (lf 7305793441184017317910) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11074117765) (lf 963853892201398296) (lf 7453250308979743342630) (lf 11074117765)) (node (lf 125906229502117) (lf 7084324429206577840156) (lf 125906229502117) (lf 125906229502117)) (node (lf 127008023044291) (lf 1035933475868033088) (lf 127008023044291) (lf 127008023044291)) (node (lf 132507192058063) (lf 1130514569895690302) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 927837190414745734) (lf 98965107228724) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 4228259887) (lf 8855473069064303984668) (lf 4228259887) (lf 4228259887)) (node (lf 16040714443) (lf 1117018059967332428) (lf 16040714443) (lf 16040714443)) (node (lf 2105593) (lf 7674755336560062316552) (lf 2105593) (lf 2105593))) (node (node (lf 819738705199775878) (lf 125351037075467) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 12685058197) (lf 7896071253637961613364) (lf 12685058197) (lf 12685058197)) (node (lf 2040009) (lf 1117019159479009382) (lf 2040009) (lf 2040009)) (node (lf 3326235) (lf 82473304375316) (lf 3326235) (lf 3326235))) (node (node (lf 2214846487) (lf 6641530511643681980440) (lf 2214846487) (lf 2214846487)) (node (lf 12886466734) (lf 963870382929657910) (lf 12886466734) (lf 12886466734)) (node (lf 195719848542276) (lf 1130525562327777302) (lf 195719848542276) (lf 195719848542276)) (node (lf 3359063) (lf 6272613645666841002010) (lf 3359063) (lf 3359063)))) (node (node (node (lf 9739988966106397196292) (lf 900805696441352220) (lf 7674728333653995716650) (lf 9739988966106397196292)) (node (lf 127005875364007) (lf 819740899189112860) (lf 127005875364007) (lf 127005875364007)) (node (lf 114912455614661) (lf 963880277863219272) (lf 114912455614661) (lf 114912455614661)) (node (lf 132507191877809) (lf 1130525566220091472) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10805715081) (lf 1035927978913873974) (lf 10805715081) (lf 10805715081)) (node (lf 16040452263) (lf 819749697295401004) (lf 16040452263) (lf 16040452263)) (node (lf 101553901350691461298487312) (lf 981902374967394390) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 17248952513) (lf 6272568601973985820684) (lf 17248952513) (lf 17248952513))) (node (node (lf 10268893333) (lf 1035945568885194763) (lf 10268893333) (lf 10268893333)) (node (lf 105015642742935) (lf 1035926877187440692) (lf 105015642742935) (lf 105015642742935)) (node (lf 1126021967331868826) (lf 1130496974085505032) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3195179) (lf 7453250299084138692628) (lf 3195179) (lf 3195179))) (node (node (lf 53328528777241) (lf 7084369463003828371480) (lf 53328528777241) (lf 53328528777241)) (node (lf 12953559201) (lf 1026920779055136822) (lf 12953559201) (lf 12953559201)) (node (lf 56631493189671) (lf 1130493677161185312) (lf 56631493189671) (lf 56631493189671)) (node (lf 3539303) (lf 104463939911706) (lf 3539303) (lf 3539303)))))) (node (node (node (node (node (lf 90117) (lf 3539307) (lf 7674755346455666966554) (lf 90117)) (node (lf 53330676293649) (lf 819738703521300504) (lf 53330676293649) (lf 53330676293649)) (node (lf 1597507) (lf 1116992771199942710) (lf 1597507) (lf 1597507)) (node (lf 13208400242012121219110) (lf 1130512368859136032) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 7379382255801213173892) (lf 981870490002604060) (lf 8191264189316566958122) (lf 7379382255801213173892)) (node (lf 1450151) (lf 9150404801462079504412) (lf 1450151) (lf 1450151)) (node (lf 14027399365) (lf 8486484168583169130568) (lf 14027399365) (lf 14027399365)) (node (lf 9445818464107209818288) (lf 16846274670) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 14027202705) (lf 100064618856502) (lf 14027202705) (lf 14027202705)) (node (lf 62126769446959) (lf 8043645201829859950636) (lf 62126769446959) (lf 62126769446959)) (node (lf 131955422773392) (lf 1117010363385905238) (lf 131955422773392) (lf 131955422773392)) (node (lf 3219847) (lf 6493947545257412608012) (lf 3219847) (lf 3219847))) (node (node (lf 10268893321) (lf 117656200593419) (lf 10268893321) (lf 10268893321)) (node (lf 1581239) (lf 963869282746941492) (lf 1581239) (lf 1581239)) (node (lf 745501) (lf 1130514566271811592) (lf 745501) (lf 745501)) (node (lf 3440941) (lf 7674737328758622568468) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1138823) (lf 3424633) (lf 8191210140623480274976) (lf 1138823)) (node (lf 15235063971) (lf 83569997873176) (lf 15235063971) (lf 15235063971)) (node (lf 55530505150531) (lf 1035933474257207360) (lf 55530505150531) (lf 55530505150531)) (node (lf 1630363545429098538) (lf 1130500274633703462) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 95118293082253) (lf 1026915279751708679) (lf 8781541996272953114686) (lf 95118293082253)) (node (lf 94569476931722) (lf 8412616103305648078876) (lf 94569476931722) (lf 94569476931722)) (node (lf 119860392116362) (lf 1080973869248757832) (lf 119860392116362) (lf 119860392116362)) (node (lf 1859763) (lf 7453178234893030866952) (lf 1859763) (lf 1859763))) (node (node (lf 7748434236364146507923) (lf 1035933476472012864) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11879686289) (lf 8412679162496524402732) (lf 11879686289) (lf 11879686289)) (node (lf 1728709) (lf 1026940568922259546) (lf 1728709) (lf 1728709)) (node (lf 3178765) (lf 6272640659568023879692) (lf 3178765) (lf 3178765))) (node (node (lf 85772310036618) (lf 126450683084811) (lf 85772310036618) (lf 85772310036618)) (node (lf 172627486720042) (lf 7379562420672666271798) (lf 172627486720042) (lf 172627486720042)) (node (lf 105784551419033653416149022) (lf 1130517865075179532) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3359035) (lf 7453223278585886048278) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1409392645) (lf 136348502523915) (lf 130852622024736) (lf 1409392645)) (node (lf 15369281699) (lf 1080947480969609240) (lf 15369281699) (lf 15369281699)) (node (lf 56630151028807) (lf 105560230592576) (lf 56630151028807) (lf 56630151028807)) (node (lf 69826438324327) (lf 16845717546) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 647215) (lf 98962489376775) (lf 130855172161606) (lf 647215)) (node (lf 103915460010125) (lf 8412697168098940895260) (lf 103915460010125) (lf 103915460010125)) (node (lf 6375989323) (lf 119853881704524) (lf 6375989323) (lf 6375989323)) (node (lf 16712130743) (lf 96766150443016) (lf 16712130743) (lf 16712130743))) (node (node (lf 1237015) (lf 109960223342664) (lf 1237015) (lf 1237015)) (node (lf 12282388643) (lf 94566456573996) (lf 12282388643) (lf 12282388643)) (node (lf 16577650887) (lf 8456585312) (lf 16577650887) (lf 16577650887)) (node (lf 3211543) (lf 107761535320076) (lf 3211543) (lf 3211543))) (node (node (lf 86322065875085) (lf 126452293746699) (lf 86322065875085) (lf 86322065875085)) (node (lf 35738356211743) (lf 963870381587398710) (lf 35738356211743) (lf 35738356211743)) (node (lf 7181475939) (lf 1130534358286712852) (lf 7181475939) (lf 7181475939)) (node (lf 3227975) (lf 108861718052886) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1105927) (lf 83569997447179) (lf 111061815083046) (lf 1105927)) (node (lf 56628540137507) (lf 8486276978811053899804) (lf 56628540137507) (lf 56628540137507)) (node (lf 8486466157489772093574) (lf 1116998269160849472) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 131957436039342) (lf 1130517868833275972) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 5435957261) (lf 100064618446902) (lf 5435957261) (lf 5435957261)) (node (lf 4228243495) (lf 810742497369554988) (lf 4228243495) (lf 4228243495)) (node (lf 1712209) (lf 126452293746764) (lf 1712209) (lf 1712209)) (node (lf 2105581) (lf 114358336749576) (lf 2105581) (lf 2105581))) (node (node (lf 1253401) (lf 131950455947340) (lf 1253401) (lf 1253401)) (node (lf 34638307581975) (lf 900818886621462580) (lf 34638307581975) (lf 34638307581975)) (node (lf 1794139) (lf 1117024657037197418) (lf 1794139) (lf 1794139)) (node (lf 3277089) (lf 7453178241490100633620) (lf 3277089) (lf 3277089))) (node (node (lf 6375596059) (lf 8486204919017992585240) (lf 6375596059) (lf 6375596059)) (node (lf 175926223028272) (lf 8486484158687564480566) (lf 175926223028272) (lf 175926223028272)) (node (lf 130307497681093) (lf 1130494776270176282) (lf 130307497681093) (lf 130307497681093)) (node (lf 3318163) (lf 87971265249306) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 286727) (lf 3375473) (lf 7453223284083444187168) (lf 286727)) (node (lf 106113677893777) (lf 864774698452910104) (lf 106113677893777) (lf 106113677893777)) (node (lf 5033746499) (lf 1116992771602710582) (lf 5033746499) (lf 5033746499)) (node (lf 135805726941383) (lf 16845635616) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 614411) (lf 85771235967004) (lf 104465416306736) (lf 614411)) (node (lf 1351817) (lf 7896071240443822080028) (lf 1351817) (lf 1351817)) (node (lf 936859236700815496) (lf 981894678385999944) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 811091) (lf 7305577260705321746440) (lf 811091) (lf 811091))) (node (node (lf 1812111379) (lf 105562176585792) (lf 1812111379) (lf 1812111379)) (node (lf 62126769446929) (lf 9150449846254446313516) (lf 62126769446929) (lf 62126769446929)) (node (lf 5839151171) (lf 1026938371241181270) (lf 5839151171) (lf 5839151171)) (node (lf 3318163) (lf 8191048000041778364428) (lf 3318163) (lf 3318163))) (node (node (lf 10268876937) (lf 1026940571136852058) (lf 10268876937) (lf 10268876937)) (node (lf 2039991) (lf 1026919677798645812) (lf 2039991) (lf 2039991)) (node (lf 1567305452923486236) (lf 1130534357481406472) (lf 1567305452923486236) (lf 1567305452923486236)) (node (lf 3244337) (lf 111060607123476) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1204363) (lf 3539321) (lf 8191237162221244547104) (lf 1204363)) (node (lf 12013887651) (lf 8043744270026546003992) (lf 12013887651) (lf 12013887651)) (node (lf 13490495683) (lf 105561572606016) (lf 13490495683) (lf 13490495683)) (node (lf 16175177901) (lf 1130514568285077542) (lf 16175177901) (lf 16175177901))) (node (node (lf 774698310208405636) (lf 94566456066059) (lf 114361960628286) (lf 774698310208405636)) (node (lf 26941055131661) (lf 981870486714155036) (lf 26941055131661) (lf 26941055131661)) (node (lf 44535388921869) (lf 1080973870188331080) (lf 44535388921869) (lf 44535388921869)) (node (lf 8523817079) (lf 7453205256490795139080) (lf 8523817079) (lf 8523817079))) (node (node (lf 29139004497941) (lf 1080969471201902603) (lf 29139004497941) (lf 29139004497941)) (node (lf 16174817457) (lf 8486484153190006341676) (lf 16174817457) (lf 16174817457)) (node (lf 14094467220) (lf 1035947769519194202) (lf 14094467220) (lf 14094467220)) (node (lf 3326221) (lf 7305676342096147333132) (lf 3326221) (lf 3326221))) (node (node (lf 1286173) (lf 136347495694343) (lf 1286173) (lf 1286173)) (node (lf 12953559221) (lf 864791190456238134) (lf 12953559221) (lf 12953559221)) (node (lf 122610177982670) (lf 1130485979774369812) (lf 122610177982670) (lf 122610177982670)) (node (lf 3522875) (lf 7453250300183650320406) (lf 3522875) (lf 3522875)))) (node (node (node (lf 4630683653) (lf 774702708119928856) (lf 104464611000356) (lf 4630683653)) (node (lf 12148121765) (lf 1026904286380720152) (lf 12148121765) (lf 12148121765)) (node (lf 98530627489893313900199942) (lf 8486529200181396406336) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 69826438324271) (lf 1130514568956166192) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1433745) (lf 1026919677798285319) (lf 130855843250256) (lf 1433745)) (node (lf 8707655931444491223180) (lf 1026906483659112476) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 7449862223) (lf 126450683084876) (lf 7449862223) (lf 7449862223)) (node (lf 1117028512710705334) (lf 104462731952136) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 47832447000599) (lf 117656804573260) (lf 47832447000599) (lf 47832447000599)) (node (lf 169328347856932) (lf 819754093328646196) (lf 169328347856932) (lf 169328347856932)) (node (lf 122609976533143) (lf 1035953265735155812) (lf 122609976533143) (lf 122609976533143)) (node (lf 3408153) (lf 8781541968785162420236) (lf 3408153) (lf 3408153))) (node (node (lf 103914386137229) (lf 8456585227) (lf 103914386137229) (lf 103914386137229)) (node (lf 8523341879) (lf 100062672289846) (lf 8523341879) (lf 8523341879)) (node (lf 15369789635) (lf 1130494776001740822) (lf 15369789635) (lf 15369789635)) (node (lf 3457353) (lf 111060741341206) (lf 3457353) (lf 3457353)))) (node (node (node (lf 581639) (lf 83571944439832) (lf 96768432144426) (lf 581639)) (node (lf 10847144912193109417990) (lf 8043591149838238384156) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 40136939708425) (lf 1026930672914759752) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129856716849) (lf 1130525565549002822) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 3288604689) (lf 981884780365135883) (lf 3288604689) (lf 3288604689)) (node (lf 11879702695) (lf 810742499382820908) (lf 11879702695) (lf 11879702695)) (node (lf 53331750395977) (lf 1117024657037197388) (lf 53331750395977) (lf 53331750395977)) (node (lf 69826438225983) (lf 5682263784414951669772) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 18143619751945) (lf 136348770959436) (lf 18143619751945) (lf 18143619751945)) (node (lf 12819292339) (lf 8855337974269622157364) (lf 12819292339) (lf 12819292339)) (node (lf 6107521051) (lf 1130480481410842632) (lf 6107521051) (lf 6107521051)) (node (lf 3162407) (lf 7010483405318030360596) (lf 3162407) (lf 3162407))) (node (node (lf 1318945) (lf 7895981166252251250712) (lf 1318945) (lf 1318945)) (node (lf 106115691421873) (lf 1026920777310273590) (lf 106115691421873) (lf 106115691421873)) (node (lf 129757741858980) (lf 1130511268944838682) (lf 129757741858980) (lf 129757741858980)) (node (lf 3391845) (lf 7453250302382673575962) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 548883) (lf 3482023) (lf 7453250305681208459296) (lf 548883)) (node (lf 105563922071696) (lf 900803494800850968) (lf 105563922071696) (lf 105563922071696)) (node (lf 15235326147) (lf 8486403099391829803072) (lf 15235326147) (lf 15235326147)) (node (lf 1108016365720846502) (lf 1130500274499485732) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1663115) (lf 819749699509993516) (lf 111062486171696) (lf 1663115)) (node (lf 3154485291) (lf 8486367050803601473564) (lf 3154485291) (lf 3154485291)) (node (lf 58829979607107) (lf 1080973869248675912) (lf 58829979607107) (lf 58829979607107)) (node (lf 2056439) (lf 81372987424776) (lf 2056439) (lf 2056439))) (node (node (lf 10134659219) (lf 963875879145439243) (lf 10134659219) (lf 10134659219)) (node (lf 11216124835161333678096) (lf 900814489917128748) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1794259) (lf 1117010363788755030) (lf 1794259) (lf 1794259)) (node (lf 3514795) (lf 7010483400919983849484) (lf 3514795) (lf 3514795))) (node (node (lf 10805780617) (lf 1080983766665396314) (lf 10805780617) (lf 10805780617)) (node (lf 2039989) (lf 1116991671688233012) (lf 2039989) (lf 2039989)) (node (lf 69825498701911) (lf 1130491476795719692) (lf 69825498701911) (lf 69825498701911)) (node (lf 3424565) (lf 7453178242589612261398) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1597587) (lf 3359103) (lf 108862389141536) (lf 1597587)) (node (lf 55528357404707) (lf 963853890255241240) (lf 55528357404707) (lf 55528357404707)) (node (lf 13490495621) (lf 963875881829974080) (lf 13490495621) (lf 13490495621)) (node (lf 62129856929895) (lf 1130534359494672422) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 139271) (lf 819754097556504628) (lf 111063828348996) (lf 139271)) (node (lf 1351106279510458380) (lf 85769021128732) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 44535388872717) (lf 1035945568885194828) (lf 44535388872717) (lf 44535388872717)) (node (lf 8523800679) (lf 7453223270889304653832) (lf 8523800679) (lf 8523800679))) (node (node (lf 10537312403) (lf 105562445430848) (lf 10537312403) (lf 10537312403)) (node (lf 1466419) (lf 1080958476085887020) (lf 1466419) (lf 1466419)) (node (lf 47834326425623) (lf 1080989262411497568) (lf 47834326425623) (lf 47834326425623)) (node (lf 3260687) (lf 8781415867995595816972) (lf 3260687) (lf 3260687))) (node (node (lf 15944730714125) (lf 9060728928) (lf 15944730714125) (lf 15944730714125)) (node (lf 12685058205) (lf 9150449851752004452406) (lf 12685058205) (lf 12685058205)) (node (lf 122610177982670) (lf 1130494775867523092) (lf 122610177982670) (lf 122610177982670)) (node (lf 3440961) (lf 7453340372176197894166) (lf 3440961) (lf 3440961)))) (node (node (node (lf 11074084997) (lf 900803497418096664) (lf 111061680865316) (lf 11074084997)) (node (lf 15369412773) (lf 83571340296216) (lf 15369412773) (lf 15369412773)) (node (lf 127007083520195) (lf 1035933474525855808) (lf 127007083520195) (lf 127007083520195)) (node (lf 110621361578709332567638062) (lf 1130534360165761072) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 1433735) (lf 98965107064884) (lf 1433735) (lf 1433735)) (node (lf 1433647) (lf 1116978477548699676) (lf 1433647) (lf 1433647)) (node (lf 16040730831) (lf 8456503372) (lf 16040730831) (lf 16040730831)) (node (lf 25233924214) (lf 7674737322161552801800) (lf 25233924214) (lf 25233924214))) (node (node (lf 84023517438318590189256710) (lf 6443073543) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12148170917) (lf 819754096684089396) (lf 12148170917) (lf 12148170917)) (node (lf 1761433) (lf 125352782151780) (lf 1761433) (lf 1761433)) (node (lf 3244315) (lf 130851279847436) (lf 3244315) (lf 3244315))) (node (node (lf 846763051944411276) (lf 136348502573176) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 106115691372719) (lf 963870382258569270) (lf 106115691372719) (lf 106115691372719)) (node (lf 1035953273856082082) (lf 1130512368188047382) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3178833) (lf 122055857782806) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1630343) (lf 819740903148535836) (lf 104465013653546) (lf 1630343)) (node (lf 12282355879) (lf 810733703289798684) (lf 12282355879) (lf 12282355879)) (node (lf 12101424440460528091144) (lf 1117002666804346952) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 132507192107217) (lf 1130525565817438282) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10805715085) (lf 100064887046198) (lf 10805715085) (lf 10805715085)) (node (lf 12819226795) (lf 7896026213243641315372) (lf 12819226795) (lf 12819226795)) (node (lf 53331750363153) (lf 8412697199984778100822) (lf 53331750363153) (lf 53331750363153)) (node (lf 1720444884026638398) (lf 81373255860236) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 88520954929301) (lf 981902375571374166) (lf 88520954929301) (lf 88520954929301)) (node (lf 12819292311) (lf 981883680853688372) (lf 12819292311) (lf 12819292311)) (node (lf 122610245001371) (lf 1130491476527284232) (lf 122610245001371) (lf 122610245001371)) (node (lf 3309863) (lf 87970862596116) (lf 3309863) (lf 3309863))) (node (node (lf 53330676293663) (lf 774702705905336344) (lf 53330676293663) (lf 53330676293663)) (node (lf 106115691323553) (lf 100064014630966) (lf 106115691323553) (lf 106115691323553)) (node (lf 1892455) (lf 1130525562596212762) (lf 1892455) (lf 1892455)) (node (lf 3539301) (lf 8781415875692177211418) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 1138821) (lf 3539315) (lf 8191147090228696973344) (lf 1138821)) (node (lf 2885984291) (lf 981868287690899480) (lf 2885984291) (lf 2885984291)) (node (lf 14161633475) (lf 963875879145537600) (lf 14161633475) (lf 14161633475)) (node (lf 9076870067985174806694) (lf 1130525563267301412) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 81000833945388945089052676) (lf 981879286095626284) (lf 107764890763326) (lf 81000833945388945089052676)) (node (lf 90068884478223274941366282) (lf 864776898818342940) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 120410416439491) (lf 1035937872572366920) (lf 120410416439491) (lf 120410416439491)) (node (lf 2056419) (lf 7674521149379438624776) (lf 2056419) (lf 2056419))) (node (node (lf 10403111059) (lf 105562176749632) (lf 10403111059) (lf 10403111059)) (node (lf 132503030849709) (lf 1026915279751970860) (lf 132503030849709) (lf 132503030849709)) (node (lf 14430134467) (lf 1080983764853325914) (lf 14430134467) (lf 14430134467)) (node (lf 3211529) (lf 8191075021639542636556) (lf 3211529) (lf 3211529))) (node (node (lf 6107144219) (lf 119856096591962) (lf 6107144219) (lf 6107144219)) (node (lf 1116998272919437464) (lf 8855473082258443518004) (lf 1116998272919437464) (lf 1116998272919437464)) (node (lf 69825364451415) (lf 1130500272888872972) (lf 69825364451415) (lf 69825364451415)) (node (lf 3408183) (lf 7453205264187376533526) (lf 3408183) (lf 3408183)))) (node (node (node (lf 872488965) (lf 3473791) (lf 8781559994178788212768) (lf 872488965)) (node (lf 10773132750418740527108) (lf 981868290106933272) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1630279) (lf 8855419045659984740416) (lf 1630279) (lf 1630279)) (node (lf 69826572574823) (lf 1130512369530224682) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 253963) (lf 98961147199499) (lf 7674755370644922777670) (lf 253963)) (node (lf 95119232770189) (lf 963856088607408156) (lf 95119232770189) (lf 95119232770189)) (node (lf 5436465223) (lf 117656200593484) (lf 5436465223) (lf 5436465223)) (node (lf 7986798647) (lf 91268592222216) (lf 7986798647) (lf 7986798647))) (node (node (lf 10537312389) (lf 109957605818375) (lf 10537312389) (lf 10537312389)) (node (lf 417811) (lf 1035922479409578028) (lf 417811) (lf 417811)) (node (lf 12618104419007622332438) (lf 1117019159478976608) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3195157) (lf 7453340366678639755276) (lf 3195157) (lf 3195157))) (node (node (lf 2214830101) (lf 126450951569419) (lf 2214830101) (lf 2214830101)) (node (lf 4362592311) (lf 900819987475267638) (lf 4362592311) (lf 4362592311)) (node (lf 6510223393) (lf 1130512368053829652) (lf 6510223393) (lf 6510223393)) (node (lf 3178821) (lf 107762206408726) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13221601413) (lf 83571944194072) (lf 104464745218086) (lf 13221601413)) (node (lf 125905692565637) (lf 7379472334386467536924) (lf 125905692565637) (lf 125905692565637)) (node (lf 127008023109831) (lf 1080969471202246720) (lf 127008023109831) (lf 127008023109831)) (node (lf 132507192058031) (lf 1130517868430622782) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1187857) (lf 98964502642699) (lf 1187857) (lf 1187857)) (node (lf 7449485359) (lf 1080949679992946716) (lf 7449485359) (lf 7449485359)) (node (lf 14966972615) (lf 125352782102604) (lf 14966972615) (lf 14966972615)) (node (lf 2056411) (lf 8191264170624869285896) (lf 2056411) (lf 2056411))) (node (node (lf 963853893275631750) (lf 125353654517836) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12148056213) (lf 864790090944610356) (lf 12148056213) (lf 12148056213)) (node (lf 1646745) (lf 126452293779558) (lf 1646745) (lf 1646745)) (node (lf 3440925) (lf 6051225691885624573972) (lf 3440925) (lf 3440925))) (node (node (lf 4228128799) (lf 7084252369413516525592) (lf 4228128799) (lf 4228128799)) (node (lf 105565935550638) (lf 9150548930943806783542) (lf 105565935550638) (lf 105565935550638)) (node (lf 195719848542244) (lf 16845553686) (lf 195719848542244) (lf 195719848542244)) (node (lf 3408215) (lf 6493974574551758274586) (lf 3408215) (lf 3408215)))) (node (node (node (lf 79791760533807327459983364) (lf 85767007469575) (lf 107763548586026) (lf 79791760533807327459983364)) (node (lf 8486322024707295297670) (lf 819740900531290140) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13490512069) (lf 8412679177889687191624) (lf 13490512069) (lf 13490512069)) (node (lf 141303419117745) (lf 16846028880) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 11879456905) (lf 100064887128118) (lf 11879456905) (lf 11879456905)) (node (lf 16040583343) (lf 9150404810258172526636) (lf 16040583343) (lf 16040583343)) (node (lf 101553901350691461298454544) (lf 1026938369496318038) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 141303889133760) (lf 7453160222693544607756) (lf 141303889133760) (lf 141303889133760))) (node (node (lf 88520954929289) (lf 117654858416139) (lf 88520954929289) (lf 88520954929289)) (node (lf 9076653868811560468630) (lf 98963160662068) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1126021967331803290) (lf 1130500272620437512) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3244331) (lf 96766955749396) (lf 3244331) (lf 3244331))) (node (node (lf 53330676293661) (lf 7379517368183718068248) (lf 53330676293661) (lf 53330676293661)) (node (lf 12953460897) (lf 1035927976967716918) (lf 12953460897) (lf 12953460897)) (node (lf 65428391780391) (lf 1130494776672829472) (lf 65428391780391) (lf 65428391780391)) (node (lf 3359083) (lf 7305793443383040573466) (lf 3359083) (lf 3359083)))))) (node (node (node (node (node (lf 155653) (lf 3244399) (lf 8191264180520473935898) (lf 155653)) (node (lf 87045020344130017658339344) (lf 7896071238244798824472) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 4765294659) (lf 100064014712886) (lf 4765294659) (lf 4765294659)) (node (lf 13208400238163494748198) (lf 1130514567882424352) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 106507) (lf 85768349646855) (lf 111062083518506) (lf 106507)) (node (lf 1368201) (lf 819740902544556060) (lf 1368201) (lf 1368201)) (node (lf 114912455598217) (lf 981894677043822664) (lf 114912455598217) (lf 114912455598217)) (node (lf 1153054011731607728) (lf 7305541231908302716936) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 7674638256168252833928) (lf 100064014286859) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 35737416605713) (lf 864785692898099244) (lf 35737416605713) (lf 35737416605713)) (node (lf 131955422724240) (lf 117656200675414) (lf 131955422724240) (lf 131955422724240)) (node (lf 3227907) (lf 7010456379322219577356) (lf 3227907) (lf 3227907))) (node (node (lf 1253527) (lf 119853210615815) (lf 1253527) (lf 1253527)) (node (lf 12953510041) (lf 8412679166894570913844) (lf 12953510041) (lf 12953510041)) (node (lf 794701) (lf 1130517864806744072) (lf 794701) (lf 794701)) (node (lf 3457325) (lf 8191246162823429537812) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1204359) (lf 3449251) (lf 104464342564896) (lf 1204359)) (node (lf 11476983971) (lf 1080947480969445400) (lf 11476983971) (lf 11476983971)) (node (lf 55530505183301) (lf 105560230428736) (lf 55530505183301) (lf 55530505183301)) (node (lf 1630363545428901930) (lf 1130507971215212582) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 95118293049477) (lf 1035922481624170540) (lf 7674755366246876266558) (lf 95118293049477)) (node (lf 95668988559498) (lf 8855337961075482624028) (lf 95668988559498) (lf 95668988559498)) (node (lf 981897982089117834) (lf 1117002666804592712) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1728691) (lf 84671522357256) (lf 1728691) (lf 1728691))) (node (node (lf 1220629) (lf 105562176831552) (lf 1220629) (lf 1220629)) (node (lf 16174686381) (lf 963864885371519020) (lf 16174686381) (lf 16174686381)) (node (lf 1728661) (lf 1026940570264436826) (lf 1728661) (lf 1728661)) (node (lf 3195149) (lf 7010510422517748121612) (lf 3195149) (lf 3195149))) (node (node (lf 119857237680266) (lf 7114326027) (lf 119857237680266) (lf 119857237680266)) (node (lf 172627486720026) (lf 864791189114060854) (lf 172627486720026) (lf 172627486720026)) (node (lf 105785658228184424664121374) (lf 1130525561656688652) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3391803) (lf 90170020102166) (lf 3391803) (lf 3391803)))) (node (node (node (lf 2483134469) (lf 9060728843) (lf 7453250307880231714852) (lf 2483134469)) (node (lf 99517413499043) (lf 1116976278525444120) (lf 99517413499043) (lf 99517413499043)) (node (lf 56630687899719) (lf 1080969471202164800) (lf 56630687899719) (lf 56630687899719)) (node (lf 61030076833871) (lf 1130534359763107882) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 81605370723245044590002182) (lf 98965106982964) (lf 114362765934666) (lf 81605370723245044590002182)) (node (lf 130303739076749) (lf 981870487788011548) (lf 130303739076749) (lf 130303739076749)) (node (lf 7449731147) (lf 1117012562409111628) (lf 7449731147) (lf 7449731147)) (node (lf 16577781975) (lf 7305766411889671651336) (lf 16577781975) (lf 16577781975))) (node (node (lf 47830433718291) (lf 1117002667811340360) (lf 47830433718291) (lf 47830433718291)) (node (lf 12282388627) (lf 1080958477025542188) (lf 12282388627) (lf 12282388627)) (node (lf 14430036119) (lf 1117024657037197408) (lf 14430036119) (lf 14430036119)) (node (lf 3227927) (lf 7453376395475658784780) (lf 3227927) (lf 3227927))) (node (node (lf 103914386186381) (lf 131948912394247) (lf 103914386186381) (lf 103914386186381)) (node (lf 69823350956087) (lf 981884780365316150) (lf 69823350956087) (lf 69823350956087)) (node (lf 7181492323) (lf 1130488178931875862) (lf 7181492323) (lf 7181492323)) (node (lf 3293511) (lf 8781541974282720559126) (lf 3293511) (lf 3293511)))) (node (node (node (lf 73735) (lf 83572212711448) (lf 114360350015526) (lf 73735)) (node (lf 56628540203047) (lf 8855211860285916020764) (lf 56628540203047) (lf 56628540203047)) (node (lf 8486466157489704943750) (lf 963880277192048712) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1080995317645164718) (lf 1130534361507938372) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 2214731785) (lf 100060658843659) (lf 2214731785) (lf 2214731785)) (node (lf 7449468967) (lf 8412526040109193527340) (lf 7449468967) (lf 7449468967)) (node (lf 53331750412361) (lf 131948912394316) (lf 53331750412361) (lf 53331750412361)) (node (lf 2105533) (lf 122054918258696) (lf 2105533) (lf 2105533))) (node (node (lf 18143619768341) (lf 131948912148491) (lf 18143619768341) (lf 18143619768341)) (node (lf 11437512784544503578662) (lf 8043681235024925491252) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6376087635) (lf 131949851967594) (lf 6376087635) (lf 6376087635)) (node (lf 3178789) (lf 7674539170375017906196) (lf 3178789) (lf 3178789))) (node (node (lf 4228112407) (lf 702645111867277336) (lf 4228112407) (lf 4228112407)) (node (lf 175926223028256) (lf 981884781439172662) (lf 175926223028256) (lf 175926223028256)) (node (lf 125909316706469) (lf 1130496975293464602) (lf 125909316706469) (lf 125909316706469)) (node (lf 3490145) (lf 7453223280784909303834) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 155659) (lf 3408241) (lf 8191102054232423186464) (lf 155659)) (node (lf 864779649611399312) (lf 9150449835259330035736) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 13356277955) (lf 900825483691229248) (lf 13356277955) (lf 13356277955)) (node (lf 131407143297191) (lf 1130534359092019232) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1155211) (lf 1116978478555529244) (lf 107763951239216) (lf 1155211)) (node (lf 1450121) (lf 8043645193033766928412) (lf 1450121) (lf 1450121)) (node (lf 1663051) (lf 1026930672914923592) (lf 1663051) (lf 1663051)) (node (lf 811059) (lf 7453151213295266594824) (lf 811059) (lf 811059))) (node (node (lf 5570207763) (lf 105558217064459) (lf 5570207763) (lf 5570207763)) (node (lf 11215908654132681342992) (lf 864785694911365164) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 5839151123) (lf 1035945569153761366) (lf 5839151123) (lf 5839151123)) (node (lf 3350935) (lf 84671790792716) (lf 3350935) (lf 3350935))) (node (node (lf 10268876937) (lf 1035947770123173978) (lf 10268876937) (lf 10268876937)) (node (lf 16711606425) (lf 1035926877187604532) (lf 16711606425) (lf 16711606425)) (node (lf 1826911) (lf 1130484879725854732) (lf 1826911) (lf 1826911)) (node (lf 3309873) (lf 114359142055956) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1335435) (lf 3187075) (lf 107762877497376) (lf 1335435)) (node (lf 15235113123) (lf 963853889584152600) (lf 15235113123) (lf 15235113123)) (node (lf 125907571876035) (lf 963875879816708160) (lf 125907571876035) (lf 125907571876035)) (node (lf 15906676909) (lf 1130517866820010022) (lf 15906676909) (lf 15906676909))) (node (node (lf 774704907479523466) (lf 94567329153068) (lf 122058542137406) (lf 774704907479523466)) (node (lf 24741897609229) (lf 85768350040092) (lf 24741897609229) (lf 24741897609229)) (node (lf 5167996997) (lf 1117002667207360584) (lf 5167996997) (lf 5167996997)) (node (lf 8121147495) (lf 7674566185375712411656) (lf 8121147495) (lf 8121147495))) (node (node (lf 83417800140907063963435012) (lf 1116998269764829248) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 16174686353) (lf 8855419034664868462636) (lf 16174686353) (lf 16174686353)) (node (lf 1761367) (lf 1080983764853407834) (lf 1761367) (lf 1761367)) (node (lf 3162383) (lf 7453250294686092181516) (lf 3162383) (lf 3162383))) (node (node (lf 18143888236565) (lf 136348502524000) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953559213) (lf 8412580088802280210486) (lf 12953559213) (lf 12953559213)) (node (lf 14967062742) (lf 1130488178797658132) (lf 14967062742) (lf 14967062742)) (node (lf 3350935) (lf 8191120063133374562326) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630814725) (lf 810731504870522904) (lf 7453376408669798318116) (lf 4630814725)) (node (lf 11611185285) (lf 1035911484293300248) (lf 11611185285) (lf 11611185285)) (node (lf 98531217785703672605851654) (lf 1026926275271098432) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 69826438291535) (lf 1130517867491098672) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1695889) (lf 1026919677798285323) (lf 130856782774366) (lf 1695889)) (node (lf 8707709976289488486540) (lf 1035913683048071196) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14027448523) (lf 7114326092) (lf 14027448523) (lf 14027448523)) (node (lf 2039929) (lf 7453367386077380771848) (lf 2039929) (lf 2039929))) (node (node (lf 47832446984211) (lf 117653516156939) (lf 47832446984211) (lf 47832446984211)) (node (lf 169328347856916) (lf 819754094670823476) (lf 169328347856916) (lf 169328347856916)) (node (lf 9076798001593970114710) (lf 8855473108646722584676) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3490073) (lf 111060070252556) (lf 3490073) (lf 3490073))) (node (node (lf 720662262378037388) (lf 1117024658312331376) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 8523341871) (lf 1080963973643862070) (lf 8523341871) (lf 8523341871)) (node (lf 15369789603) (lf 1130496975025029142) (lf 15369789603) (lf 15369789603)) (node (lf 3490121) (lf 8781559988681230073878) (lf 3490121) (lf 3490121)))) (node (node (node (lf 1122439) (lf 83571339624459) (lf 7305766430581369323562) (lf 1122439)) (node (lf 88859811120685952352403462) (lf 810733701276532764) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535120453641) (lf 1035937872303718472) (lf 44535120453641) (lf 44535120453641)) (node (lf 202317723713616) (lf 16845946950) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 5436088337) (lf 981884783653765174) (lf 5436088337) (lf 5436088337)) (node (lf 12819243183) (lf 7084369473998944649260) (lf 12819243183) (lf 12819243183)) (node (lf 62127843418185) (lf 131949851967564) (lf 62127843418185) (lf 62127843418185)) (node (lf 1720444884563640414) (lf 6272559594774731063308) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1261025489527685140) (lf 9060728908) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 12282388647) (lf 9150485879449511854132) (lf 12282388647) (lf 12282388647)) (node (lf 52232909905947) (lf 1130484879457419272) (lf 52232909905947) (lf 52232909905947)) (node (lf 3211559) (lf 7453205263087864905748) (lf 3211559) (lf 3211559))) (node (node (lf 18144022470681) (lf 8043555118842196099096) (lf 18144022470681) (lf 18144022470681)) (node (lf 12953575601) (lf 100062672453686) (lf 12953575601) (lf 12953575601)) (node (lf 125909249589412) (lf 1130512368456482842) (lf 125909249589412) (lf 125909249589412)) (node (lf 3424613) (lf 7674611231267590848538) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 548899) (lf 3359091) (lf 8191120068630932701216) (lf 548899)) (node (lf 105563922038928) (lf 8855337958876459368472) (lf 105563922038928) (lf 105563922038928)) (node (lf 13624729795) (lf 900825485704495168) (lf 13624729795) (lf 13624729795)) (node (lf 1071983720075411622) (lf 1130507971080994852) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1155085) (lf 864785695783780396) (lf 114361021104176) (lf 1155085)) (node (lf 7181017131) (lf 864776897476165660) (lf 7181017131) (lf 7181017131)) (node (lf 99739700883462732043010058) (lf 1117002666804510792) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2023651) (lf 6272568599774962565128) (lf 2023651) (lf 2023651))) (node (node (lf 10403094675) (lf 981890277923356679) (lf 10403094675) (lf 10403094675)) (node (lf 11216124835161333661712) (lf 900814491930394668) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 1728707) (lf 1026940568519573594) (lf 1728707) (lf 1728707)) (node (lf 3547567) (lf 7305631306099873546252) (lf 3547567) (lf 3547567))) (node (node (lf 1319065) (lf 1117012563684425818) (lf 1319065) (lf 1319065)) (node (lf 1581209) (lf 98964503003188) (lf 1581209) (lf 1581209)) (node (lf 69825498701903) (lf 1130493675819008012) (lf 69825498701903) (lf 69825498701903)) (node (lf 3473717) (lf 6272613643467817746454) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1597603) (lf 3383707) (lf 7674755349754201849888) (lf 1597603)) (node (lf 55528894275619) (lf 963853891597418520) (lf 55528894275619) (lf 55528894275619)) (node (lf 125907571875973) (lf 981890278326222912) (lf 125907571875973) (lf 125907571875973)) (node (lf 69826572574827) (lf 1130500274902138922) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 253969) (lf 864790093830291508) (lf 114362363281476) (lf 253969)) (node (lf 1351104630041640972) (lf 1080949679992700956) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 5167947789) (lf 117654858416204) (lf 5167947789) (lf 5167947789)) (node (lf 8523800663) (lf 90169080578056) (lf 8523800663) (lf 8523800663))) (node (node (lf 12147925139) (lf 109960223096904) (lf 12147925139) (lf 12147925139)) (node (lf 3691421747) (lf 1116987273641721900) (lf 3691421747) (lf 3691421747)) (node (lf 52232641372183) (lf 1117018059967332448) (lf 52232641372183) (lf 52232641372183)) (node (lf 3293455) (lf 7010555458514021908492) (lf 3293455) (lf 3293455))) (node (node (lf 1946378261) (lf 8456503307) (lf 1946378261) (lf 1946378261)) (node (lf 12684992669) (lf 864791192469504054) (lf 12684992669) (lf 12684992669)) (node (lf 6510338129) (lf 1130496974890811412) (lf 6510338129) (lf 6510338129)) (node (lf 3473729) (lf 8191210135125922136086) (lf 3473729) (lf 3473729)))) (node (node (node (lf 13221568645) (lf 83571944030232) (lf 114360215797796) (lf 13221568645)) (node (lf 15369281669) (lf 1116976278928293912) (lf 15369281669) (lf 15369281669)) (node (lf 127007486189767) (lf 8855473088855513284672) (lf 127007486189767) (lf 127007486189767)) (node (lf 110621361578709332299202606) (lf 1130511271360757822) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1695879) (lf 98965375500340) (lf 1695879) (lf 1695879)) (node (lf 3288719403) (lf 85770363469852) (lf 3288719403) (lf 3288719403)) (node (lf 13893198023) (lf 125351439925324) (lf 13893198023) (lf 13893198023)) (node (lf 3080313) (lf 8191246156226359771144) (lf 3080313) (lf 3080313))) (node (node (lf 84023517546408279781031942) (lf 6443073547) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12148170901) (lf 7379562419573154644020) (lf 12148170901) (lf 12148170901)) (node (lf 16711868617) (lf 1080989263351119972) (lf 16711868617) (lf 16711868617)) (node (lf 3277083) (lf 7453160227091591118868) (lf 3277083) (lf 3277083))) (node (node (lf 846764701413179532) (lf 136348771008632) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 105565935550638) (lf 8412679167994082541622) (lf 105565935550638) (lf 105565935550638)) (node (lf 1876069) (lf 1130514567211335702) (lf 1876069) (lf 1876069)) (node (lf 3244369) (lf 130851950936086) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1122313) (lf 819740903416971292) (lf 8781505956480817807402) (lf 1122313)) (node (lf 15503581351) (lf 7084369465202851627036) (lf 15503581351) (lf 15503581351)) (node (lf 1477220814650114056) (lf 109959619117128) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 132507192107185) (lf 16845979722) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 11879456909) (lf 1026920777309929483) (lf 11879456909) (lf 11879456909)) (node (lf 16040452267) (lf 8043600165833586163756) (lf 16040452267) (lf 16040452267)) (node (lf 101553310987325458780586000) (lf 8486484176279750525014) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 17249018097) (lf 5682272791614206427148) (lf 17249018097) (lf 17249018097))) (node (node (lf 84122774184073) (lf 117656804655190) (lf 84122774184073) (lf 84122774184073)) (node (lf 16577454263) (lf 98962489573428) (lf 16577454263) (lf 16577454263)) (node (lf 120410684874907) (lf 1130493675550572552) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326247) (lf 7453223277486374420500) (lf 3326247) (lf 3326247))) (node (node (lf 18143888220177) (lf 810731500911099928) (lf 18143888220177) (lf 18143888220177)) (node (lf 141300197744817) (lf 1026920777712959542) (lf 141300197744817) (lf 141300197744817)) (node (lf 61029808365639) (lf 16845586458) (lf 61029808365639) (lf 61029808365639)) (node (lf 3424615) (lf 7453340374375221149722) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 1204357) (lf 3252619) (lf 96767761055776) (lf 1204357)) (node (lf 2886000675) (lf 83569326784536) (lf 2886000675) (lf 2886000675)) (node (lf 15235375299) (lf 981890277923455040) (lf 15235375299) (lf 15235375299)) (node (lf 61030076801067) (lf 16845668388) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 81000834017446539126980612) (lf 94564442800135) (lf 7453376422963449479230) (lf 81000834017446539126980612)) (node (lf 96218878664867) (lf 900805692481929244) (lf 96218878664867) (lf 96218878664867)) (node (lf 981897982089117834) (lf 8855473093253559795784) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2056403) (lf 8191029983444245594120) (lf 2056403) (lf 2056403))) (node (node (lf 14161207443) (lf 105559559241739) (lf 14161207443) (lf 14161207443)) (node (lf 16174686383) (lf 1116987273641558060) (lf 16174686383) (lf 16174686383)) (node (lf 14430134419) (lf 1117012562409160794) (lf 14430134419) (lf 14430134419)) (node (lf 3227913) (lf 87970325725196) (lf 3227913) (lf 3227913))) (node (node (lf 6107160603) (lf 125353386082400) (lf 6107160603) (lf 6107160603)) (node (lf 4228276267) (lf 1035926878798266420) (lf 4228276267) (lf 4228276267)) (node (lf 69825364451359) (lf 1130507969470382092) (lf 69825364451359) (lf 69825364451359)) (node (lf 3424567) (lf 7674566193072293806102) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1409359877) (lf 3539327) (lf 8191291205416773091360) (lf 1409359877)) (node (lf 10773348923200854310916) (lf 1026904284635856920) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 47833655337027) (lf 981890280339488832) (lf 47833655337027) (lf 47833655337027)) (node (lf 62129856897103) (lf 1130514568553513002) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 385035) (lf 98965375254580) (lf 111063962566726) (lf 385035)) (node (lf 130303739125901) (lf 8486466129995403804700) (lf 130303739125901) (lf 130303739125901)) (node (lf 6376005711) (lf 119853210615884) (lf 6376005711) (lf 6376005711)) (node (lf 7986667575) (lf 7453250292487068925960) (lf 7986667575) (lf 7986667575))) (node (node (lf 12147990677) (lf 109960223260744) (lf 12147990677) (lf 12147990677)) (node (lf 12282405043) (lf 8855473077860397006892) (lf 12282405043) (lf 12282405043)) (node (lf 14430134423) (lf 126452293746784) (lf 14430134423) (lf 14430134423)) (node (lf 3227925) (lf 104463000387596) (lf 3227925) (lf 3227925))) (node (node (lf 10477894764999764770828) (lf 1080990361923141643) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 4362592303) (lf 8412616117599299239990) (lf 4362592303) (lf 4362592303)) (node (lf 1585320401457250336) (lf 1130514567077117972) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3195205) (lf 7453376400973216923670) (lf 3195205) (lf 3195205)))) (node (node (node (lf 11074183301) (lf 83569326358539) (lf 7305793449980110340134) (lf 11074183301)) (node (lf 125906229436549) (lf 774704902915325980) (lf 125906229436549) (lf 125906229436549)) (node (lf 7896134315035445444742) (lf 1116998268758081600) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 131957436235982) (lf 1130525565012131902) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 1140957193) (lf 864791188308672523) (lf 1140957193) (lf 1140957193)) (node (lf 3154468903) (lf 1116978477951549468) (lf 3154468903) (lf 3154468903)) (node (lf 16040714439) (lf 126450951569484) (lf 16040714439) (lf 16040714439)) (node (lf 2105595) (lf 111059801817096) (lf 2105595) (lf 2105595))) (node (node (lf 7896026202252887867526) (lf 126450682920971) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 846776247694688404) (lf 8412580087702768582708) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 2039961) (lf 9150666050922397696102) (lf 2039961) (lf 2039961)) (node (lf 3178785) (lf 6272586620770541846548) (lf 3178785) (lf 3178785))) (node (node (lf 6375612447) (lf 702645109854011416) (lf 6375612447) (lf 6375612447)) (node (lf 12819284142) (lf 963870384271835190) (lf 12819284142) (lf 12819284142)) (node (lf 1603336999258325028) (lf 1130534358420930582) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3178845) (lf 7010483408616565243930) (lf 3178845) (lf 3178845)))) (node (node (node (lf 9740205138888510980100) (lf 85767007469579) (lf 7453376411968333201450) (lf 9740205138888510980100)) (node (lf 11879637157) (lf 8412535038512355262492) (lf 11879637157) (lf 11879637157)) (node (lf 14027399367) (lf 963880279876485192) (lf 14027399367) (lf 14027399367)) (node (lf 1153054011731837136) (lf 1130534362313244752) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 14026940553) (lf 1080963975187660854) (lf 14026940553) (lf 14026940553)) (node (lf 8781505959783715651750) (lf 819749698637578284) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 131955422773448) (lf 1035945568885276758) (lf 131955422773448) (lf 131955422773448)) (node (lf 3162371) (lf 8781325796003048243212) (lf 3162371) (lf 3162371))) (node (node (lf 10805780631) (lf 1117010363385823239) (lf 10805780631) (lf 10805780631)) (node (lf 12953510069) (lf 1080962874132234292) (lf 12953510069) (lf 12953510069)) (node (lf 1126020317460381850) (lf 1130507969201946632) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3260715) (lf 7305766418486741418004) (lf 3260715) (lf 3260715))) (node (node (lf 35736342700049) (lf 7896026202248525037592) (lf 35736342700049) (lf 35736342700049)) (node (lf 17248559281) (lf 8855473083357955145782) (lf 17248559281) (lf 17248559281)) (node (lf 61029808136231) (lf 1130496975696117792) (lf 61029808136231) (lf 61029808136231)) (node (lf 3391851) (lf 107762474844186) (lf 3391851) (lf 3391851)))))) (node (node (node (node (node (lf 286725) (lf 3285391) (lf 111061009776666) (lf 286725)) (node (lf 87046200935750735069642768) (lf 864774697781821464) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 5033730115) (lf 9150666024534118629430) (lf 5033730115) (lf 5033730115)) (node (lf 131407143526599) (lf 1130517866417356832) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 221195) (lf 85768349646859) (lf 8781559999676346351658) (lf 221195)) (node (lf 1450149) (lf 7379562406379015110684) (lf 1450149) (lf 1450149)) (node (lf 13490495625) (lf 8855419050058031251528) (lf 13490495625) (lf 13490495625)) (node (lf 1153054011597390000) (lf 7453115184498247565320) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 1204243) (lf 100064887291958) (lf 1204243) (lf 1204243)) (node (lf 62126769446957) (lf 8412580083304722071596) (lf 62126769446957) (lf 62126769446957)) (node (lf 1728595) (lf 8486529212276024311894) (lf 1728595) (lf 1728595)) (node (lf 3252619) (lf 7453178237092054122508) (lf 3252619) (lf 3252619))) (node (node (lf 88520954912905) (lf 119853210615819) (lf 88520954912905) (lf 88520954912905)) (node (lf 16711688375) (lf 8486466143189543338036) (lf 16711688375) (lf 16711688375)) (node (lf 794653) (lf 1130525561388253192) (lf 794653) (lf 794653)) (node (lf 3178801) (lf 108861583835156) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1335431) (lf 3473785) (lf 7305793446681575456800) (lf 1335431)) (node (lf 12013854883) (lf 1116976278525280280) (lf 12013854883) (lf 12013854883)) (node (lf 11953832472922519257092) (lf 1080969471202000960) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1630361895557480490) (lf 1130511269750145062) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 6346382602072256233604) (lf 94567328989228) (lf 8191264200311683235902) (lf 6346382602072256233604)) (node (lf 1417261) (lf 900805695837372444) (lf 1417261) (lf 1417261)) (node (lf 44535388921925) (lf 109959619362888) (lf 44535388921925) (lf 44535388921925)) (node (lf 1126035161941164210) (lf 6272613635771236352008) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 15944596496403) (lf 105560230330379) (lf 15944596496403) (lf 15944596496403)) (node (lf 132504104607917) (lf 9150548925446248644652) (lf 132504104607917) (lf 132504104607917)) (node (lf 14161584277) (lf 1035947768177016922) (lf 14161584277) (lf 14161584277)) (node (lf 3244301) (lf 8191102043237306908684) (lf 3244301) (lf 3244301))) (node (node (lf 981870491076804746) (lf 9329000544) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 172627486654490) (lf 7896071254737473241142) (lf 172627486654490) (lf 172627486654490)) (node (lf 105785658223678075989245982) (lf 16845471756) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3440955) (lf 8191102048734865047574) (lf 3440955) (lf 3440955)))) (node (node (node (lf 4630618117) (lf 702645113813434392) (lf 93469494558756) (lf 4630618117)) (node (lf 125905692565667) (lf 83571340214296) (lf 125905692565667) (lf 125905692565667)) (node (lf 56630687883331) (lf 1116998268757999680) (lf 56630687883331) (lf 56630687883331)) (node (lf 61030076833839) (lf 1130507971886301232) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1187979) (lf 98962489376779) (lf 130855440597066) (lf 1187979)) (node (lf 6936768500368374268044) (lf 9150566931048665137180) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 6375989319) (lf 119855223881804) (lf 6375989319) (lf 6375989319)) (node (lf 16577781943) (lf 7453340364479616499720) (lf 16577781943) (lf 16577781943))) (node (node (lf 30238650343447) (lf 109960223506504) (lf 30238650343447) (lf 30238650343447)) (node (lf 819754100241744018) (lf 1116987274044571692) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 16577650839) (lf 131949851967584) (lf 16577650839) (lf 16577650839)) (node (lf 3277079) (lf 8191246158425383026700) (lf 3277079) (lf 3277079))) (node (node (lf 88521223348365) (lf 136348502524010) (lf 88521223348365) (lf 88521223348365)) (node (lf 69823350956063) (lf 100062001201206) (lf 69823350956063) (lf 69823350956063)) (node (lf 7181459523) (lf 1130491477466808342) (lf 7181459523) (lf 7181459523)) (node (lf 3342663) (lf 7674755344256643710998) (lf 3342663) (lf 3342663)))) (node (node (node (lf 188423) (lf 1080947482513244184) (lf 122056931524646) (lf 188423)) (node (lf 10846928735012479320070) (lf 7084360458003596869660) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1646665) (lf 981894675969966152) (lf 1646665) (lf 1646665)) (node (lf 131407076245678) (lf 1130514570432561222) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 3288473609) (lf 963870384875814966) (lf 3288473609) (lf 3288473609)) (node (lf 7449600047) (lf 8486313016404165951532) (lf 7449600047) (lf 7449600047)) (node (lf 62127843434569) (lf 136347495776332) (lf 62127843434569) (lf 62127843434569)) (node (lf 1941693) (lf 8781650052977196253192) (lf 1941693) (lf 1941693))) (node (node (lf 13745439023113) (lf 136348502523980) (lf 13745439023113) (lf 13745439023113)) (node (lf 11437512784544503578646) (lf 900818887963639860) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6376087627) (lf 136347898544234) (lf 6376087627) (lf 6376087627)) (node (lf 3227941) (lf 84672327663636) (lf 3227941) (lf 3227941))) (node (node (lf 6375596055) (lf 9150287705672744402968) (lf 6375596055) (lf 6375596055)) (node (lf 175926222913568) (lf 8855419040162426601526) (lf 175926222913568) (lf 175926222913568)) (node (lf 130307497435301) (lf 1130500273828397082) (lf 130307497435301) (lf 130307497435301)) (node (lf 3514795) (lf 6272640667264605274138) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 286731) (lf 3441009) (lf 7010528447911373914144) (lf 286731)) (node (lf 88521156264080) (lf 864774699795087384) (lf 88521156264080) (lf 88521156264080)) (node (lf 13624713411) (lf 8043681241621995257920) (lf 13624713411) (lf 13624713411)) (node (lf 135805189808295) (lf 1130494776941264932) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1269899) (lf 1116978478823964700) (lf 8191246178216592326704) (lf 1269899)) (node (lf 96768164659336) (lf 864776896805077020) (lf 96768164659336) (lf 96768164659336)) (node (lf 58829979623499) (lf 1035937872303882312) (lf 58829979623499) (lf 58829979623499)) (node (lf 679987) (lf 7674512142180183867400) (lf 679987) (lf 679987))) (node (node (lf 1812127763) (lf 105562445021248) (lf 1812127763) (lf 1812127763)) (node (lf 11216124826914795126800) (lf 900814488574951468) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 6107586627) (lf 1035945570495938646) (lf 6107586627) (lf 6107586627)) (node (lf 3449251) (lf 8781343810401557757964) (lf 3449251) (lf 3449251))) (node (node (lf 1253525) (lf 119853881704455) (lf 1253525) (lf 1253525)) (node (lf 1581237) (lf 98963160825908) (lf 1581237) (lf 1581237)) (node (lf 53332690034775) (lf 1130485979237498892) (lf 53332690034775) (lf 53332690034775)) (node (lf 3375413) (lf 122055723565076) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1597579) (lf 3219847) (lf 7453376406470775062560) (lf 1597579)) (node (lf 8338730055520019054755) (lf 8412679151501408124952) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15369543875) (lf 8412679173491640680512) (lf 15369543875) (lf 15369543875)) (node (lf 131957302001836) (lf 1130525563401519142) (lf 131957302001836) (lf 131957302001836))) (node (node (lf 774704907278172292) (lf 819754097288069172) (lf 130854635290686) (lf 774704907278172292)) (node (lf 26941055082509) (lf 1026906483658948636) (lf 26941055082509) (lf 26941055082509)) (node (lf 42336231399437) (lf 981902372551442508) (lf 42336231399437) (lf 42336231399437)) (node (lf 8121147479) (lf 8191075019440519381000) (lf 8121147479) (lf 8121147479))) (node (node (lf 10182728842672787832836) (lf 105562176995392) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 132504104607889) (lf 1026915279752134700) (lf 132504104607889) (lf 132504104607889)) (node (lf 52232641470535) (lf 119855224012890) (lf 52232641470535) (lf 52232641470535)) (node (lf 3211535) (lf 8191120057635816423436) (lf 3211535) (lf 3211535))) (node (node (lf 18143888236557) (lf 136347495694347) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953559197) (lf 8486367065097252634678) (lf 12953559197) (lf 12953559197)) (node (lf 14967062734) (lf 1130491477332590612) (lf 14967062734) (lf 14967062734)) (node (lf 3375425) (lf 96767089967126) (lf 3375425) (lf 3375425)))) (node (node (node (lf 9463472261) (lf 819738704125280280) (lf 8191246171619522560036) (lf 9463472261)) (node (lf 15369347237) (lf 1080947480969691160) (lf 15369347237) (lf 15369347237)) (node (lf 98531217821735768226848774) (lf 8855464081656258527296) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 69826438291503) (lf 1130525564072607792) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1433739) (lf 1026919680415924276) (lf 1433739) (lf 1433739)) (node (lf 8707709974640019669132) (lf 85769021292572) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14027448519) (lf 131948912312396) (lf 14027448519) (lf 14027448519)) (node (lf 25233924214) (lf 107761266884616) (lf 25233924214) (lf 25233924214))) (node (node (lf 47832447049751) (lf 119852807847947) (lf 47832447049751) (lf 47832447049751)) (node (lf 1387137825643986964) (lf 819754095341912116) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1761481) (lf 1035953267077333092) (lf 1761481) (lf 1761481)) (node (lf 3162395) (lf 114358605185036) (lf 3162395) (lf 3162395))) (node (node (lf 846764701413228692) (lf 131949851967499) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 8523341855) (lf 1116992771199696950) (lf 8523341855) (lf 8523341855)) (node (lf 15504007363) (lf 1130500273559961622) (lf 15504007363) (lf 15504007363)) (node (lf 3195211) (lf 8191291199919214952470) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1237127) (lf 810733698323546123) (lf 7453340383171314171946) (lf 1237127)) (node (lf 12282290339) (lf 8486313007608072929308) (lf 12282290339) (lf 12282290339)) (node (lf 44535120437257) (lf 109958276939848) (lf 44535120437257) (lf 44535120437257)) (node (lf 202317723713584) (lf 1130534361642156102) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 5436219409) (lf 100064618610742) (lf 5436219409) (lf 5436219409)) (node (lf 16040468655) (lf 7379517379178834346028) (lf 16040468655) (lf 16040468655)) (node (lf 62128917192781) (lf 136347898544204) (lf 62128917192781) (lf 62128917192781)) (node (lf 1720444884563640382) (lf 7010429357724455305228) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1261021641035644936) (lf 8456339467) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 12282388631) (lf 900818889976905780) (lf 12282388631) (lf 12282388631)) (node (lf 52232909840411) (lf 1130485978969063432) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227943) (lf 7674566191972782178324) (lf 3227943) (lf 3227943))) (node (node (lf 35736342749209) (lf 774702705234247704) (lf 35736342749209) (lf 35736342749209)) (node (lf 12953575585) (lf 1080963973644025910) (lf 12953575585) (lf 12953575585)) (node (lf 1062975421309026468) (lf 1130514567479771162) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3457381) (lf 8191120065332397817882) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391859) (lf 8781415878990712094752) (lf 77978150488493595035746308)) (node (lf 1335331) (lf 900803496814116888) (lf 1335331) (lf 1335331)) (node (lf 14161600707) (lf 9150485886046581620800) (lf 14161600707) (lf 14161600707)) (node (lf 1108012517094375590) (lf 1130514568150859812) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 42334217805837) (lf 94563100622859) (lf 130853695766576) (lf 42334217805837)) (node (lf 7181033515) (lf 8855301932278463594524) (lf 7181033515) (lf 7181033515)) (node (lf 99740291233317385855918090) (lf 109959619280968) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2023635) (lf 7305586267904576503816) (lf 2023635) (lf 2023635))) (node (node (lf 12013707411) (lf 981890277923356683) (lf 12013707411) (lf 12013707411)) (node (lf 11879702701) (lf 981879282807177260) (lf 11879702701) (lf 11879702701)) (node (lf 1728659) (lf 1035947767908532314) (lf 1728659) (lf 1728659)) (node (lf 3383707) (lf 7453205258689818394636) (lf 3383707) (lf 3383707))) (node (node (lf 1253513) (lf 119855828156506) (lf 1253513) (lf 1253513)) (node (lf 2040001) (lf 8486529193584326639668) (lf 2040001) (lf 2040001)) (node (lf 69825498701855) (lf 1130494775330652172) (lf 69825498701855) (lf 69825498701855)) (node (lf 3522869) (lf 6493974572352735019030) (lf 3522869) (lf 3522869)))) (node (node (node (lf 7158066364012550996100) (lf 3408255) (lf 8191264183819008819232) (lf 7158066364012550996100)) (node (lf 55528894341157) (lf 981868288093667352) (lf 55528894341157) (lf 55528894341157)) (node (lf 15369543813) (lf 8486484164185122619456) (lf 15369543813) (lf 15369543813)) (node (lf 62129856929871) (lf 1130507971483648042) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 385041) (lf 900818890580885556) (lf 122058944790596) (lf 385041)) (node (lf 97318390292645) (lf 1116978477548535836) (lf 97318390292645) (lf 97318390292645)) (node (lf 1695823) (lf 1080981565829988428) (lf 1695823) (lf 1695823)) (node (lf 8523800631) (lf 7305658325498614562824) (lf 8523800631) (lf 8523800631))) (node (node (lf 10537345173) (lf 963880280480464968) (lf 10537345173) (lf 10537345173)) (node (lf 434227) (lf 94566456492076) (lf 434227) (lf 434227)) (node (lf 12618104422856248672326) (lf 125352782102624) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3326223) (lf 96766418878476) (lf 3326223) (lf 3326223))) (node (node (lf 1946378253) (lf 9329164384) (lf 1946378253) (lf 1946378253)) (node (lf 864795044384964764) (lf 900819986133090358) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 6510338081) (lf 1130500273425743892) (lf 6510338081) (lf 6510338081)) (node (lf 3522881) (lf 104463671476246) (lf 3522881) (lf 3522881)))) (node (node (node (lf 10000375941) (lf 83567984181259) (lf 130852890460196) (lf 10000375941)) (node (lf 99517413499013) (lf 6715389547731715719196) (lf 99517413499013) (lf 99517413499013)) (node (lf 118211393151171) (lf 9150620994035402981440) (lf 118211393151171) (lf 118211393151171)) (node (lf 110621361574202983892762670) (lf 1130512370872401982) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 1695919) (lf 1116991672695062580) (lf 1695919) (lf 1695919)) (node (lf 3288719399) (lf 8486529180390187106332) (lf 3288719399) (lf 3288719399)) (node (lf 14966972619) (lf 1080989262411497548) (lf 14966972619) (lf 14966972619)) (node (lf 2040055) (lf 108860778528776) (lf 2040055) (lf 2040055))) (node (node (lf 118209782145171) (lf 9328918604) (lf 118209782145171) (lf 118209782145171)) (node (lf 12685058213) (lf 864790089602433076) (lf 12685058213) (lf 12685058213)) (node (lf 16711868569) (lf 1080990361923174502) (lf 16711868569) (lf 16711868569)) (node (lf 3293467) (lf 7674521155976508391444) (lf 3293467) (lf 3293467))) (node (node (lf 2214846491) (lf 6346382606463792283672) (lf 2214846491) (lf 2214846491)) (node (lf 12886466742) (lf 8486466144289054965814) (lf 12886466742) (lf 12886466742)) (node (lf 55531981545509) (lf 1130517865746268182) (lf 55531981545509) (lf 55531981545509)) (node (lf 3342673) (lf 6051252716781923729434) (lf 3342673) (lf 3342673)))) (node (node (node (lf 40133852274697) (lf 864776899690758172) (lf 7453367404769078444074) (lf 40133852274697)) (node (lf 15503646887) (lf 7379517370382741323804) (lf 15503646887) (lf 15503646887)) (node (lf 1477224663142137864) (lf 8043744296414825070664) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 141303419363537) (lf 1130534361910591562) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 14026940557) (lf 1026920779927552054) (lf 14026940557) (lf 14026940557)) (node (lf 12819226791) (lf 819749696624312364) (lf 12819226791) (lf 12819226791)) (node (lf 101553901283135817486237712) (lf 8855419057754612645974) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 17249018049) (lf 5903633720499123699724) (lf 17249018049) (lf 17249018049))) (node (node (lf 10268893333) (lf 117654187327499) (lf 10268893333) (lf 10268893333)) (node (lf 12282290327) (lf 1026919677798481972) (lf 12282290327) (lf 12282290327)) (node (lf 1126021967331868874) (lf 1130494775062216712) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3162411) (lf 8191102047635353419796) (lf 3162411) (lf 3162411))) (node (node (lf 35736342732825) (lf 810731502253277208) (lf 35736342732825) (lf 35736342732825)) (node (lf 12953559217) (lf 9150611981338590085174) (lf 12953559217) (lf 12953559217)) (node (lf 61029808365607) (lf 1130534358689366042) (lf 61029808365607) (lf 61029808365607)) (node (lf 3457383) (lf 7674701303260138422298) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 1335429) (lf 3375481) (lf 7305766425083811184672) (lf 1335429)) (node (lf 11476967587) (lf 1026904284635693080) (lf 11476967587) (lf 11476967587)) (node (lf 8338874188302428700867) (lf 105559559340096) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 61030076604459) (lf 1130534359360454692) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 81000834017453136398098442) (lf 94564442800139) (lf 8191246185913173721150) (lf 81000834017453136398098442)) (node (lf 783720904639398026) (lf 8043681221830785957916) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 113263322349706) (lf 9150620998433449492552) (lf 113263322349706) (lf 113263322349706)) (node (lf 2056371) (lf 82472499068936) (lf 2056371) (lf 2056371))) (node (node (lf 12013756563) (lf 105562445185088) (lf 12013756563) (lf 12013756563)) (node (lf 132504104607919) (lf 94566456328236) (lf 132504104607919) (lf 132504104607919)) (node (lf 14698569923) (lf 119855223930970) (lf 14698569923) (lf 14698569923)) (node (lf 3260681) (lf 7453223273088327909388) (lf 3260681) (lf 3260681))) (node (node (lf 85232590831888008332066826) (lf 125351037239307) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4228210715) (lf 98964503085108) (lf 4228210715) (lf 4228210715)) (node (lf 69825364418639) (lf 1130512367516958732) (lf 69825364418639) (lf 69825364418639)) (node (lf 3473719) (lf 8191075027137100775446) (lf 3473719) (lf 3473719)))) (node (node (node (lf 2483101701) (lf 9060319243) (lf 114359947362336) (lf 2483101701)) (node (lf 11611185315) (lf 1035911484024815640) (lf 11611185315) (lf 11611185315)) (node (lf 56629748359235) (lf 1026926274868412480) (lf 56629748359235) (lf 56629748359235)) (node (lf 69826572574799) (lf 1130517867088445482) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 253959) (lf 963869285364187188) (lf 114362497499206) (lf 253959)) (node (lf 97318390243469) (lf 963856089278496796) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449747535) (lf 1026940568519524428) (lf 7449747535) (lf 7449747535)) (node (lf 16712130791) (lf 93467615510536) (lf 16712130791) (lf 16712130791))) (node (node (lf 12147925125) (lf 109957605818379) (lf 12147925125) (lf 12147925125)) (node (lf 12148170915) (lf 1035922480751755308) (lf 12148170915) (lf 12148170915)) (node (lf 14967038151) (lf 131948912394336) (lf 14967038151) (lf 14967038151)) (node (lf 3277077) (lf 8781505939988143390732) (lf 3277077) (lf 3277077))) (node (node (lf 88521223397525) (lf 1117019160485757030) (lf 88521223397525) (lf 88521223397525)) (node (lf 4362592287) (lf 8855337975369133785142) (lf 4362592287) (lf 4362592287)) (node (lf 1859683) (lf 1130517865612050452) (lf 1859683) (lf 1859683)) (node (lf 3162439) (lf 7674737329858134196246) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13221666949) (lf 83572212629528) (lf 8191246172719034187814) (lf 13221666949)) (node (lf 8412526040113556504708) (lf 7895981168451274506268) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8486430125394151096454) (lf 105561572851776) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131957436235950) (lf 16845881406) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 2214731789) (lf 864791193341919286) (lf 2214731789) (lf 2214731789)) (node (lf 4228243499) (lf 7379508371979579588652) (lf 4228243499) (lf 4228243499)) (node (lf 16040845519) (lf 1080990361923141708) (lf 16040845519) (lf 16040845519)) (node (lf 2056429) (lf 8781559980984648679432) (lf 2056429) (lf 2056429))) (node (node (lf 963870386017198214) (lf 7114162187) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 1499191) (lf 864790091615698996) (lf 1499191) (lf 1499191)) (node (lf 16711753881) (lf 1080990362862747750) (lf 16711753881) (lf 16711753881)) (node (lf 3211553) (lf 6493947549655459119124) (lf 3211553) (lf 3211553))) (node (node (lf 2080595991) (lf 7895909108658213191704) (lf 2080595991) (lf 2080595991)) (node (lf 1581121) (lf 981884780768084022) (lf 1581121) (lf 1581121)) (node (lf 1603336999258325028) (lf 1130491477735243802) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3211615) (lf 7453205266386399789082) (lf 3211615) (lf 3211615)))) (node (node (node (lf 9740205143287027277830) (lf 963856091224653852) (lf 108863060230186) (lf 9740205143287027277830)) (node (lf 1368229) (lf 819740901202378780) (lf 1368229) (lf 1368229)) (node (lf 114912455614601) (lf 981894676372734024) (lf 114912455614601) (lf 114912455614601)) (node (lf 1153054011731837104) (lf 16846143582) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 11879587985) (lf 1116992771199516679) (lf 11879587985) (lf 11879587985)) (node (lf 1450033) (lf 7379562415175108132908) (lf 1450033) (lf 1450033)) (node (lf 114912791167120) (lf 117654858498134) (lf 114912791167120) (lf 114912791167120)) (node (lf 3187075) (lf 5903651734897633214476) (lf 3187075) (lf 3187075))) (node (node (lf 10805780631) (lf 1117010364392734806) (lf 10805780631) (lf 10805780631)) (node (lf 1499317) (lf 1116991671688069172) (lf 1499317) (lf 1499317)) (node (lf 794715) (lf 1130511267736879112) (lf 794715) (lf 794715)) (node (lf 3309867) (lf 7453340371076686266388) (lf 3309867) (lf 3309867))) (node (node (lf 53328528744465) (lf 819738701508034584) (lf 53328528744465) (lf 53328528744465)) (node (lf 17248559265) (lf 1035927978309894198) (lf 17248559265) (lf 17248559265)) (node (lf 65427854647335) (lf 1130500274231050272) (lf 65427854647335) (lf 65427854647335)) (node (lf 3441003) (lf 7453376403172240179226) (lf 3441003) (lf 3441003)))))))
set_option maxRecDepth 524288 in
private def p34447 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c1c0ce92268e171cdc731877323a21c2c6c187c524051cde36d8de31c56187c2058d27089a0674386c7c7018a1c3439b51d18ed61dcc37f870b0e321f148e85225a38a488c046920f0d261a6c30d91611d06394416d8e211c7635e426480e7244a03dc91680d723fe38f4205844d0f7e1f1437f870b0e321dcc03e800704d148b68b08de5239a01bc1ee80d906be13441358e4124571dbc0f192298e0e489e39880c4a44b1b7c36e8683243d488e179922186e60f7290fd1cb05b61b6c8e68de51c7638fc6bc84c90cd634a40ce921d818a1cb439886ff0e0e1c643e191d1a3a201f205cc467238a483c349869b0c3645847418e5105b61b7c36e86db0172485c2448683167a26f46ab8d291abe1924243920d05e6379471d8e39033a1014062844d0e62486e40e87c2a41b45841ec83dd07be0d7c18987870dfe1cb43b580c504d6483290cc2bb0541485e23384892415484e3b987e30f89482e044920f0d261a6c30d82db0dbe1b74341920b2426398c3b5876f0dfe1c1c3c38731242a19ac7348df11cf213240f180c4a42b355c14a830ea427022416d8e2d1bc638bc25f866b03c6355c908c0c5052a1cd48ea830ea41f01a40358e28a417022416d86db241612fc3358d571a520a5418787870dfe1cb43b580c51cc648360ce8de2a4171b6c7168e691cc6132490540b9a38a3a0c05c8e50a4171dcc38587c5089a113c205852d1ce2135c2d940b981de02cc027808d05b6481405c84891c7e38b4179920984d2481e10b82a4a40b03ac05982db0172398c8b48dfa9cc7087413440b981de03ac05c80b30ee61c2c3e28e6322d2380a731c467089a10142448e0721ee398a901c40b0899480615380aaa3ff023436d84a0a3fb1b6c8fa51fb80620a928fcc06904ce458c10b8e3505e60a928fbd1a71bfd47d62a585b2a3e71b6c26284c923e3392c88a8e48a3df040410a5161811e45828f6c3d916830e0c1ee4b3d8cd639ea456cb3d23da2d02452c8ad114e190c45251ed8c862d128f5d1151cd547a66f691151bdd479e03c800502a10c4618880c4a3cb20bc3c451e38126478626680d8a3b347640624c61903a1d1262acc6118b6190c62a51df8dbe1b7433f51dd8e8a476e40e8730a3b31ccc8ebd10b02a10c4639a831123ab1c2c3c651d383be078c6ec51d1801211328e7c61f1ba9473604380891bc9472e07780e71b09472602c91c7811a02aa8e2c2f723870dc41ee4ae78c862b9a8e0cde503be37328a9c08d038e454a8dfc82d0e81461e0339186a37b019c01f80e502d246ee03c91b9818a45668ac8718a36f201c3aa51b5844a0a928d9c37107ad46c61af83df234946be16b8069018a457c39883df0e0e0f5c3b7835f04cd46b68b183df06be0f5a8d5c08d015146a60ef8150a34f07048c751a5861a444413351a3905a1daa8d0c82f0ea1467e37086df059a0b4404882f3233b087c152519b905a1efa8ccc82f0e5d465e17683f307b146563ae8206a3270a544455191818a45643ae518f8db6463604781a4a3171bfc38c8078a3130fbc1ec5187821e0314396872f0e621bfc38187070eba1d443a28207033e163c0a95185822605628c1c26723031d1c4038770a2ff054403c917d8e8220b438c475f8ebe45ee417873aa2f320d440a516b812245aa8bbc08d22eb013c05551038126440a8b9c749043a099c8b8c70b0ee545be41b87fd90621ff28b6c773018a1c2c39a51618db645828b5c2f3054145a61b9916787de0f5a8b2c08f22c102fe06080bf22c708741335161823606a28afc30d22bb03148adc78722b320b439651578db603bc18687870dfe1cb406284b90976453a8aac40f0bd1454e02b80a6a2a31b6c26384c3229f39bc88a8e769023032c1ee47118e2220428a6c6db2247023c0d450e18d5643823d0c2fb07b11c5638a87a08453448c3d14227844e08a4353514b84c20d928a4d12f228f44ec41951458d5a1b3a8a1c6ab0de1448689087a2a2830cdc89fc6d3069a44f6410879190621e42387c8230e1e1ecc1f1513b8e2e207c369513985fe0f8a89bc125069944d635586d2a267441c01b51318e2e1eba897c6b70de144b610083e4a2571c5c3d783e4a2530f941b391278f5e1e6641a87988f271e4c1f2870f0f6544964199123906a1e3a597c33506992c6e0a5836690332cbc2c28b1a8e9b206434847138e261d32890c835103d447e387879d06cd1f6641a87d8865f20943c9431f865e0c7c06c511d806200cc2e9511b8d7a052c29c511985e20a7a282c6ed0cda20cc41a880a89fb13f40668504a22f1adc1e28364a22b024c26a84150949444e18791118ed6443e4168786a21b0334107418780da03e40c38082a217201c3a3510981a2035401b51078442088c353510580e6135422e510389ae1292880c489010543fe33e868705de43f626f80d8a1f713442d544f9897213e287cc0f902f6083a87bc0f900da064c2438082a1eb158c87790f39b0615bc6c3449d8126103c24e50f1899e01cc23c840d08bd43be26885aea1db01b407e848501051276266849ca1d709741248036a1d30ed437450e785ea0a82872c6d10bb6438e41087eb90621faa870c6d10dde207c86fc8351065437635786d2a1b71ac436950d98a2a145c01b50d7860e19c286ac33907760e8a869c22505e209ea868c3070561433e27684f119a1) (ReplayFast.packedGroup 6 0x48948b58e42a44b390c8cf808d054e488c0ba8e83098a022c72882f3054a46240188217229a48948d780eb1c1548960ec81df1bbd488e0408ddaa3cb1de48f2830ea42b06ac0cf4d95855236520c3c051030d48366028c010c762fea8fec03d00f102069118080a3b738ac2fe8e66810302040ba5179905e1c928aed15d061d05d68e28e30810302040ba86db22f2445473a51799d0643d62fe8e6c967f0d7c8b148a58db6378c6f785fd222a37b20bad16102ea37d238bc08d114905ee36d80ef21de38b20bace8302ea187c040856b02f5195e38b88330de105ee36f86dd0db605ea2cbc69122f21fa20bdcd2f0c7619fc6964175a2c247340408e831ca20b6c8e286db1c42379403485fd1c7644541e9817b1c7a390426281e30ade0314396872f0e621bfc38187070f0e1d443e7876f02ea165c133835f07ae0f7c189863f8c7618cc6974597854e1b6c2fe8e3b222a38f426286df0dba004400a8219033e126424a8e11035618cc32180971a62266c6cc868301ee11fe02c80a682eb01a426282db018a1cbc38187cf0e5a1bfc3c391af061e00543198498810345847418e5105b6471436d8081222a0f4c2cb92231c4239046f28e3d0996022c0bd806907a639040f18175018a457c39883df0e0e0f5c3b7835f04d505ee03780db01d603bc07380e11bfa38fc6bc817b1b3105d61e98e410ade078c045806922c20a9c31f80c501b603bc07380e11c7e35e46cc921708fe05d231fc2a7011601a439787310e061c1c3a887cf0ede09ac134835f0022005440883dd033e125406781ab012e02b46cc459781020f4c8b08e831ca20b6c8e285970c7e187c5958de30cae38ba595c08900d20874731829b131f1db439bc82f0ef1195e74191c51ca202042cb863f0c3e1b6c34d86930ade184c693463f81120f4c36d911522c201bc6f78e2b1ce6078c10e84cb235e036c07580ef01ce03847028e711b0636840bdc17b009e11fc041459781120f4c36d911522c20b6c15382a9055618fc33583090b2e37bc7158e7303c601a473184cb22d916768ed876e8b2f1b6c30f8b2b0b2e01a439b898e8b2f131430f8b2b0112165c383876f1cc638c22cbc6db0e62201406286570b2e167468c4b2b9b4a386c73c808d00b2229607b80aa8c7f0f4c8b082db0c7e131430f8651100a1c1c3b788a51c5e2b660348e62914b1b7c36e867f0db627146968e630e6f15bc6f1463f87a61b6c88a82db1c5639cc0348e6309961dbc3838805052a19421e9c4db23f902068b08e831ca20b6c8e286df0dba1a6c349861b244a0f4c0468081054e0aa431f88a50d0603dc8ff87370c3e298c70b4737a406483c36d8d270ca22014383876f1cc6378c2b58e2a8c7f0aa41538089241e0b6c36d866b06120a546ad8d270e6e18fc07b8ad9018a06746fa4ad9811a483c39887070ede398c7078a6380b202aa39bc089241e38b47348df11cc6132439b876e914b0a546ab408187a6489404491c5241e1a4c34d861b22c23a0c72882db0dbe1b740408de3043a398c3b5876d0dfe1c0c3c387790536187c6f791ff0d0637c4077866b2429020636f9225114a0f4c0448081238a483c349869b0c363a0c72886dd16561a0c5318b3f167a2b626c9c6351a552b66046916105b61b6c56c8d571a52357c05181750c92472c25080d724192cfe04486db1ce2480c71580ef0cd608748d7819d1a512cae91283d3238a1a4c34d861b1d0647fc73a8a638db6187c2b58d26914b0f4c912808901024714349869b0c3645847288e830dbe1b7436d8b2b16762cfc91b82990c3e192434180f723fe38ac6f7819d033646bc53180e702ea43d21e9d2250112471490786930d36186c8b08e831ca20b6c370919f07a607449058d930556038491a80d71149364e0448d971b22364c73180eb03ae45b2452c6db114a2cac59d8a630c3e066c2508deea4171b6c90550f9812612821e9c0811ca23a0c36d90f907a6482e25f84cb099239a48778e6aa1f3458406d80e701c235ac0ba90f887a7467c9128089238a483c349869b0c3645847418e5105b61b6c1e980cb019a48d415585af24550f4e8cf922501024714349869b0c3645847288e830dbe1b741e98683241648dc1558d9f1b22368c335846d15b205d46b5523796762cfc31a88ac87a70224907916105b61b6c877922b05560f4c91a522b8112365c6c88da52456398a91ac2db0db62cac59d8b3f0c6a48321e9d16100de1b840bf8215041e0f4c8c281d2a467031404d92318e5a20b4391522f80b602aa916c0d709fd48969118e42a42f023402780a695b31b6c694819b15b105d603786e10172020c0bd8175039d02e6370804f00a2074a040d1c5241e1a4c34d861b22c23a0c72882db0dc21b7c36e86db08ce02e48cf916b010236647108de51c760384264870b1af212243418e3f0cd634a40cd8ad922d20742385c03b23a201f41348719002a1bfc3df844c8103458405c919f22d6473423391c50d261a6c30d8e831ca21b6c9128081242e1c2c902c093099a1282040c0e701c235ac0409204a44b482c07780e11b4502e623391c50d261a6c30d91611ca23a0c05c9223239a489491691cb241548b638591ff899a47fa385c2db0db6480c38580e71ae2360c87a861f1a4d480e26284c91ccd1c2e90786db0e1638a46f68e671cc6187c3b78d270e6f)) (q (ReplayFast.packedGroup 6 0xa4e334865e85131ad42c986f084fb4964928833b05121e8c41a87af04fa391c1438e1507c6499a13ed251067637a48b08dd1054e356c71b829305121e8c41a878f05520aac6ce92611b72042413e925d866e0d2a928c33b05121e8c41a878f054e0d7c19c925d246a356c71b829324a2389413f82831c2a0aa4723525186be48d41538d5b1c6e022492882a9055a391c6ce828d1afa03d48b08dd1011e1b6c0d491a7004a00cc70081d9237a12dc06c84a505de39642628e609ab7023c6ad5251811e0a9c70a834b05160a1c6be8e4724a236741558e37043e0a8a928c0e724c645846e892611b7204240b389bb24a2499292ec35f067637a491ad25b07b90cee91a833a9ab70a8c5afc03122990cee14487a3106a1e3c935833b07822d7a19dc33b0772356c8b0926898bb085c1514b5f8d361b7c62e838306fe2d7c1a582310bd6497a62ec69b0dbe2ec492e834b04623172935c33b077249aa144c28907720cec1d4833924d70cdc93491611ab60f0492e8b5f06fe2ec2934c2a71bca024415182a1003e087c06582e91bc2379c15780ab1b210cee19d8df4a4cf1a6c36f85eb24be2ec45fa823724b9497e1c1837f16be08dc626433b867648d61e586db1a5e15fc6a1521784620e5c1c78d67173e0d2c601c7970f720e7641590da867745841ce83b90d3e1a4c6ad83c1067608c413f837b176249741cb8c0306962d3e355922a86770cec1bf838f17610cee8b08d5b0d361b7c19d8b4f17620e5c60186ab246a317611b85eb17e90cee34f869b0d261b7c1bd8383071609dc5af8c5d0bd6314c355833b1899356e34f869b0d261b7c602837b07160dfc13f82771ace2e7c2f58d5b0d5a354c19dc2370b824392144c3a5074e0cec19c8337052609f613e9259054e37a46be91611ba20a246ce80f1242e49840e08db91c0205948b08dd101e2485c0e08e0103b249846dc806702a21d043a3882d100e1ce43b8926522c6012471282811c290a2615682ab1c2a0a24723427d8db6497c6f4808f22c237449338e010352469c08a8d9d1b7203740b3827ca4cf45846e880e502d209f6931806500f21c6438d882d105e1dac39d91631c4a49946ce82ad0556385413e8e46a4cb023c36d92611b7204b40d581a4a4c3023c36d9260a4c7023c36d803b007a36746dc9261822a070c0d3525fa4b60f6492ec383071e2d3a92cd25b23da49641ec525b85f60bb4040525987da394292bc33907960e9292ac0f322a5494e0b481671b5e469c6c64833906a20cc8a152518e7620bc38d513b866e0e9489d87a2a49f379430f8deea1e743cc6b8524d8d0e198a925c69b0d26492630b8666a48f0b5416b8e20a48b137c2d75243a44a399a37fc4c709861bfa920c0f1242d48fe08a914ca47b36c40b28dc8a46f01bc91b523b8cbe199c33484b7062147b691c82fb23d948e617f8080a46f0dcc0ac522983220fbc07c820c900b0cdc40251d7a3ae01a43998771018a1934136520b853603148cc87789b2b20b43bb4bfb97f636546cc51fd8db638f488a8e3aa35f024417982a1054a0a9c10b91aea3970f7c18951c1843a17f413651ad80d2458c13585fd1c75467e06291758b3a458a736c81d0edd38766e68db51af238460b381509aaf039c0708d6a97f70abc1558e1097371d845a0c81d0e3926f636d8d83222a36024ddc06923f922b630f8e2a8e071b6c26284c90dff38ac88a8e288ca3019c06291dd02a905d636d852d0a6a16cc7174081810205d20cec0ef0189020604086ff1d0639448e286df0dba1a6c34987030cfe184c73a828b046201a416d86db077244541b090f50ca248dc8cf824b23fe2cf46af89bd1a522e6c324915d066e0674402c34b04520e92383c8350f45194632882951c851c0e04086ff1ca2471474186df0dba1a6c349867f0c26387436f828f0dc239d432882c90e0618cc72182a9246d1c0e04988ad05520abc6cc80f122e9194617991ec86c3039c07091cb23fe35aa040c0811bb6471471891c50d261a6c36d8e831ca21bfc1b083d706be020432880671cea445430d808905b608748b1876d0e061de414d86df0dba19fc8d683071cda17f46ab4651968219442fd8e3c8ca3019c1eb835f1d060b6c36d869b0d26024c88a861b07b2035c17984a51c4238ec01984c90bfa453462989bb04d647043b787070e622014062830b0ca12d066e685fb85e60f621b0c08106c217ec5a08dcc8bf70d8437f8e51238a3a0c36d869b0d26482c88a861b0bf62d0471045fb8db64454049806705b617ec1c183ef07ba035c17984a51c7637f40198403099217f407581d9229a2fec526814b08a21f0c8e69228a41738f45a0c2f316810d8604486ff010239448e28e830db60fbc7188ddb1c16076473a80eb06c2445490552258db643e2911c0eb01ce35ca37fce510dfe03ac91183ef1c15488e37f8175244a0874741861f00d2022c72882db0dbe1b741eb835f22c61db4381877905360c14184867f18b51bfe74192250c3e488c0ba84c50116394416d836103b2077c37f82ab1c16369c8d38df4a35b314c62a863b18bd1bfe10e806905361ddc3bc86ff0e061e1c3b691ad061917ee1ca838907ad0d8610e806905b646bc06282a90e5a1cc437f87070f0e1dbc73191630bf60d7c1b083d707be0e5c1c783130c762e7c6b39235869648ae89e86d0a44b) (ReplayFast.packedGroup 6 0x135c250533f8db64cec7144e27810e019406286db08164cfc71380d70b5d389e048872f105e1c04396882d0e32021c03282a5042e087c707803f002e01f4085846b1c4d4cfe205809100ca0314398881d0f861b6c2fe84510a5a16cc06b82a5042e45b299ec6db2677136c99cc53f0b654cde032931ca66b0b9c04381e100ca0314398881d0f861b6c71e8e21266e38ec1e984db266a373299bc0650db6102c2fe8451261a14b487d8e3ea66b16cc08783630a5a194290cc6db0816486423690ef1cf9486604880650db6112c03e852d007600fc2d98da91c3e035c90c52a98e6220743b7872d105a1c64722809105e238cc1dc92c300ca4aa41748219255e0a941338163004e00c41af836302b23772999d27d1c854cc61b18010a65f4cb47338e3b09724bcc734532d8876130425d8e3d25e639c2995c2d905c6388a994c6dd0dbe0bd433192fb0d0d48260328e291c76024417a9208a64f1b6c92252f1887638f497992f0a64b043c1b18650a64715a473f531d8bfa45b215cc2e90571194e98e866b0ca64c8604980650db611b498c863326414c6604986db26314c8627d858f26354c6698c930ea63f0d7c1ee52ff81261b6c266810325fe129298ec06508da024c36d859b2637112c98cc40309454c5e01d809ca43b17f490e531582fa085295dc06501220bc41528e2b004e00d410b821f05ca385c062803f0e5a45b441685f32576476a989c06522c54c465a0877aa44b13649125111862644448b1530d89720194205930ca61f0194986c46d08994c2e8b1876b23a24c0641685f30f0e4c0432f522f854e48ba70dc06505e20a94717821f05c64b9c70d530981ce03746cd53078fa613da97dc091054a009c37086df01220a8415280d9043e4bea982c4bd01d2019423684fb0b1e113a981c44b00f614b40b1815aa60319a418952ff8052036297ed0f91cb14bee07b82d0a5f3024417a82a5006a1b6c26c84a4a5ef199c97ac5f322d94bc60328e3d1ce2024417882f501d24bc2979c4d30d361a4c04882f105ea4922978c2a508da38ac10f82e31c2e4b9e062803f25cd4bbe74085351bb94bb61cf8dd09cc34a7c730514f8db6453a730ce3705c23982975d291073e373472086eb0a6a169a974c0c525cf1cb4416871900f94b966fe81ad1b694b8e236816700f54b860b38152a5bf01940b48152a5bb09f49278df6a5b7187c24c52d98776081296bc6db0dd615bc564529f85be4a7a90ec06524394b56375810f0ade067c2c385a4a5a7445473952d18a6a1942937c16924dd480e9018e6f098239da967c72d01894b3695182d91c6d456e8ad80c4a59747346f292c9843a45b28f4c6db0986131c8f4515ba2b60c4a963c6db0986131c72c91151cad4b1619282a0a5874b0c17282e71c494b0e71982e31cc147ae8f58e72a5830f8461e52bb8e324aea95fc61308c54af62fe8e62a2db45b41344e038db613142648e02a577117c233807ca57304f429548179062205c3484be987762fa25d4c6db17520f2c61e4e279c4e14a46d952af80ca4aba95bcb410f154ad6032807ea56714b42d652b1831e073a957c03f00f14ab60b480e505ae0042955c5f30ccd4aa672282b71c3d4a9e36d86930d3a0224042808b1bfa366471e91fd222a47fc29a854d1c7e16e44bb52a580ca46ea951c2df05aa391a8c5c065231518363068666a54300ec01e8d9724c236ca37fc6db0dfd4a7e1738e44a3cf0f84189517f8b7213ea008c0650e921f8c3b982670022001c8bf474980ca1c843a491e6a2a3132c8a8459d8b3a09aa5f4c6db07822fa2701ce05222a380a8c5d18b0e594a7626180c4a537391c1b18dcea53331843a95199802e03148cc8700a52f1f8c3bf519d9c2638d4048919ca52b0dcc895529385de199a948d28d1bed0ade10f82b6a51f01bc2a0815aa51b0e7c722528b843e0b32944c2e91c414a1e08992368573023415c82a0a50b48c406252838e5e0312940ce3524ff0e7c723527d81220bc293dd26b07cd0ade04882b7054536c65cd82049b1b00ec01e8db11b1a11fc6db527996821c9a93bc2ed07b149d68a6811503a949ce1e083e2a4e320dc3d2c8310f4949be03280e503b208140a88c610ec10696403877c812b1b8404786db034a453408a81d5012a45849298dab02d6371a395c7ad0e5549b63bf87e30e5111fe04680f5057e11fa8cbd1971bcd49ae41187b285e3089417882a4a4cf1f8c3845159818a456403d5191a3220822932c8070e65497e33c8662a2570fb41eb47a3a2561e8a411c8251045485e39a80c4a36b37a48b08dd0a21f05941a648a7866e0d3213ec27d24ce49646fa88a71cbd2f9672386e10db61b741ef8401035206948d38031022a06ac6ce8db9010a038402180990e4a20bc3c4830d05a60b541528e36914f458445386e10db61a6c34986dd0dbe443c932925f08020e3c0d491a700620b3416882a504fe035c17a86130b5e19fc5f28b9f180a0cdc90b4be58db60f2c5f28bed241a1644866510f914e1b8434f86930dbe0dec13991b504fe0e0c164926a8eef1ddc887830ca4d72d0c1e08b08914f1b8436f8091011a0b34453526784fa49649335269a4b60f62933cdf50d3e1a4c8b0828306f6397c92f832124cb2d0c1e58af8a4bf497c1dd83cb18bd497e60283c1176149461f19131a2621e8a19dd13d0695))) (q (q (ReplayFast.packedGroup 6 0x4c36d84550b664d4c961853f092d367e04882e901b1125e36d85b30a5a4d4c04381e100ca0314398881d0f86113c71493250a82374a227c06508da113a22ac1e10026021c03284db09be135c96180c50e6220743e184551c5238ac20592b288ab021c0f08065018a1cbc41787cf0e5a20b439184d709b6035c068932308aa11b49a68e6725d6125c24a861f0012367a22ac08703c20194062872f105e1f3c396882d0e32137c26d84d72646115473392eb1c374d2424a4455873e021c0f08065018a487495440138026369422a8e5e9b4b1b6c25e84b923d511560f0845500264c8c04380650db64e0c96180c50e66201c3f0938700e636947178e330dd6266c2d2839f0b7238846fd82e901fe03626d2c6db222a021c0f08065018a369471c839f1c354bd62a2815a9c371ccc40387e10e5e20bc3e781e12646021c70d92a89c73119c039808703c20194201801525ea117a6d2d381073e1b6c88a80730e66201c3f0872f105e1f3c0f09323010e4aa46d286eb0b4a322c71c82e925760ca424a84ef1a6138e68fe849508f6129c71c53878db61a6c3498e6b1cde186c3758d2b1a5e265c319839f1a6238ec9c2c2e906514e0e92482ef0cc601cc194937d873e390a978c065018a1cb4416871900fa001c8b6432981220a8419480d888ab004c991808700ca1b6c06880d7096e115472e8e5703c6445426e8e5925863a0c062872d0e5e20b441787230f9e1f1c00492f11c6e187c2548496a5e30ae41508d9d054e12ac04e47c7a5b6125471b84ab0572367222ac4b700264c8c04380650db6078497892c3018a1cbc399882f100e1f3c3f092c5222a115498d87c7073e386e36d8da50dd616942758cc69b4b39cc7208495057212ac6d247c78026019499192f1096e021c0f092c3018a4c6c962872f105e1d4439988070fc21b6c88a87c708aa119c398881d0ede03542018015073e386c29684610be609a270dc1e1096e035c06a80d1264a169c6ec8e41054a15149be93788f8f078425b80871c5e38ac71986eb0b4a16e496a8dfb0f8e372a22ac6db222a1cbc41787cf09c64c8c36e86df27024c6c70d86eb1a5e322c22a8d2b0c6619f46984e1b83c212dc06b80d12646021c70d8e7325b639022d3c6eb0b4d4e06396882d0e324d22962c0d701a24c8c36d869b0d2639ac737861b0dd634bc695839f0c6638ec9628d30a5e3078425b80d701a2021c26c84dd1cce38a417180c50e5a1cbc416882f0e461f3c975849500120e7c6cfce3b05720a846cf82a701394bae2558d9f05721cae1cf8e3a80274c8c04380650db61a6c349843b097611b439592492586186c0098e5d1c4a3a0c0f185fd018a34ac693872d0e6218d4416881d0fa61f0c27d8593089d004e21d872b24924b0c23684bb2646021c0cc80650db6078406287310e66207440387c30fc2113c296801301fe4e0404984a5005200cc06c82e925e24baa9c0c731103a1f0c397882f0f9e1a4c21d869b0c3612ec991808727024c3c74191db0bfa125496d84ab1b2f388415c8d96a7031b6c20584471ce639dc3758d2a8027019425d846d08764924398881d0f86113c397882f0f9e1d44396882d0fa61c640f086930d36186c36d931b21f211b425d843b2646021c009930f23b617f424c8e2f1bf618cc8bf531b873e4aa2009d323010e019436d80090026102c223807b033e38140fc8d16889f10ec225844f0806102c9b391db1ced1cae3958e5e9b1b367415c8e368e5711b425d843b09c60bfc043806503c21cac96184e1018a1cb43978731105a20bc40e87190ea21f0c98d852d270236349c1816302e601ec004803d261e370c2fe8db2a707035406886db02b64b9601984a29b1b0354991819900ca1b84972815b02c605dc03d81cf007e36329c0c08703c201940628733100e1f8406b80d12646066497592ef1c360a9429a8217266e372a98dc731103a1f0c068846d0976019436d931aa6fb00c4978c17f02b51cae395937d26f61f1e0bf80cd07f60852395c4d903c2035c068846d0976021c032937f018a0b7c17192f11c42102c15c82a10896365c15387c709561cac98b537f80ca1cc440e87c326ee112a9bec4d903c212ec991808700ca1b6c9be80c505be0b8c9788e2f1c4237ec15c85b91b2e12ac65e537d89b211b425d932300ca1cbc398882f103a1d443e19377089614b49bc937b9cfe14d46ed537981aa4b940c2815aa5cb078406b80d1010e00c40838113054a067c1cf92e4a6ef0784043840b073e4bc29bac6db21dd4dce06291dd02a54dc636e86df249b0bec926536d8db64db29b7c4a11cb1492e21d924aa6db43bc72d536b86f20f729b4c6db0b5d4d9e36d936581261292713d361010e01947138e4b26c719ac8ae536185b60b94711521f80ca01d471a8e210bfa487a9afc03b081612ac04d8727103a1f0c959535d89a2136c734535b80e20bac06c53598db643bc6d1cda3057238fa9a5ce45057236a2924c69b0d264922991d3230db64d149a5535785f249329aac53f1ccd183617c860ca6a71a6c34982ef0cce4cf430b53518db64d342d9853f1cdd4d3e03292f4a64b07840439324a5ef019497b534d89b6137c737534b8ad639d29a4c065001201f2964d1db259149261779248a68f134426f8e7ca567019436d846d2566112a9a2c09326814d0e04986db2683) (ReplayFast.packedGroup 6 0x138c36e86df0d0611b436d872d0e6220b440e87190f861dbc227852d0b6646748e192ef00de01fa8e1c66b1c4d01fe29680651c664bbc03e807f000e058c133835f02bd467621d86930d36186c36d8e471c46394c72791538dd617f4695400982f2138c00986dd0dbe493400984e302f20a4c36d8009186f16bc70c42938dba1b7c9ab400982f211b4009808700ca0a4c95180c50e5a1cc4416881d0e321f0c3b7839f1c4a4bc48b1807d00fe17cc1af800902c6199c22580d30a5a052c0af8dd08527004c1498c3726560b5c7124c37852605e4236808700ca031427b92f905ea4aac61b44f7810e01940628731103a1dbc396882d0f0e1c647108e3725e201f42f980070cba099c33483bb06250a4e0098e471c6a4be417a934882f3138c00993230db61b7436f817924fa0a4c8e28683250213dc0f08e191d0638dc26b866b0f7f396430f8d2c89ef004c0bc927d052647149408e6108da021c03280c50e5a20b43e98e830cd613ec2c284f6852705e406b84df052638649b591d2852705e406b91c30525126672785351b9d0a4e26c80d709c6004c04380650dba1b7c14992a326350a4e26c817924fa035c2718013010e019436e86df1c6e38d416c931a82f311b421d84e300264c8c34d86930dba1b7c0bc86830c36126414981e11d06389c33587bf1c8d389e36d8d311a5a190c69447bf80ca388c8fc85fd23a10a4e00981790102004c0bc8499052611b43df8e0f873e38923dfc08725e217f47414499a6c23a0a149c01301ae03440cc84e308da05e414982a1054a0a9c01a843b010e0194062872d0e6220b440e87190f8612642708e27243239da24cc6db09450a4e21d86930d36186c36e86df0d06487c722417981ae11b4009806509be05e406081e31c3238bc72783d907ba0f7c1af829326163902149c0d701a20a941508217054e46920bcc4df01ae004c043806522a60f741af81791c5e393c16b80c522ea4b9a0bcc01302f20a441498315a48e0b74711429382f2035c8a983dd06be0f641ef84d908da004c0438065018a1cc440e87c30ede0a4c18a93131c550c560438065018a1cc440e87c30e5e20bc3e7932308164c3424c85f3052a48ea149c0d700ca392c205844b0a6a48846e7417981ae454c1ec83df09b203442368013010e019491782a5054200c410b821f054e4b9c0bc82d71c56383c01f807d0e321c74416881d0f7e1e2c98683150be60a4a0bcc0d701aa004c04380651c964674205803f00fa1c6441687bf0dfa112c00b852d0a6a042c6e78db702f2056a973c0d701a211b41ec83df245e0a841538065018a1cc440e876f22be47e606b83dd06be03448fc8e22a45f019471a8e2105ae031497893010e59454e26f8e7f09b2035c068846d0026021c032922f22a60a9410f93491c4a391c70a82d725cd4d262718013010e019436e86df26564c6e0628c37261f17cc97bc6870cbd48be26c80cd01ae03442368013010e019495180c50e5a30dc41685f30fa6197c33484f7073e396472384ab094e45746ce922f1ca9454e26c80cd01ae004c991808700ca38d471b8e2105b20314978872d0e5e4dfc2f9882d105e14b429a865f0e321e1c3a88dcd0cd201f41879379007600f41538d9922a636d2921c4b7097612fc25c914f0c1a490a975d2d3073e4b5e72d84cf1cad4b5695f8e7d099e39ba969ce3f099e38ea95fc4d309ba39a295dc4df09a639e2959d2a90b660e7c29f8e3aa5530e7c7205215895625422d3c40b25b505fe93e8071010e1bac2d385a50a5a0e7c2dc91fd25aa37f46e6817f02b6083c0839214a5130e7c999521d8b6a1692903c72b1cad38660f081e31cb9004e1418012986f1cc440e87c3261a4c3c9bb8e588027004c4cbc2ed0f8f0fb41ec459d8b3a031222ac2dd22c508ee177925e8027397c00993230db608ec25b84550b664d4c29f84978db612dc87c920288ab12dc36d845522a23a0426484c525a64e1a22ac4b70db649241778663222a19e473c84c31ce108ee11d801326d24c8c36d869b0d26034406b84d109b6137c26b934726ba38b4738861b0bfa349c695861f078218d499a8c371a520c9c150423b83c2004c99180870db608ec22a84971c5e38b471986eb0206265c4cd80d9073e4a2224bc1e1010e0194009823b08aa4b0c0628733100e1f843e38497073e1b6c88a843b00e607840438d9f1c3247f417492ba9b3f39e472081031b3d3866039808703c2115499186db0d361a4c37585a7133614b470c80d905d238fc9038467257d481e99186db08fa322a70cc1990dc2040c07a80ff1b46381c0e881af25ad1f1e99186db0d361a4c30d9387263617f44c68d271a560e7c37586351c824e146944455a4920bbc33180730cf20ca47168e3f05c6087497b423b83c2004c043806501a2035c22a92c3018a1cb441687230e321d943e392c5099e0e7c71f8da3056e0a94150803b1c32007c0188217054e4abc11d809902c60d2409581ab028236fa3e3c69b0d2610ec30d8e3103c2021c03280c50e6220743b780d701a24c8c36d84970bfa34ac1cf83cb0dd63904903826c892f078404380652636031222ac01309a639ea009c013092e115471280130db616bc991808709b6137c26b8e571d0639642fe840b261a1f1c3e08e39905e1f3a22ac01308aa125e25b84bb097e12e49a9914e88ab)) (q (ReplayFast.packedGroup 6 0x5e40048e0f010e019427b92c3018a1cb4416871900260bf472d8e5725ae38dc97d80cb0b4e43c472a804100fa119c27f45a78d361a4c30942fd82f213dc00993230dba1b7c17e8e33267e169c71742fd82f20024707808700ca13dc96180c50e5a20b43c3817f00264c8c36d86dd0dbe18fc17e80910e56349c06980d70be61d443df8d2f0c6619fc69847bf8c7630da3a8c17f010e0194062872d105a1c64737875100fa119c3df846285fb05e427b817f0012004c99186e10db61b7417e8e4523fa38ec975848d00e64cd495486eb133603640808401258237f231fc6db0dba1b7c71f86831cfa349c2f9863f1c4d349e04880c50e5a20b43c3859d22da0d7c10b8be905460a9c186472b81221cac0bf41798012383c043806509ee4b0c0628731103a1dbc0bc839f1c4a4af474141798d2613dc34d843b0c364b0c0048e0f02fe4c8c04380650db605e47128e371d0602442fe8d2722da34ac10b863518bb0a8c153915c82f338c4991800909ee1a4c34d843b0c36383c043806525860314398881d0ede1cb4416878702fe317404881790cd2457418982a717d20a8c1af821704cd05e6349869b0876186c99186db1d0617f40bc8e2698bb10ec36d8e45235a17f41e58d2a8e570a9439582a089ef13dc531c39f1cbd13de0048e0f1b264afc00984f7265238da27bca630012383c6c992bf02fe004c991808700ca1a7c34982d9018a1cb44168787265213dc2338c5d0cd20c4c8f383df17d237f41bd81012629317600492bf18b9383e0f0936d1c31364e6c98e1500264a8c0bf9323010e01940628e0f0e6220743b7872d105a1e1c269806522c6398c1af85f30cba19a41898be91cbd38560048e7a9b2710ec53192f31c85317633180cb0a01298e0bf80091c5a38fc72d82e301220bd415282a103c21cae10b82a71b25195617992fa8b4f1bac33f86db1a5e1a6c349854b9a6218cc3098d2a82ff004c7284009801212ec25f84b91b4a4c9c8a7407f8db647c2004c01300fe020427180130dba1b7c03f868300124c8c36d85a702fe152c93e872b0caa264c959465580fe152c93e93230012138c00986dd0dbe1a0c2d3928d0e55152e0bf85a709c6004c36e86df00fe1a0c00493230db619542a581e103be298c70c454b80fe4b0c2d384e300261b7436f868300124c8c04380650a963a0c712872b0cd6470c04885f322ba45b41538c5c8a9701fc961808700ca0314396882d0f0e169c27180130dba1b7c34193230db6152c3358d31186f0f04189454b8a96024403f92c3010e0194062872d105a1c64991800909c6004c36e86df0d06169c32a807302fe38cc3a8807d08ce11bc732840d08ba1efe2968545264a37723a8c08700ca0314397882f0ea24c8c01c8005000e00ec0cf8d931b5206ac15380ae8a9701fc96186db2646002427180130dba1b7c34185a70caa44540bf8c370b664cfc9a893350a9614b499292ec82ff169c27180130dba1b7c03f868300124c8c70a927d1cc21cac0f0817e8e571b6c7418e571c6e19ac88a87be82ff021c03280c50e66201c3f0872f105e1d4493e80cd00fe002499181990e56136c954817f252138562d384e300261b7436f807f0d060024991865509b6386436d9323001201fc27180130dba1b7c34185a70caa445496180d701a2021c0328e151d0639643358d2d22ba187c15382a11c6d3856991800900fe138c00986dd0dbe1a0c32a84db01ae034461b82a50542085c1538d931c66264c7174d93810e01940628731103a1dbc991915f04ce0d7c5f44c3789c6004c36e86df00fe1a0c991819925524a444c9c6db0cd61bac69846558d361a4c737861b2385169e27180130dba1b7c03f868300124c8c36d8e471c92394c94091151c96264c61b8e4f0dd6169c32a4c378db64ce232ac1e1010e019417380c50e6a1f8c4048733100e1f84397882f0f9e1cb4416871926461bac2d2865509e213bc70d4993802602441788e2305ce0784991808700ca1b6c06b84db054a393c10b86eb22da169e69786331a6101fe00484e300fe0bec1ee83710026169c9b882fb07ba0d7c043806509be13747148e6b05ae078c8d780c522ea38ea2d3ce4909ba4dc203fc00909c6004c03f927d05261374903407f89c6002403f86db0b4e264c0f081df1c32395c531d1f51ba1264e00484e300fe169c009808700ca264c712932905ae38dc10e934f0cce197406780cb0cd2457415382ab055236745318e149327138c00986dd0dbe1a1c1cf800909c601fc2d3866305ea390a2d3d323010e019406880d709be137470c8e291cae0b8c062872d0e6220b440e87870ede169c2f9865f0cd2457418982a717d20a841af91631c75169e71480651cc6482203fc013010e1b7436f8e471c92078426e93290c1a38d4711932b043a4d3c343865c8013138c00993230db61a6c34986dd0dbe10ec004868300fe4714741861b2386389c71185fd02f3364c693407f82f21b6c61b800900fe49f473093230026138c36e86df0d064a040bc808700ca1b6c062872f105e1f3c8ce8e831c6e19ac2d3899326dd4676004807f24fa4c8c00984e30dba1b7c341928102f20e7c36d8e450cd634c437585af1c8101fe27180130dba1b7c004868302f210ec991808700ca1a6c34992c30c3601fc06281e11d06470c723407f88761a4c34d861b2586) (q (ReplayFast.packedGroup 6 0x1c2c93e91cd249e135c0bf8df3018a1bac39687310e6620b440e88070fa61f0c3f0932124391c2e0048df705ce11b407484b704fa378c2fe870b249e135c250470b8012019415c870b1b2112860048df71bc617f421d86930d36186c17380e909c612dc032817f09c237cc37589c3018a1cc440e87c326310bc600486e10db60bbc11d801305e237a472d808f231e06a40128115094200248da8de90db6023c0d481151b72059c9318065096e136426f84dd1cb2397472b840b13350bc611d82ef00121b8436d898d0e1a2634178800919f2364c61b92491b2e4cf46d24c3785de30dc3314d9785de263433186670be60bc411d80130012019434f8693249201cc99e8329063e05fc24b837b22c2378c17192ca9b270bbc331843b186e492267cc6db011e02340498d91242a37ba61bc32d26b52636178823b0026002436d86930d3a034425b84d909be13740bf8d93131a37c495d8e7122c206a40458dd70a9a041c29a8cf9079a30da6c9c00909be05fc26e84b701a208ec00982ef00ca1d4404482df018a1cb441687191b2530de1e58650931b0a0c4c64a638a6a4b824c6c00909be05fc26c84b701a208ec00982ef0db6298c715854b1bde39cc17180891319298e00484df02fe12dc06882ef0db625c48b081a900620a9453182df17530b8c7104a638816022c236823b002601940628731103a1f0c9bd844a92e300246fa42f18476004c17780090dc21b6c1788de91cb6023c8c781a9004a04542508009236a37a436d808f035204546dc816724c609f403284b709b2137c26e8e591cba298c72b42f18476004c17780090dc21b6c5d482f10e1b37c427cc08f231e06a40128115094330dc06c42f18476004c5d480090dc21b6c17884a10c1a37b4047918f03524d6c08a8c3689430bbc11d80131752199c2f9870d05be0a44004827d00ca1b6c92491150942023c6f18def0972123c4b883cf2595128636d823b00262ea4924911500e60bc417786630e1a0b7c044800900ca4d4c06c817f1b4a03fc062872d105a1f4c73a86690476004c004827d091e13e473f85b91c150bc6177823b00262ea433186690cce17cc38682df0112002403286db09764da40bf80c505e21cb4398882d103a1f4c3e193051be639cc04784a09753002426f817f09ba136425b80d10e1a0b7c044823b05de019436d80c50e5a1cc4416881d0e321d146c98ba91be24aec8b081a91bae041c08a853525c236fa6c9c00900ca1b6c6f691610352374c08a8dbb1b1b00f4693c16700f12ea600480650db60bc46f78e7322c206a46ea8107022a14d49708dbc931b45840d48dd5020e0d8c968470d84760bbc00486e10db62634386927d1c7e3794921808f231e06a408a8ba926b630de07a80ff03a92ea60048de522c2373436d808f035204546da8167007a09f403284d909be13742a58e410ea2298e249899b88da14d403d844b0f9f466c38c423b89a608ea1bcc0090db637a471b808f06f11c36177870d2492198c03983291c851c364c682ef0012034426c84df09ba1c343a8854b02fe0b8c3e7498d81ba03a46d147cf896e0bbc1788e7a8ea3002436d8ded06f238ea386c0090db6378c1bc8e208a97002436d8def1c7a0de68fd81a885e3002413e848f02f105fe0f281e91bb245846f94179811611b403280c3018a17cc396865f105a19a498340c380ca022c386930c8013002407280e7018605e46ff808105f646220bcc9970187397c1cf800901ce394400480dd1b1a4ccc00480dd1b2e03a49ac80c326964c8c06d86db0d361a4c0bc817f270e01cc6cf86eb1a5e266c06c831d0a9505fe36d869b0d2610ec2fe861b131a34ac3758d9e82f34c8c00480e701ba03a406181790db61a6c34984cf0c364b142fe8d2b0dd639fa0bcce4d1cb60e7c6d140c3801203a407380c309a608ec93f817e81870024009c0e91cf50026009837901020de40bc84b70012004c17d83d907ba199c33183df06be19a41788751244a09dc06193750f9e22b437f8e2e915b019488847cf9c96130c7274751802605e41bc84b726e10bc625b817f05fa0bc49128e3d09864dd4720437982f212dc36d875106f24b1c72e93391cad0de61cf83788f7f06ac106475186f205e425b86db09820e7c97e449797d22ea21bcc179096e1b6c1bc9151092e18fc26484c521de1952395c3e11751195636d91ea8c7f1b6c2d78e80892f05e400486db1cfa131424b91151ce113de8f98e5286f305e400982fd06f247f426193271c810de6263932d2686390217ec4b7265105fe7268e3505ea4bea0bcc01302f205fc04042f19c7e0bcc178417f82f205fc004801305f60f7417e82d509ee0de4269866704ee05e417d801300120f740bf82fd05aa13dc1bc84d30cc619a41ec83df010e01949ba8e2f03c6456a1bcc35f010e38b41bc82931bae4afc95d810f03be4b4227bc17f05fa0b540bc82fb07ba0d7c1ec83df0012021c03291630ee61dac3f1882d0e6a1e1c062831303c619a495d866285fb05e417d817f0012004c17884d30caa390a178c3dd06be0f641ef80651c7e0244178916b054a38b4153821705ae46920bcc17914c64cca0bcc0091c1e4c8c04380650db613dc96180c50e5e1cc4417881d0f9e1dbc0bc82fd073e396c72b8e251d06445472c8e6325b617cc20390f11ca9169e4568e3285fb) (ReplayFast.packedGroup 6 0x4cac4c680111b521d241bc4da98cba1b7436f845f08fa1a1a3a4c21d011201942f9934f1cc6130c3b98dd91b821f8c1b181670e91364636e86df0cc6036432a86868023374c0088dba8cab1b8432a498d9b6a00446e6470ba656002436d8def1bda378c99c80092652379410e827d0116379c073806502fe37cc8f4934f0cba19a490845a780260bac37086db12e2023c8c781a9004a04542d3829305f2036432ac10101ee07522d3c01312e2458417882eb01861b6c04781a9022a4cac92582f5015613e671583799baa36f4008c36302ce0042178c0090db616bc0bf40c381ca039c8fb93088157102c260808b26561b6c04781a9022a041c8b08065018a1cb43978731105a20bc40e87190e021d143b780ab018605d66e58db302ea4b82061c6db011e06a408a810722c2019410e8017007a36ac1b1916281571b6c04781a9022a45846da8dcd01863882009c2eb0012019436d80d101ae12dc26984df09ba004c0bf80ab22c206a40188115054a113c1788e671ba636ec045803d02ce46ea178c2eb01ae034436d80ab035200c4152844f022a458400484df02fe134c17885f306f1113e95192cd1c690de63858e7a85e31b7436f92f682f3004c0328db51b9a38fc01e92e28187059c4dd40ab8012137c0bf84d30026137425b80cd01ae03440328de71bde37c46f98ded05b2022c0bc80c308da102c06284a7095617cc39687311bd6364432f882d103a016c05586690fa61f0c153917f089648ec6ef853507be4c546e242eb801209f403286db05e20bac6f491b51d06023c0d49263006604546dc816706f20224170861f1cb244542528e57096e133426b80131cb6397423681e722b10de6175837905d238da175c2f10db6169c227927d05d613e487c8da4889f169c00486db089e19540499115094a37b401981a88cab113c17892c30b4e002413e86db0d3e1a4c4c6808f22c206a427c837b020e045417486550b661d1c6d4861f26a936a68b08e3d1b9a079461b474780ca37747228e3303ca0d8c8b98da28cab0ba436d808f035204540839161001209f4032817f138630dc8fe86551c5637546de821d0dd60d8c0b38151052a1d1c57e880706361dc4604863304d930de36d808f035204540839161001209f4032808b098a187c7108db51b9a059c1b181510e8e201c39980c501ca03746fe91a71b31270e004817f0db6023c0d48115020e45840328e451d02368c04491510e8e201c3998da9018926360048ded1b4a01cc04882e905420c8c06c444f8b4e1b6c2d7869305e21a6c21d861b2586169c00480650db605fc227848d012612940198403081e45346f58df71be6229423584c90dd611344e187c3103a1cc406280dd002647fc6c8444f8d260bc434d843b0c364b0c2d3800904fa1a7c34e9203089e30dc8b084f906f61534174870d011236fc30f91db1ce63754375898c9b7f1b6c04781a9020e4584004817f1bba4bbc71983630ca236a607280dd19f130de349869b0876186c0048df11bee378c6f98da502061bac2fe809105d2270406c444f85e210ec901800902fe4b0c2d3827d00ca1b6c34f869301d236a40479161035213e41bd8107022a0ba43868c3701120314398881d0f861d142278da30a6a473a6d4c0e90876480c0048df71bc637bc2fe80c289f31b8436d84f89b4b002496e45a78506169a3a8cdcd24de37f22d3c0090b4e367c0bf80d701a20bc413e86db25861d4496a8da522c206a40188107022a0a94969861f1b52445497f8e689b53152c00984cf1ccd36966f884cf1bd9367e06b80d1001209f436d84d1268e135c6f88e710352187c01882a51c7d1d4634982f10d3610ec30d85a701ae002434e875125fe39f46f88e2d1cf217f48b086eb1bae15344c6c5351a1d1d46004817f05e24b0c06b80d104fa1b6c34f86930ea245840d4837b0062041c08a82a50a96039406e870d19f2187c70291a71b411c36349869b0876186c720898d0e191d4625b80d701a2002413e8df71bc637bc927808b05720a946c8821701ba4cda2d3c2830012169c3a8817f05e24b0c6cf475181ae0344004827d269a4cf426b87510c3e399a6cfc0e9096e035c06880650db6367c8b081a90062041c08a82a50a96123488a91fd1c52374c6dd808906c6059c8ec454b896e002413e80650a9602240628731103a1d146d1861f1c5637546c98dbc9b4701946ee8dc31b2638ca2a5c4b701ae034403280750a9638846e6808b06c603148ee8e1c9b3f03a425b80d701a2002413e80650db637b46fb9115249e37bc15b82b90542022c6f08d91054e031401f84ab24620272385c46d01d212dc06b80d100ca030c2a58dd51b7a022401e816722b1169e178870b0506138606b80d10db606a401882a5022a041c8b0800904fa1a7c349837b09c2135c2d38d9783ca37746ea899b8c3e37322d3d29f01d212dc004827d00ca266c4c68089018a1cc440e87450b4e01942fe8ddd1b86364e1b18e10933710ec349869b0c3603a425b80d701a201940618e771c56152c6ea8dbd043a02244cd44e18876034436d81a90066138c25184e099f338348d38da8986f00240bf843b0d261a6c30d929f00ca3a047208e2f1bb2370404485fd043a266e1b1816723ae2ffa4c6ce450bfa3882386ce451c423734375836317fd1c2e07484b7001209f40328df705ce))))) (q (q (q (ReplayFast.packedGroup 6 0xd7c45680bf0cd21dcc331865f0fc6134c26e85f30f8a37c49868dec812b137c924407f80fe00e600980110072020203fc011238a004403f8095132e030a04ac0e701ca004400491971bbd01fe00886db00fe0b4c1ec83dd07be0d7c04a808f22c2463c0d49189035600c408383ed054a0c543a8409580220b4c1ec80091bc60b5c1f68de680ff004c0088081012a12dc36d807f011e06a4012918f002248fc00982fb01b219549b84095802201fc92d86db011e06a40838031231e06ac8b0801100ca0f641ee9189054a0f7c1af80950ea20224062872d0e6220b440e875d0e8a08140a88dc680ff004c0048de71bde378c03f84c3097237cc9ba8df080ff00246f7808b0022019406291af0e6236946f2881d05f61dbc59f83dc8027265c008c0090db600446f4808f035200cc00984a31cb1004e0048011236a37a436d808f035204546dc816705d6030c931827d0116004c712927d1c6e113c30f8e8300fe4a940f38e5d09be43bc149407f896e13043068e568027022c0048011236a37a436d808f035204546dc8167231e06ac17580c324c626ec38d882f0e4a004c0f381d91cba38049b691a71b3a12ac04d401385d600447238009236a37a436d808f035204546dc8167018626ec38c882d0e821cb416b808b020e01940628153096e130c29685b31cb9004617580090db6004c049801100e249f4227922500fe4d040bf407f8db64454049800900fe05d46f6407f8db6024c055807f02eb4b940d4407f8012019436d8de71b8a47346fb80e70992031439687310e6a20b440e87e30fa61f0c404807f26ce100c2078deb08d6112c29685350b6637ca055c00900ca45846f391cd1bee039c26480c50e5a1cc439a882d103a1f8c38c87d30f86202403f93670066100c2078deb008211ac981407f801237dc2648de701ce1b7436f84cd09ae37c43418df30ca6264a008c013001200440bf84d705e10046175932b0db6004c88a8093091a0024055807f1bda38a407391610352045400840ab85d6004c01c86db222a024c34f86930d3a02ac8b081a906f600cc25284e1099a135c6eb8e2d1cfa39e42a683630dd614d45ee40aba65600e4246800900ca37dc6f38de3114a132407380ab26ce103c6f5846b25e2474400782688157002426684d7094237c201cc00909b24d9c019914d1be9004e004827d002600e493e8da522c2365c009803924fa369436d808f0352045417580c322c24a7c055806502ea399c6ea8dbd1c7a00f40b380892316031425b9151267239ca0bac013007249f46d286db011e06a408a82eb0186458494f8065011605d406284b72406130c26293391d0105d6004827d24fa152c032872d105a1c640ba861f1b1a36d20bac72d105a1c640328d8d1b8500e6055801305d6002436d92c3007245840ba81e502fe4cec6e9417585d6004c05592c300721b6c04781a9022a030c8b084f900264b0c17580ab0072023c8b080c30db606a40188107022a0de434f869306f605d40bc84c3098a18fa0bccd5b01161b6c04781a9022a041c061916100ca03143968731105a207438c87451b4605e424c92a11b96349c6d94499811601940628731103a1dbc396882d0f0e1c8c153800904fa0c3c8af863317d245b4135848f000e08641b1809d1b920aec6c7417980ca373c6db8d931c4505d636d808f035204540839161186e1d1a01cc0091bee36946f38def1bda378c04584c5007207940bf83d31b8900e60738091001209f403280c50e5a1cc4416881d0e321e1c3b780391b8a0d8c2ce82670c66085c62e403981ce024400480390062044c15182a51b5a0a9c06589bb061a058c0b583df042a377a01cc073012200240328175255e01e46f080390082087c01b840d1bd505d6039816325e902ae00982eb001209f4055927d1b4a458406181751b2e369436d808f035204548b0929f0876480c032849902f238f46ea8dbd011200f40b380c50e5a20b438c807b08da367c2d741798db616bc94f806501160314396882d0eba1c64004827d22c2152c36d808f035204548c781ab09a2367c0bc935f0c3e494c67c83e1040912666d286db011e06a408a810722c210ec901800904fa019424c808b018a1cc440e87450a96169c30f92ef25c2370a2d3c0651b6a298c720454b9336377224cc0651c7a37546de8e730112059c29a937282eb392c71a861f1ca502ae009800912e202ac0bf82f109c2367a055c2eb00264b0c4b886db011e06a408a81070062458406183790b5e004c96182eb12e2023c8b080c30db606a40188107022a0de421d920300ca169c0628731103a1d140ba801305d64b0c4b891610b4e1b6c04781a9020e1a7c349837b018610ec90180ab0932356c153854a8b4f1a74349843b0a9a1a6c30d808b1cee375473991db0a6a25e22a5c0651b7e457c2fe83bb0b391266725929b1b9e12640458650815725c4047916101861b6c0d48031020e04541bc843b24060194055870d13860224964437981ae0a942a5401385d6002436d80130b4e0de4038829305f218346f6808f231e06a406c81150ca90de600982f100261b6c2d782eb0026169c385808f22c2463c06186db0352009408a8d9105ea4cac03283791c424a846e58db31c5e02240b386ff23750de617580130b4e1c2c0479161231e030c36d81a9004a04546c882f50066) (ReplayFast.packedGroup 6 0x2bd43b9848f0fc61ca405041079cbe1b74370840122c21a7c349837b0116066413e84970922124c8b08175265607f404786db0352041c08a82091bf637e46d78363043201241338217802e499c3b942098db6023c0d48115231e06ac0f2932b22c205d410480eb07c203148af872d054e20b46ad875d040a059491e82a91b6908260ba8e231b6e384c94d8219230605420fed1611b8e373c6e481db01d60f848af82a70552356c6e64095801235f46bd809505b207f204ac08b231e06fc0d591a722c2002436d8d7b1ade355c6b58d6d05b2019c0f2804304120264392882f0e5e02540628d85098643bc6c3420980120a9c1558d5b1af107f68b080091af6488c6b78d7303ca0f8491f8d6d0212059400491611ade019c04586db231e06ac10287610ec6207440387450e66054c062852d096e130c2d98d8682a304240b28150833b01b4880417b851a02fa0bac06700d2372a008c009002205d41428d7082eb05d40088009050a35f20bad289002102fe0048d88817302448734011802237d203fc05521d900460088e5e80270bd43334011810e004400486db03c24cac009807f017e43bc05c8d831c56392c73b8e7100d212fc077866b018a1cb4416878702ea05ea0bcc0f9042905d68e58e4a81730044009807f017e02e4004817502f635da0bac011002601fc36d80bf21de1b7436f868301723a0c728817502f205ee07c8191042905e636d90ef00121a7c3498d850cd605e4079931506f635bc1b183c1181105e60048d851ad612ac1e08cec82eb1a6c3498613167a315205cc6dd0dbe1b6c877868326560784043869b0d260f7c05c8e510c262cf40ba817b1c5a0c4c3c687e30e6a08ec04a4175870605d46af8c0921ea0d8c1e98dda82eb0f2c5fe8643241902e61ef86db21de00246c58e531c6639f414584b901de387c05c82a9033a391205fce750022004c741869b0d261b7436f867f0c2639fc36d856f0dd6389c69786331a5502e6719806922bd01fe36e86e100221004009932b03c2021c36d807f1c56392c702806907c203ac0ba80b91ce616bc25b8216817300246c1806d1c0a39dc0f080870dc21b6c8a886eb018a30f4396819b105a2a6c3ae80b903a2082410280f10b72058c8808e7080ff1b7437080110802004c99581e1010e1b6c9be8179017e01fc6fd8e0d0b5e01a4701809101ae13441508e07054e03bc9b1407fa6561b6c1f081fd00fe16ba11dc067241e0f4c6e5407f9c661a6c34986dd0dbe134426d86831c5a186c03f41fd81d60f840f080870db607f426285af042f01a404880d705420a9c8af41fd87c2078404386db033b16bc034809101ae4d1c15082a722ad02fe36e86e10022100400986db033a382c1f081fd1c661c0c717856f122a02fa0fec6dd0dc2100436d83e103fa15ac61c8c3d0c6a477c61d41fd81d601a499581e1010e3a048a8856f018a1cac398835f103a1dbc14582670432387a0cec0090db6362c6b990f31b0e0f843758c3c82f31b7437084012656078404380090db635ec7118dff09ee394c03480bf1c9e05e42d7418180d209a20bcc0691bfe024406b84d109b60a947268e49042e03b498e40bfa656078404386db0d3e1a4c2b786eb092e30f41bd8181147608040fe85a5018a49943f0407f8cd63152009c0110dc21b7c9be809105ea0a841528027043e0b4400980f301b21374269869b0d261b7436f8687017d004e9be82f501220a8415380112656078404380131c56392c702806907c203ac17e915e802700449be86df0dc2024417a82a1054a087c1688217004e0a9c99581e1010e002417e801309be0364078819d1af5004e36e86e108024cac0f080870db605e40ce80f101b2134c26e920f00fe38b46fd80131c5d01fe04381e1265601fc398881d0ede1b7436f930f04d106760048d771ae6488c03483e122bd05e600486db1af637fc72780f10ade03642698e4d0b7230d41e08d1e82eb0e7c71e40c38e66031204ac4b9033901fe03f8e4d1c0e39e4075929c80ff12e406280ef01da37fa009c3e10ade16e461a40118022002400940119cbe021c008807f01220ba4152802705420a9c15c82b703c202540ba828d0012030c6c141758206133c06c40c38012362c2628d7700d2030a04ac08703c20044901920f00fe024417482a5004e0a8415382b9056e02540ba810309a2036204ac011051a1a4c34d861b00121b6c6bb8d8b1b0243cc8a98d8680230024009807f02f213740048095002105e604882e9054a009c1948662812b021c04a823b00fe024417482a1054e0ae415b8291241e4cbc0bac28d0012360c061c0091aee36146ba8d6b05c6011425580e301834a1404e4095818237a40f2817f012a3712060c1e103be38646e8809587a6025205ac31d01b101fe03f8009051a02d46b840bf8c2e197a05ac009073e35f203fc009051a35e201cc03905be0b747124039975238da009c28d1ae100461468d7c801300248e28010801300e40048013002201fc04040ab900e1cfa03fc01100260bec1ec83dd23120f7c1af807f09be4dd49b8407f8db6023c0d48107231e06ac8b0807f015649bc0f38e088157371c0ee8dd88013004c03f80b50182004400480651bc6379c055809122d60bcc15282a707b20f7410b91b0815700246f7807f016a03040088da51bca0bec1ec83dd07be)) (q (ReplayFast.packedGroup 6 0x6ac40880a69377441c12f47d78fae1ba24cdcb4100f9264e206845e931b06ac09749798eda1cdc4b8c1fd053520d607382d505521f9a165c2cb05523dd408582eb087f00f421f42cb81ce087416a87e705363dd43bd8b4105d505ce7c490510216200200bc2d504d2005c1658f171d560aac070817285970b2c0708f4c85973b7414589712451005e81c82cb002d20c617d80d9096e137c90b81e31db50ca61b983d6859709a40798163036f0fbc10a4017802e40e413480db07de06460ca8214802f418c16a8831002e3c5c75582ab02e706dc41a4017843a01a416a808903223a1c155876f053617cc3bd929718c239b4394826706be0b2c0b98e9903be043c0a992170a5a112425b8ed10352100c2068017008e3b32165ce8706520b2c74649718356245613e82d520a61f8c7a64191922a0a2c13e819113e5245614582c68597010c04c42c785961b9c1634831a0c620c481c821d011203cc92a81c7054e11941ef8189041920c6831881d10623aaa456c2d523ca0a6a418c8311ed9229625b863d01b20bec81d4831821620c241ac28b201520c602780f10516402c400882f835646aa400c21d05aa0aa4400829a905b02241ef8465054e49041d781ce903b20741344825a3923aca40ec3ef032a206e079821490031dec39e8800902b03cc8e348138d0e293a404c45523021c0a403c2fb01b12006024812e8ff70f7c1ea47f785aa022418684650f16001c5a080788feb075c0d6803d06f11fbe38a86908413043c0b481d70e3200e4104819e815f015c05747ed87e20f5a3f3c21b007e0a6c98880788fcb00f421f80788fc7011410d87e1813249b414d47dd81120aa410d8464836f011410d829b252e1ca40db44138e8e0f92208c41308221a9a3ebc059058a471a3e8c07922fa1c0a3e6c2fb07b51f2e3cc878e8f931d3c3bd47c3820213fa3dfd1b905d506de0db80988f7b0a6c3bd8e6d08a91ee621f82ea8153015c05447b79cda099a3d6c1e3230d119616a84648183021406047ab80d245b23cec6b122751e5e03591d08f1b07648de47898b1a4a9a3c2c2d923cd1e0617193248eff01ac8e0415183b205423bcc1d925bd1dde0ec92ac8ee7021498b476f85ba2caa3b5c00921e501f6032807c80f3019403c407b80ca01ea133c06904cd0276042809c8537022414d419f810e067a226c06b089902660428098889701ac225445180d61142136c06904d909ae034826a82ab019c0aa415380ce054a24ac08b0929026e042809a813f021404f474d904a1d323b3c8250fe91d8e41287c88ebb20943ce4755904a1fb23a8c8310f011c1640e87048e9f20743b3473d903a1cf23a4c82d259d1bf641686fc8e8f1ee43db47458f721eaa3a0c7b90f2d1cfe3f387e48e771f9c3e6473590262002399c8130fed1cc640987ca8e5f204c3f74709906a1c22396c8350ff51cae3d687d68e4b201c3f0471d900e1d8a380c82f0e011c3641787bc8d23206c3484709902a1a422c5c7dd0b15005e38480168e0b1c1400b47018e02005a37ec6fd002d0de6072806506f11c2e03281d701ce05ac01e81ad06f1115603484548e07043c03391a88dff024488c40af811a02ba24fc093093d128e04984a284f701c413d42a581220a9214fc091053d0a8604882a08547024415145798db615e22bdc6db0af515f636d857c8aef1b6c2bb445f80e6117a0afc06f02bd05860378160810701b404140a7811a029a056c08d01590576037815c82b701bc0ad41a3811e068a0d3c08f034d1186039846088c701cc231445d80e6117204ac48d012905fe0f0817e8cab00244de417782ee4a1a329c415220918fe02a90f68c1b01c486945a78012362a2d2c0091b0d16760048d848ad700246c1454b8012360227cc0091afd13de0048d7a89c300246bc44a5801235da250c0091ae912660048d72892f00246b74493801235c2248c0091af902a60e380a884d309a485444658eee0a6a1e9c4c707a5113e075810b02d606b401e89bb087f1c6c417873b025d0f4e2a2909c82b301bc0be815886f336c403c40c5898e03148b6872d0e5e20b441787190e0201f421f801686533a340d98e8682e701bc0b99184862b044c189c06f02b10bf6409878485e3015c8d542eb81ce26ea16fc3ad059109a6134908485a70b4c0d781ad1de10b4e78b81b31ed90ae61458f1e85270a6c3bc877f105e1f8c3c48729061a02641ef87be84fb0aac1548f1e84d30e7c803423b809e03c48d540a9811a03cc054420983be039c38e881d0ec215fc10341fd811a48020d4c07308c906962d785b10a3215f20bdc1a50ea9041e3d687d0812b265c0084039905a1d3a008c17b0022458400480391b0639647258dd5050a0a2c99580671c56385c1b1821904ce1dcc3f18729012a469c8c78da10356028604280e1055e011404c4095802205ec01c80091b060a14715828b1c2e086472c932b22c23754033836304ce1dac41687871c96066413e8e0501d60f841868295054e356c71e4039833209f48b0808f0dc21a7c34986df012a0a14145837b02ea041c8d380f90322463c16881ab037e356c01c8ddb01422fec10a83df17ca022c36d81e50352457c25b84c3092216bc717836315e906a60708da6814300e436f86e105a205d434f869306f6022c36d8e231b6e366c7098e3525360124156821904ce) (ReplayFast.packedGroup 6 0x43ec3fd8212832f039c7f5808705ae01a404681972026075c0b5870b05d60f7c38c874902e607f606583d8832f039c7f5808705ae01a404680f302e645a47d581df02ce1efa0b9c197097601cc83e412d858a0b0c37440a78ef60814630835f0e05016602c80f720c6062c13483b9025a05cc75180a71ec6015c0bb8f9302d207640fe417380b203dc096906304d205cc3de81770412015c0eb80f703fb07f407580f7043a01a416a8089053622b43bd87370cd22d0494192b5096e119c280412d89020ca2057c3f10dd10166803805901e604b4831826902e61ef40bb80af041305a47e540af8f7a05dc06d863d015e06ac7e5820900f2010429490b2815f0a9c05742cb806a10e2096c0171fbd01660969063031609a41dc848100b23a8c053818f1ec50166096848102c6418c13481730fae015c02c82ca8faf058c3de817703fa18f60eb80eb043a01a416a808905361dbc31e877b0e6e17cc7e38b4118c24a0c08792b50ef212dc22184670a5a118c85d4481802e06547ef412d8902401a053c21d05aa05ac01e82eb106a1c6438d8fe5234636548bd805904ce2b6414d86bb054e201419c80a7074a06ac3d3812d0eba04241b344818652418c0c5856b04d212040b9463d85aa022414d88ad0ef61cdc5a0928309ce4ad2165c835059606b47ba448185aa1ef40bb8fcb02d21ddc41a835f20a618f40e584808f7b113c7c54329a0c6062c13483b9002e3a8c7ef83ef041a02a40d58f63065200f47c98167021220d4175871b22f620140964665825e054c8df87388317424c0c590848a1f1d248ca4197896e12fc06c82fb210d062e803807502e7005c831826902e6062c06580cd01e203dc76c80eb03ae087403482d50112065c90b9171263e099a0cbc4bd09763b6c768853f0b6614942be418b84d2418c00b81730316015c07581d7043a01a416a8089032e15ac02b82d50a1e3acc31e81cb03fa15ac10e82d505361dec736826706be270a31ec057043a029c59582a706be1ef2287c4b7043a0aa43b788ad0be619a431e8edf05f61992232c465032d12063f687d688cb12dc25d84bf1da23b7c03988068317015c0eb818b01060a2c24480eb043a01a416a8089090211940cb448185aa25e2232c0eb043a0b54133835f218a12ec23284812099119623287dc832f485c94b897082e705cc0b1819701e2143a0cbc17302c603ac10e82d5032e3a340ce81ad021620047598059040a25c2412c1532532067a409c53f08fa16ac22e84170af908160eb877d0e3a08120b9c0eb03ae01a416a808902e6032c07880f71d1a3b640d6850f02ca3a641b9815f07aa15142a083df1da23b6c26385b92321143e06583dd033b0d7c1b988091d3105ce0f5821d05aa05cc0ce829b054e0aa42878e8d1d66059402c8e99014e0dcc0e783af07ad143e07581eb009e20b4041924105163dd40e7816507663e8c1b9815f0aaa0e6a0cec08d01d6075c10e806905aa02243bd8737252e39b4941826706be143c0ce8e8d02ca3a64037815f0a8220c476d84cb1dbd143e10e82d50ef639b4133835f00d203ac04481d70e6e4a0c2878e8d1db2059425e8e990fde3b6a287c3b90516143c82947ef8a82057a287c2d50ef639b456c821d04ce1aec3be91b70e9e03ac0eb806901120aa43ee81f71f16042c0b28049033e0e8411e870506ce170428787ee82e7087416a817305360a9c1548813033a2092409c2a703d645dc7598059014e073c37386e5075e282c183881282e703ac0eb821d05aa1dec3be8e6d0e3a099c1af8173114a0676027819c82e7087416a877b1cda099c1af80eb03ae1df438e8173114b3a340d68205840a11961ef83d682e70874075804f051605cc0fe88ac82e70b5403480eb0112075c39b92830efa1c747c581ad040e13a40b940c586be194200bd063043a0b5400b80e7018a119478b82ab00760a6c94b872911491196134846501964622452c7730b12026240ec21d23461fde133835f07a911961348465031206da232c19508c91dc62f981a91e89119613480c5002e418c10e82931de211941af845522e21c84175816706e63bea232d16704d10a4e07382d501120aac01d8292818b005c0739063043a01a416a808904d220743fb80c51eda05dc2328f9b0196033407b81df021e40d41ee835f08aa1db43b8917123421cdc88592170536055425e82a70a5a40dc2d980af0ff7158c3fd4465903a09a404482d520c6087400b80e70fee03142328f6c8ff706ac0cf459988fa1402232c1771f36043c0ef805701ce087403482d5011211941af84550eda1dc48b891a10e6e442c90b829b02aa12dc153852d014e06ac0cf85630b322cfa232c1771f36015c04680e703fa077c10e806905aa02243b7829b08ca22b439b83df2506229406983d4818b058c034810b007a059c7cd837302be15142a0902f206e078c06247f7903a005c8318269137a01a40bb8f9b10120d7c0bb8f9b021e077c41a900b01ce002416a8089167a032c06687f703561fec38c91bf00721d240a9819f0b3214b42b18b3f8b6640da3fdc079008214a481447f781ce02bc15387fb0fed2cf602c8b2b0396270e8e382c513852cae0578a63858a0b0c4e1c7ed0dd126f640e8017106a402c02c9063043a0b541348f6d02160bac01e87190e36468c6ca917b04ce0a6c1af82a7025e))) (q (q (ReplayFast.packedGroup 6 0x1b9c372867c8e531be43744723827614aa385c5cd0b9600da381c5130aed16a62d489a28cf749ac1f2463d827a0d72159c3070565182e17e87a88c0f0cdc1d445ff8116022427d45a98b0a25722ccc8230ffd13ee2e1862689030bcc1ee4465811a03cc06c444f881a11ec22e444d81ee0fc602d91aa87a711341e4c7cf00f90ca68df872284fb16a40e5c5190aed069608d81a2833b033406586628317047c0d141898a7a15da0bec6a7220e00dc2e5825e815b068c8c681210aed00160029084802f1c6403e400980b6471a002c0ad000a005c06d817d01ca03a406e8189206a3c5c7ef818b00ae0674004839f20420fb48d581cb0dd219ec36c86fa83173f7c194839f252a40820c4c3fb0311005e83180ad02c6005c0c581a51fbe05ac0b48f631f2605dc7fa81db02264a3c80282dd00d202240ad85451ffe131c90b9171022609f418941a58316005c83180ad000a0f2423283d3034a05dc39482ed020640e40b48fc907da1c2c25b84fa87a700140569063002e062c1e4848107e20b74034808902c6113c089831302b60d7c8cf839f07a6429a27dc4cb098e3f347de86790b3112060c58005015a418c00b8465034b002426881a488cb265c23283c888ff181c30586a688cb0fc400482dd043a01a4044816305fe113c089831302b60d7c29686c908ca0e7c8529021214e12f42dc92170e92030c1b7853d0a8a45c43e987250d4e427413685a30b7e11b43bf85ff074215b43a684fb101e19ba232c163251d113e1cf902102d23eca1f9c5130af90f261949295073e3dfc0b5902086530ca47cd816b1ea90ca60b381691ed90b4e2e986a6802f418c05680050316113c7518eab05a63a8c00b81d7073e3b1c17683ed0e1612dc1948edf0996132476d88131da10ca6176925e802f3b641cf8ec705ba005c07a83c8802f0b7400b81d706520f263b98e8686530b7410e806901120234232401780ae017474380171d650b4e7558e8d02ca1ddc1944017835e005a0c5c005015a0fec07f818982c6085205bc419082e1a9a056d085200e02b40be80dd1e9a02dc056817d01ca001481c81c707f6062410840b7815a05f483180050c7a039481c80b701b60fcc176881d0e7245a4169818b007a042c09742d38e063d520c5c1ab0315067616091c682fb00141468edc815b42148318005033a02b40be8719234611541af912a82fb4abc1439052815b067483180050c7a3fd405683c905a605f438c42d385a63c1a1e4c19d0c7a001483180ad1e0e0b7410e848105360ab439b40ad9fea02b40ed8fdf02fa1c6495780791fca00f423f81c71ec505f68d183c908a902b67fa817d1fbe02b43bc87190e3e468c38e92d908a91de69578737850e3f92056c0f505ba06ac23f8fe50fce0a9c05643f787ee1ba20bec3fb01ea3fd416e93311f2605f439b81c71ec600f403c8719234611541dd83cb141d1cde1fd817d041918f61cf90a889030b7404480690ef61cdc5a08e6d250601e495a8ad9096e010401d8467088617cc7a089931e8906768318005090218f4146819c8eef4a5474c4773835e005c1438eb2833b0fb4176819d07a91dc600c91aa8e53075c0ef8f9a8e170b7410e808900d2489c73687f68e070fcc17683d506be2022240c005090218f61468ea289030ca4227c28d00090fc60f081d720410ca61cf8ec685a700ec03c42c384360a6c3e4823c8573101422542938226058213ec35f08a909a617d90fc84131cf4393409f9736081a02cc4db08b900160029092802f0ab43f1400580b209a48318017200e001404f8f2d041205ac0b48f7902ee3eaa104c03b035e075c07580790e361c7c8bc871d0136161410340a7866e0e8a04fc2d7043a027c01d8208813f113c778817705ae03ac04381d71df6043c04f80411e82113c2948ef0813f05a410e806900f21c648df91a30e921bf43bc8ad9096e100c29684490ee1001684281d701d60b5c10e80a705720014149809f04f90a4e15c816505263a1c74680470a523b32149c005043a075c07582d7013f0a4c15581af05361df494b91b70e52067c2c0809e8573087416b82091d0e0b5c10e820905270ae407582310fba07dc48a40a781d607ac053829304fa0b0c0bb8efb035e0a2c48a427d9d0e3a6402181771d19029e10e82d704fa029a161c2d705a60b0c15c804305163dd2053c0eb1d0e0aac0d780a7053509f607582d7051609f47a681af0fc6414a161c2a90fc601247784293843a0b5c7a6820981d606bc15587e0802f418c16b805904d2005c7f58f071fbe087415580e105361dec94b8b410e520824751803b00f201f43b988ad02c613b414981012005082614592291fca06ac3f14017802e421202cc05921250816267845c832f0d2c3c887b107c5062e0ca820c82e7133c27f4059831615ac134805920b23fac75e806905ae021c07381971ef205dc7d581df021e02a4809877706be05cc8408205208a015c5318716840b05a40348219255e00fc3c687190e361c0425b91bf2346100c0a981810a5a111c2f981a920f905ce0bb8fab1fd6077c043808d040a20440b9420582d21d2438c8079008214a483b41979fd6042c01e8197202606b40b587b8832f065c84080f7007a3fac08580e7010e0b5c03483ef22d23eac0ef81670fa20bac1af8719237e00e43a481530a5a1f3484384cb2106) (ReplayFast.packedGroup 6 0x3a4c2968dd301aa1ba46db8dd59b8a05946ea85ae9bbb00a400c862908713756236806d08d23b3c2948e931b8e36fc6ea8dc5032a37026eac1d90ac6042441281531d4a1d0c2b98e391baa3b726edc3c12285376606a8029093d37562058494877b0ef41d14dd381aa01b436d85af0b49373e3c8834a9b9717042ec489b91361b526d8c2370bc1366e06a85b08413026c104812e9b2f1e4c45340158aa200521e9c06d1d2500566cd8db1002a0f4c0a58559071623821e9cdb11b9500566d883970192366c0b182151b2e035403785b11f3d001e00a800707a5372e2ac89369b2f15646cb4db19b6203546e4c5b11b7d371e037806d1d3d37160368eb09b8718a42f44dc190b6215627588549b7f01cc03690c11b7b11b47724dbb8c5a1ba20cbc335032d36e63e487e68a0b1acc31d85049b6303546d48db082ab09b48c081549b673a6c0b28e8e9b63366c0b180c91b62366c2ac806d1b6636d47704db39b6605a48204db7819208541d7820e9b6b035406484fe9b6701bc7e94daf80de01b474e8daf1d5d36c61cb82149b5f05947484dada0ce36ae86085fd2199366e2ae8d9a9b5315442d84d9b9b3621aa6d3c3c5225e36961f18da38e8e20f26cdc07100da0e4c1cb838b109a21444278335078a1adc3788837107a1e443a3834b1b360f8a6cfc58510a936763c8834c9b3708c417f828e9b2f24f44298201121136560b4816b1ead364e03980711b23172430b4d8f85ae1eaa3cbc797030136360ef81e12251266e89383e48fab13d44cd87d4809f013c07880829b17137422f4d89819a032c3334d87881e4d922b8c571224536160ef810f02a91a1620e86a68d031a0437186849b07070c3ee482583be043c0d68165104936060ea8115224535fe26c841d093d1cb6396878e9afb06641d2402b80de056c01580d89af720843f585d89af314446bbc6c90d4d35d6346834e9ae7170c2ec4d718a3215dc3e9854c9ad710942ec4d2f8b9217a23e8c5c30fa2188262ac341026a0d72601c6330b8a1882216c42d086a00da4d8c3c507c9269e3aa880e9323170c2ed87c98f921fca12cc08d012218b412c82ce91ef092c16348d589da19b2444c093011e15ea441c889110522ce86f86ee914318a4374489b90421e44453439d872e26c41ce88b307e6226c2bf88a091670c8445948cf8b12160c4a848b3875a023404882cd058e18b4118838f11661b4c41087eb0f22497446a8cf9119d22ce34486b1116623dc483d25d11f7176c476c72f0f29212619a812b069916ae046808f03a50e761cb89b118aa16ac1ce88f307e615fc476439d871e0ebc5cd83fb07de21240468091073a3cc4157906a873b0e3c1d78b9b07f60fbc4248091208e23ec1ce874124ba161445e48fb84fe0ebc5cd83ef12ae0fcc4d34849811a0a5447d839f1ad6212247dc2951a5e212647d887111a916ae1ca88490b552196197925c9093031c10745ab80560e5400d838f02820e5c4d88c5510ca21d44248907232616aa438cc0324b916ae43885ab1103300c45345ab909203440638093003602441f988830b563e540a5816711023a9c2a780828b5705940b58fab1d2a15bc0418fad0a9e16aa483c091011e222c14a8f911eba05947ec486580560e5400d838f02823154046808f120e0a544c88d711ae63bd477f816510c926461ca838f07e600ac00d8141120e0a544c84d7385560ab40dc8fdb050e3f5a6b8c08d011e3bac15582ad1ebe0a1c7ad4d6f879643826b6cf3d055a412a6b5c2ad05523cd26afc8210f224972697c08d011e0ab41548f02920f02444838d2f035e06cc7b44d2f920e02340488eed035a3c424c8c9911115269e049809111e6262469789a69aaf1af458d43f38126023c1f94d2f852a123c8378fab06c641624d8c093011e26c42bf83f3132931761d88c5c9a4f1c4433649338e6a1ea2483c08d0122023c7808fd903723d7246fc933120e0f0446f493387760f2c49949918336264267cc5c30bb5317612582ce967b02340478b2b96562cf262ac02b02c2154c1894bfd8d622ff2595cb2b1ed606cc7894c3d8f4a1e6a61bd11f10712cf659e8fdc97f72fec1b34bfd86ce1b4c5fdc715105522262bf888897d3024c0478be58a3215f25d4c6b106720eec8944b9b811a023c0e84b41837206b47844b3f8e9a20e259ecf6103723c12595c1ad035e3bba115c22b045a1a9a37ec06904321bf2228c4c5081617f42284a6385c607a491349c38d661bba4dec4dd08c50e861d0881680a7014c04149a38c7632a2419c833103d265e2e190e48a93438c36844198a36152420c86a692f3170c2ef49718cde257638888268cf719ec86d49158b8217145fa42ed85da0f5204cd279013122b607492ae914b047c89148358e021c6a418c06726e520b60308036832703e40c98082903b173c409c6c70d4d202616a821b05520a6a403c4db08c51f4e26a87d290030b0407a91c68ff70cbc3d947f7852a18d483a47ed879645223f3c5c10bb51f8e37b86e88fc314642bc47dd822a068a3ebc6350ddd140e07b85028fa7105422f47d18bb21d543ff47cf8dea1ba23e6c6290d0d1f263a0834a8f7f208489a47bd8a2614aa3dcc3c1074d1dfe12c835c8efb1b242a6477b8df20cac33f4779866a0f141b343ab87561ba23bbc7a7065e229a3b9c58d0af11ce631a86248e6f)) (q (ReplayFast.packedGroup 6 0x1a4531461989a216c204ec4e30c310116022809c8b6705ac3fa44b982861e22112c0eb0f09026e25c82248087010c04d454b878a44ba0a8c06702a1031604386db011637bc88a8ded0112379493e8de325f237dc34d86931935009601380d3054a00948a691cd00de01b424b8493021e01cc2a580290db603549b2856b09821c7c03884a505ae25cc2d285b30a5a077c0089189244603141ee4259876209624a7c57f0b0a253a14fc2bd19420a7c8e34d7ba1f2127c289840f0a550a7e00f8021053e035c24f4cdd810e02243034ca18196033414f8035093d326e2fe861b0b5120fe17f8400905f08dc15a47b7824a0d423cbc8bb0b0a231a2ccc5990da51dc635186168e4f19c44ae86d48dff039c003407ba2fa01ea003c0070f2d197e35c86af0d6a358232ec7e70bb6170c66e461988da1dc22b9c099194218cc65340998c7618d464d403b807602622b8c86b21c221a2272c1210ae1099e10c82e304cd12562898578880f174401b42098d560822102c40d0409089620384a70929037611286fe8133037404c8078895704842ba91228887135c2b985ae87a7046c91b42eb8cba035c32f40e38d5a17046bd86d0813f038c04f82eb00de11b42728fd085d701bc0368e9f01c70bac1e984ab02ce027c07184428957027c071846700da20ba221c467088604946ff444389561582071c0e308ce0f4c22181670c31179e2bc936488870bac04f84430aa212ae704801488870bac22180e307a6042404f846700e601bc291885b0ac220fc41088290f4a1cfc2de858d03ce36fc2c3857f0a9a1d0c36491a1109e21ac0cf92568887110c1e9816505d6367a221c3d302ca0bac42d4209a28e1bb2071c2eb07a6038c0b2820910b5038e04f846d08ce0bac0718dc5019201b401480191bc236dc39384390dd218b48e38e8881c7027c17583d300863764233802900321edc6f081911b6e1c9c1fd86e91b8210e4071846d00e201b403185e71d763b747618eb50956110a3dbc46d1b891c9e1ff81908887086416b809d08861c9c0a387b685d7154c17581951b8a027c1758e0b01aa08244ba85351b91382e23386199b6a186221fc1d901d620c2175c4e5013e0f4c01e819502c6382c072843f00f200f408482ea887f11b47a780e5007a01e40dc843e9c1711b481f4e098a6a21626dfc1e70a6a054a6cdd26b0da90bae38d917b05d526362b4819e85d7032400c898d2355027e23383d31b36027c6da82eb0fca059c6df83ef032136fe3f2807300e2418485f909121420b5c0748dbe9c0b0c1c1f34771a16211bc85f4753850e17aa0e4c1c90dd10bae1fd8190813f01cc04f903283cb07943b8409f8ea608246cd82eb07a6039401e809f0fcb01cc0378fc286f307641bc475385d613946cd83d300de01cc7df810902d603943f2443f821205ac21f42eb87a606ac0dc807305d63d2204fc1d9013d08262dc8208813706e406f809a8e7b04bc39e87529c0710843de4e018d4214aa6ffc5110a5537f603980710d8a185a4b9c58d01aa01cc037806d0052009434e86930db6125c9b3914d0a9a14d43b589729bf72574336409f82d2027c03c409d855e02726fcc6291a5d0ff641386d487ef0ff41fb4df58432099a6f9c1c1235537c614a90d49bd718ec3004de980e601bc35086950a99379e31d83c51385378606a80d300524d9c6eed1890021375610e87aa9ba708dc1a888ed0bc12b6616e8ad89b7f07949984833906644d2221c2d704320abc060809d08861c9c73681808e3f01b438f84f692c748ac597471f81aa01b40149367012b02542b5461980da3b8a1e9c3d30e3e1864233806d0a5220be7678469105d186623686188e3f366c4b1846700e642c4237871e9b3701cc0368ed692c714a41e9cdd508ce035406483d308da13fc7c6488d8d9e1c2440f43ab804a006437c86e907560ebc0a0483f8daa21a2417cdb51dc51e062e485ea8ee30b8c99846518b0e223230cc4670a52194423586188e3f36d485f465181aa032403984ff217d18666da90b48c2b1e441a844f38c321a5430a419181920642272c4671b6908266df807300de08242728fc0841336fc41f807304123e1a175c0c90ee1082627984eb1b7e19443c0819502c603240398019007a0424272903104123d1c417807100e6417c01e812f01561c7c95782eb209e0a1c847420983720822272c4e51b3520fe0c7878189ca119c00a856089cb19442378dbf09ca13ac27984f108ce01cc037852d107e058c6ee87810a523ee40b490268f03374c064807300e201bc0148019041e36dc10a81bf07fe0fbc4b184391f72417484c87811ff5258e374862912c5377641f86511b7e01cc0378ddd1bbf059c7e14ddd9b7e37560398f8690ab35ec36a483f8aa621523e3c6ab0dd919462758dbf00da01cc76a883f09ca13cc06a865102c6063c0ca8e8b1d521f1c29685b08f8f01b4039806f1d2e076408480711d6e034c41882e305ae3b143e38ec08ca301cc6df806d00e23adc0378e9709ca13cc23380150192158429685bb1d52083c10a83ef1d8a07941b182e30f023a840e081bf1d0a3a2c04281090ca1363e10c8d8e9b7f13c46df84eb12c536fe27284eb08da01b42348ecf0a523a4c6df8d9b0a5a371c06a80c90aa6377437c82151ba937766df8d9b00da11b42a984691d9e119c6ee8dc70a52) (q (ReplayFast.packedGroup 6 0xcec34683fca14b0f141f14dd98c66376284ecda30ddd42661e284131c31195e2c68656a12716145bb4b178afe2c5a7add3451eb52f162c28bc4a11f1b1435384078b9e101a7f5c5d11fd50ff61fe85daa10f0b64077915ea10b383414447c98f9225e23aac755065e0d441a581250d1a177e2ef852aa10709041288036a0fb1b1c13b85cf08a6185a1fec72f07f941d683a86d4a0ef03bc33582db22b92236358888ca0eb438c67c48b38d6e1af4682480b9166202a728c3c50c6a3942392c0c30e4a168a833c55916cd418e5ef83c51a3d413611b904ca0c306640e74b178b0a2c5a2efc4210bbd41762a591250d0928ae2c88593145537066e090598b86188a829cef1102d414611b8990a09f1ed41f147fb8ff60d323a5c7910e9531ae2c28c6aa09b0cd46dc50458c5e1ba281dc0cd0b611ed638887b493db08044f6411d823a057281bc2530bd93bee31a89709bdf3bec6f74139827209741ae502f8b2637b2814c815204f016c0e9500b8a12163c88d50078c6a3862802c3070cdd400e21a85ec9fff06549584ffb89ae127a7f5c2710c2d3f962e485ec9fbf18a43c04fdb8c5217c27ebc6291c8d20560e7881503a53f4e31a866c9f9b015414748138b92204a7e5c2550be13f2619a86b106c93f1e3568b9c9f7f135c2d84853813e214a7dec45d09e53ee62e682430bdd3ece04f8fad926a161449e4fab89ae3c4a7d1c4ef09e22d8a7cdc13d04a60d727c9c5c50c66188a759ceb30a553e2630b861104ea198a7bcc58517012dee2c28b7a9eeb16145be4f6d97222d9c31a8d2722693dae75385850afe2dca7b4c52903a93d8e063821517353d8606680089ebf17341174f5d8b0a30a27add1151da13d5e2c28a189037073c40d81d29eab16142bf8bc49e9309542f64f458b02346a7a0c41f006d1d7e097875f040d3cd62c28cee9e3f16146754f178b0a339a789c40f093d3c4631a87c69cc7398c24f4caf8b0a32ba784c6c704ee17243094ef18a0e1a3c7784f078c521f3a6d2cda50ddd349e41384ed1a4d3c0e092834d0e8220ac86e497192e244d277fc63b0cd93bee89a881f21be159c72d4ef58c2e184c26e845c9bf737ec89a4ef1a26e14aa777cb291ddb160458c4eeb97be16045e34ee1883a17a276fc0e316753b6e11b86ab1b9d3b6620784a29c5338a41a84dcfa26a4394410868d1b9d3b46189854c99873b442c2857f19853b4668c858119992b16768858715893b4668c8583159d3b167628ace9d833b1c7604ecd8b0a31ba763c5871d8b16145594ec1999a16245674ebd8b0a15fc65f4eb7878a0a2275ac5871625382609581f71c11347668e85810afe334268ecd1d0b0a3312759c1370ac13aae36385d10d4d3aa62cd85911a052b1e5638d1d0b062b4a563c57f0b0e2b1a753cb751d4716045c44a6b94d629b42c18b8894d715fc2c38a6a9d373a6c2bf8cc78b0a331a750cbeb0afe2f8274dccd30b02347a74ccc1d183e160461a4c1d8afe161460e4e959992160468a4e91951a15fc5474e8f884214aa746c05f087137be6f78e449d17311c54cc58715313a262e682430bd53a1e2c28acc93cf08044f34e858d8a1a9a740c8fb06a139fe5c98e7d8b0e29c273cce791cf72adc2c28ad29cf316242c38cd09cef03ac6c74e6f9cde16142c38aae9ceb39c4739cc1f0b122a3a738c5850b0e2a22737ccc90b122b2a736ce6d19a6162456a4e6d8b0a161c55c4e6b9a6e161466d4a6994d22dd42c48a6c94d316142c38a689cd3144c733c0611ccb01742954e638c523842730c6431c8a45bc4e14e498c523922387c70f0da1065e1e281968a9315246b94e5d959e2b162bf8ac49b6f36dc2514e5b8c861acc376488d866a223272cc5930dd9395e2e086ad21c91aee19a86bb0e11395619686869ca717143218dd89ca3369470c4e4fa5261a1a71dc6c71c75393611b8870816b0cb405a4ae795ce2baa579c23715e5392e11b8685866a0d2a20dc41b0d09392637a867c9c8f08c43c04e458b8a190c3104e43864a0b2271fc2ff059138ee13b86169c730c947164e09878a382271bc41d0ba538d611d82d08d07133426c86829c67133424f4e31864a1a1a717c41509aa127a6dbc41d1b6d104e209883c9c5b093c1644db7881e36da715c321051e0e540414ca3875a328a551c19b154537ae6f586d29c5344f436a49e583f62792411c8230f4d389e1dd867a9c4b027c4a24909813e2422711c3c50cf538860188033054a035c9b24d218c86348270fc335069d387693d86d29c370c941684e198d6e0f143774e1784ee13ca70ac5c50d5a2232114c229014d384e1e091352242029a5a7cb4f114d383e26c82f51c1d384620e9154845b08b410f85ea9c1f0a9401a93648b331ab42cc8c029c1b208c41c4e0ba24a1bba19dc33b0da938263c98b2e9bef13643314def8d561662650c321194137b6359863b0dd9366e35f8610993b18d43218c9c87cf366c1f34deb8c2a20826f2c59b19f9378e32190e09bc3181c114925c9bb311143004dc98c6a0822651c32105a1026604c8ca29b8b18d48704dc18e6a20ec3774823904644d26dfc63b138536de12785ee916f027c45b4d9f849e17c2650c24f05a1326e04f887894c711f427949738796495c3fad2710ddd1fb6347834c875700941d547d581d21f523c4c6b70fd91e163598dea8e3f) (ReplayFast.packedGroup 6 0x1b42076c16507c901f603e848301da23ba241d1e9135a0e2442d90dd10421e441c1837f118a032410a807d00da229c1a7c16702ca3ac20b8c791066e3bc438440ed8296216c04f855b127901f604f893d0ab614ec19c87ed13421f9422388350bf214ec13191e910b626b435786cf10521c4c41087910fd6027c49e806f102e141c2868dc701da01f4072816d024a14ac2418fd080fb027c420806f00c6005c03e803d00820d3c2ee88c5133a094c7d240ed813e24f4420807300da018c27180e9002e01f402085dd133a10c42454017807e1bf400b40e981d203b40b847ed8a7647a44d6807300e213cc3188d6f136514ee8f489ad0a76476c4d0453b91de216c8f489ad0d5e1b3c40f87d910421e44064807300de01b41bf8383118a085448d8e971f3214ec0b587ec923723bc8f489ad106a26cc1c1891b0bfa441241ac06f00e23ea203ec83500f947a604f85591279479e19c83bb06c9477e82c823105220b228eec62b0df20c9c33f4dc38862370a8edc07300e213cc31889b321c20ee48eb8d6f11dd475e039807100de1b1c8e886a306f538063168e010bdd472631491bd886234ba8d2c22b0549085e10c821704cd32861d68ca0a30705948c14139876604e28c8c62d1b3d011607080449b1b18b48e447ad83ae3632228c0870f5909ae2fe8451242609aa8c1c1d9231145460288082a28f18a42f54f49825644fa3fdc7fb22fd393e727867c9b270d141a186c71b26172483e842d1e92458a18cc2d1059e0c64152512b8b2244ba0bec62902fa0ecc12985eb0d4618f2894c3c11b49442604780930af943de37286869cc7023c6dac08d018e44a2116c33707821e4a0bec62902fa0ed412783251c720b4405191510459315e36382771de91cde33391a482fb05f46fc842f0b923f2c39b86291d12148c6da83f322fa45dc01b8dfd18ad36d60be90f70cb2398c32d86311bf214a429186290e6e464421785c91f963a2489586e50dc21a1c8b38db50e2e1f0c063803722120732895c5c9102a0f6400891232213047c35386a9228e347287bc17d1bf214a4314873723223f2c33f86810dca1c5c0ea912b23dd05f639b86291d1205f4372919682fb18a439b919123963ecc8cb86dd1f96436487b85f10bd214ac3518695026605f287bc7370c5246447e591d70a5244ac8eb81d5237a032c8ed4fcb8c5210dc7e547378c521cdc14387808e6f18a439b82870be11cde8c190f7063a0cb488487370a52477a884c437085e0c7419580d101aa458c1ec91dd01aa10bc21b80d122c644241c485610d92055c8f2c28306f51cde33384ff0e6d477e21b832d06560e248ed51dd8b9a090c137822e932b16044ca5183850e460a8edd1c7042a07528c1c32b07360cac18e86290bd61734350832d0be2002421b842f05fe4764372918322ee3a6c68e913510561d1c9398e98a3b304dc89551d7a38e1c5c8d1471ba3421c6a8c8c3af0df2459c343820b01ee46428e9c27d01b147463638616a39f22dc712809f10e223828abc43722ad473628985172245472e2d581371ec547262e682470bd5471693e86132387196c15251c1819608528ded1370f8645628dcc3452245460e8ad867d09be199a631d18318c50ade15b82a50196035c17a91a4a36f43e400851a589fe1a02885c543016d107e28d841e8cbf197c885431b859e0b4418d82a482630ecc0ea81d102624692705c3c11c1649728dac2950f710ac614a82b08e5b1cb431151b1a3da13da8d7c2a907c546b621785150a5546a65808585160946960478036a3473624340518f8126463a5f2c3c107492e7e5f286190af52e765ce8b9f15d6171414a8626a1ef0ba41504d778a3235da7ded0f71f7946468c886e8a33f0494714519d852a0e8a8cbd1671b1219fa8cacd8922cd464e08d8312a32349d40e8518f881e00da8c5c4a30b96103c2f751898212054a179c2f30549461e9b380108f271e4c1a551858f4a205c2b683a489b7136c22f516fa2de2d1a3bcc6b70ef1460e1dd8c0aa2ff0f041f2517d8a4206848bb917b9ff615f28bbc5770af2127c0d091088f971a143e587788d071a0c87c51678d0e459c33f4bfb8d562fec89a4229852a08a28a3c6d3103e437c74d91471d3145d636391630d4d2ece1e08bb2a2e710348b5516f852a359a6ded0c11b7a43228b6c5eb0d46172c2e6835d026200da8b5c33f068200da8abc3b3085e455a8b1c34322c545a61b786a6a2cf134c27f5163868a00da8adc4d109fd4566333868098af16c426f84d10d011bce37686f30d660f0462b5157827a454a116c22d22ae1a025d9c3cb1765455e91682a4a2ab0f043789271074d454e62a835d067e00da8a8c62905ea453e11682a4a2931b2428e83450d4d1fd61e087f5074d451e1e086ee945728ac51b859b145928ee51d913b8b1e28d208cc75d1071045e08b81190d4d44de0668214a25706540ea4229a4ba0f041145129842a073288fcd5f226944661e08dbea223028c0e8510b8d5a343a7e3c6d1226a3f1a882c3c121c144065be84eb16d53a0611b8e80a1fb18d487dc3c521c143de362861297632ec4505814b186143d62e18d6a9a6333b42c08d30a1e71aac3588c089b9f08dc6e750f18b363c42877c48d0c4d43b606583daa1cf103423050e38b86188241fcdc51df60ee441f50d38d62152285dc2370677)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x29b4118839715a60e0c4388a7a83d312f40f4908681df2a3c1cb844b15962a3c56985bd10421e4407790e1061212143f243098462094c34740ef88962b2c54785bd10421e441e58a7b06fa29b492e8231090a2b4439f8a8f08962b2c2de88210f220f2c53d837d14da4974118848515a20cdc5698b4f079a0f3c40f90df104e1c4444388850f8e0c2433680ef12e10c263d2866d12e212f418482a925060ea48d0810b1319112e5478ad30d56112c3e547e595a21cfe31a8ace88972a3c39f8ad10b7a209c1d68321159e18d4225473f86561be4569867f0c621cfa3e5ca611b9e0e3c536473f870635bc53d448586561be47ef86870cfe17c426986671b120be4147839500aa121404146ff872e2b4a347d25d14d917e61e58dbe8b7b0e5c89a8ad281df03bc25e915e8897170c397873523be176a205c70707490f4635b87ca86eb1adc61b912e8323023c08091e0831f019497441518982102c22540e98216075c0cf40d5a036406429a8f9680f73a5c3d840178d5e450200ac1250f79001e00b807d00e601c4037801506ea437440f90df00f623642c9828904120ee43188007115e0dec351861b11a2396c469400780f601f400a837511b22574426859321ba207c3ec80070d1e446a03dc375002a03542d8807d07a203a40a88163031e06541c485f900f6240a0a8c01506ea005c1e880e900fa437440f90df0d9a03542d8899d0b2637b40a8820911fa0e6c318883481d301f486e882b0e8e03542d885bd07060e240c880e910d62704497820107ca17d61dc91d681d3027c357807300e201b42c982090c6203a449186ff10c116f62fc890311f2082431880e88a6710c43168d2e82a3437440f90df0d5e01cc038806f0b260a2410483b90c620dec1998dab0a6501ee49e809f00e201bc0368593041205447d3900d1d7201ec7bb415180e601bc2fe8dc720623f047c2807b81ca054401e807a87a300541ba807d21ba207c86f83350fca3adc1e880068a6701cc038806f20be3e9c2fa85330e110f461ca87ec800f005403e83750b260824318835f21ba207c86f809f0d9a03542d8807300de01b41cd800701d221846f6883510cd03a6039807109e5001e86e881f21be0a241e88593041220a439f87130f321abc0a583691d3a3f0445f84c9000e03a40ff85bc8fcb267403e4375929601f200ac37512fe005442d807c86eb01f404f88c506ea1f9403e884113a51f96421837501aa16c403e88450fca24041c1816300fa03240378215125a36bc1008f7102ce3e7a422c07d002a0e2c2fc484380fa210c42d87e490870dd4092801700fa01cc038806f002a274c46b86b510822404453878f21be0a2437683b90c620dec351861b137e396c4e3484191ae0cd429dc14b0796111e35a8c3705110dd61ba88e300fa00542af884086eb01f443488590029085e2c3807c80c7368c8bf401780c614ec00b89091222035429685b1002a211403e8073042e40c410088e310d1085e29d819080c714ec00b89091222035429685b1002a211403e80c900e23894031855b10d20854100900c80c7005c48480151c4a156c29d80171212244406a852d0b6200544e9884511ae210c03e80c900de01b40318869042a08047578f9f02ce24dc0a5814507363dc441b86c706ea14a43c889bf204640ac1a884470082085a488c017121200544884909802e01f448489110d82216e04f885a922325fc2a78e249213005c03e852d0dae1f92471c55b1c49211603e892d002a1b0449785931221005e29d88451212005c2a78910802f14ec422801700fa164c497484580fa005c2db807d0d521b4c415874707ca16146be896d11c60f04422496d80fa005c2c9896c9afb1aa4369882b0e8e0eec1f24851867235f200bc01707122142485c5851215214604f801710a2156c470485190a21aa4369881f21be027c00b854b0ab6251a492c2650c05214600b853b0fdb156c484401780fa14ec35480d5019201cc038806d042a005c428809f124a1fb436489110b621bfa473c911078a239a492c53b0d9a0e6c00b86c710a214ec06482150d5201f4104809f01aa14b42d8807300e201b437f89230c86249237fc83304120b9c100900d20623abc70e84c9117e1bfa428c0170a7621444d0c3c11065005e366853b002e0e6c422c6c91301005e29d80c9042a01f435480d500e601c4037806d0a5a1fb436389c1125e16c446c884510d6080404f8f9f201a40c47578e1d028a111c0b380e7002e38a23f6c53b0d971b341cd453b80fa26743f683831342082431880710fda1b3429d86cb00e613ca74bc7a51359371e039806d1daa17f477349b3866a3d224d6c3370749268603e853b1342252e2c2894a934301f42c9899d8b0a25b2439c58710e525d62da866c92bb156c45b493d8c62082245fc5fd04111fb629d807d0fda235c45f80150b26236249bc6a90de21bb41b185fd12021b1c4df491b8332495a477c46b2169210604f884090b321ac2c988588fdb14ec03e809f0fda231600a885b8ab2210649b8593128d20d6036832b00e20a3c00c80270ef64774314825e8fdb14ec1c18901072a21a419a897f1202052c03e86a900e601c44e987e50d9613cc31886ed10721d741e583668fcb274c2c9897e8bf3239c2c989028a77027c2a78fac80fb027c49e807d0a9e25d2241c66f12ba) (ReplayFast.packedGroup 6 0xb746ea439f83320e7c2be848d1cc117be319866c821318b42f7401792f2210c36286bf0d521a6400b8339079604243328125027a45045c146658d521a5c295847b226a438440f86310f32452c27941098796042489a88210f221e9492e8b83076615844288ffe821306ac118863d17060f2c19c856110662ff48a0816303ce012408486648c7b0ecc31e414d8c6a235200bc979108606ac362833907962fec7cb8f99226a2ff44198821029e05342cd87910f4a0e445c48017135a49740cf80490e793e661e589d310653e5e34b884312f244d441087a50ee53c0e075915c82f7248c92b829b02f6067a5fdc3cb0672052c5fd4773a4ae0f2c0cc8773106537ae14a892292f31b1c3628bd30d2e25e42108f0292f31b1c4bc8beb0d5237aa781c52b024a04f400b8b4c9bd715245f649799eb21b1c35f897902fa1b144219135104e1c4457b8bef177615845e384ed21ae0e545d549798d8e1aa434a8697086214ac2f68125027a08c46f58b4c9087210c5ca83b312f21a647cd48439d3625e434b86c717e61aa419a86d310421e443d2834b04623c0c3168d43166e26fc0cc88429e071b1c5f983350d5225e436988210f22391c1a549799a6e1b1468290dd10421fac34b86990d8a1b1c5f98f03172a0ecc09e835d046214ac21089791a853c0e6828f030a56108486e88211f0b1fac6b98d429e070cd47818d049eef095c09f835c8ca3194403e4f598c5a093c3c04729875e1ca2501c0eb1eb127e64fc83cb14053dc61d78400855b3dc483582ad20913dc615782ab208d19e6177867906611c5e38b80211c653bfe16a8efe9eb30b6c9134185830a056c189853d0a8e45a2304c6090c1e1a9a3eac0410fa905560108082801f11a415c400d801a003c0aa426d84da46046c241db83b60b643a4482d882220b2780c54102353bfe154830e9bab02246ea4ee7830a464a3bbc777135932fe1da80a303a92ffe2c18cbe938314444e04acb8c560c94565490992120eec5ff4c6397f20eec6284b0d87820f2c5d64aed87822422507ca0f15da0f2c5864a0f87820eec57e4a0393f20eec50749f993f2280a5d9cbb318c53ae686d8bf89d5f0f2c5d54769882e14aa055c0ab0ed13a4674882ce93f30f044fc4ca1969a2bdc11b8bea98eb03f48a84c3397ba0eec6194c5d992e161463a498b914e2d9a4c4ca110b0a284a48ccbb70b1229da487c46d08d23b3a44ac5111d09025e04b889490ef436c89090d4812f21dc4948919012e243a441c08d012218ac62e4097852a0234048808f012e066c780413184a63f7a011c023011a00bc00d802d07e6233c45e81311105256e4ad85811315255e1f988c092a318b465048c19182255c2bf8950918316042c28988917b23042c088bc9d23006c0168e909d3b0ecc09e85aa91c7238c2a54e91864a097a71fc08d01221b8c37282ce932b0fcc4ca4e1d864a19fa6e7c6990d4618426e3c29511f11fee19b87fa890b18a42424daf8b921afc30b827f0f0136ae29186a687ab033c1ce83d48ee31a643b84d7d819e03443334d2f805e006c21c4c6187060e72345c03500660d1a2efc5070d16177a62cc62b0f9d30de0d1857c95932b242c38d1e975f3a442c3858318692cfe16780f523552b2e1d8824b059128ee1e0909d22fd28ae1e0807b22fd281607c80528b2f165c2ec40ef81de2b524efc2d7030113d625d84f48f77466c3dd46bb8b821aea107c20f1a6d274e5158a3b148d271e363837a938315342a78d8a937f0cdc4d3c295075126761dd90d507c60a4471f49718b861b44410881f0a9225b6210817092bb1f742be42cb803e0b2a4a5ca1d0b12278249ec431206d24de127862d0bd524be2768670861b0c34957492d8db61ba23afc10903b21d7a491c3cb06720e8a022c5890089244604480871fe1242662c83cb175d0bd617a82a491fb133c23148f9a1aa0eec92848e39b4626c246ccf731de606bc7b341b9837206cc7f148d785f6198a469c0310281054e087815291a3043c0cf48c5875e074245fcf8d08da3e1a457c4d71b0d11e60b48f58861b4adc186420588f20812442c4cd1e2521ae246857690b3007442c43a586720e92433c061006e10bc3f2485b8112021c7804859806610e2426c439006a00cc1a3841089ab2b344f18201152510565538aa10b222a7a08dc11b02b506a626a841503512116422820103f6277a422ca0503f22a2a421c6ff0afa15e47d585ec908318a43bd483f80ce01a41b442df8c560b7a41acc610e0a142c8c447ed822605723f2c06104bd1f7e37385ea8f97173c22c86168f7f18a421885f08e7f1ab432186ec8dff1a842bc857d083a3fea347cb3f0de116f636d87ce8b47168c0cf91a10fbd112e31d8d6e86fb13b421283098cda269c2ec420f87962faa077ca8f0dfe083c56680ef06122b445678aad226a208441387fd0e22300c2548efe861318ac3148a6115962b3c321844b0f7d083e0778a8f072e2b4c107862b0c5229841be8aca841f2a3c0778309041d112e3fe829520b1083e568839715a61aac1078acb226a208441387fd0e222b3c55683cf8c6a152487184a70cd9083e1ca8ad1072e2b4c37386e3159e2ab41e68635154213f427690cb107e067410743cd8b9210c42f64309951e08c41848acb072e2b4c3558997159d0df61c1838f14f63934536430984a6)) (q (ReplayFast.packedGroup 6 0x2b4455a8587199d39c626c849e9c1b148409144c981ce019416d84c9237531f62c8858f18f935de25386209abf357c3674d59a17241ec30f90b298c7254c3924b3d807a03940b58078814335640504add8112021479547e18c5a1f846c6842c95a71a9428a8517210618f2209c4131b7d2ac626b914d00664d9a54cc6990d46184a3e6c6e50dce1f32544cfff07c91f36192867f076a1b94373824f0f9a367a0d2c1a522f92a161dd87a322e529b61dd912c834b0694536889a94e3161c5424a2b8b0628aa0d2c1a5076a0ec45354a6d834a0ec41da8a6d14d506e60dc8f1d035a3c32536c55314d901ee03d83e494db29b453881a5076a2a162bf858515552a0e2c28ab094e3161c536c1a5076a29b451b858313c129b61da81a502562b04515c58115591f366c687cd089a40aa447cb3d111d1f863f085e893cf055c09147e18e16096c2f84675847e093401b440b950a102c54d4673844e182413b834688170f2c53a41a5875a0ed42a883b1034a1b24339917908163d04536840ba2f20eb41d883b50aa2069436486730cea102c7394675a2f20eb41d883b50aa2069436486730fc22d32205c9e7066e0f0433a88a70ff61e3c0d8840a8ceb06ec0da8a2a8ce72b743398b9315a6311c5f88e090aa62912339ce7d1532158c29685870cea19ca4f3c7e114f506968bc81a522f919ce5388673150506964f381a514db0eb41da8e7093cf069435583ad076a0ec45478c6316b5069628c81a50af227662c689a0834b06640d2858d13ce45e435583ad076a0ec44ec858714da2a24631c3370aa63d245034a6d875a0ec47068c6293b327645368a8f1513376c938914493b316145448d771cb2154c4ec49e7876a154456e83b5033215441d683b10aa63a2c73f83c1135a28ac3d3832f114e06ec4f38ad2a2fb15441da8e7895bb2b742c38d48a2f30ed47364ad18b0a1624568517387760e920d2c5190aee0ed40d28e2f0a992a161e083bb150945b61e0912ca2d3437c4e1491b9ee60d3c7d04823904645123f0c6b7079620cc369858d10421f843d2891a8ce70eec19c86730a952b3e3588bd093cb27946218acf03ee29028a5c1ad22fd318e5ad8ddb17292c365868c62a28b0f044d651418d321a7c35291a4a2671a8c34c869f0d4a08ac93e82f50c2514de284859b0a6d449e1e58288a24b0f2c89750778d621aac5ee4bfb89e22fea7bbcd15084a32f272cc2012235263635a8e588f97078c4c6401d806200723a5c6f90e95003e25d800e88b31b1422c467987623dda193c1030cf10b7e19382de8a071b143e544cd899a140a074c1ad01d1197e366865e891312247cf485b810a216a15bc3b322d9087e10f82b68de71f1c3794319875a0c6218dc62b063512fe25f907684d70b94135401d803a45f232fc6ab0cbd38e63168e389d570d0c7554769881a1da263bcc771916164c63f4df381e637ca02ec05d2265054e0ef815287eb016c207843887d70fac1fa86e8a24304ec099840693cb27940fc8201152927964f28a0aa23745fc9359134a1df18c4784509d9c5e1c0a843c62b21d141ae1dd9048a0bf1d741b24cf5829633d282cc14b209f0f2c19c8446971f0ed462c4b7b96f62e3a824c3391aad368e35a83c124e6368c37844df89be198a823c12520c1359e2348d669c5b1afc2e4878104fe3bd20a4c63b0d66202a0a2c149028a46626b5c5c11ad536e61218f9a9acf17043004d638c5a0eb41908e2c9ac31ab40718421228a20840b8881e9abb08dc6dc4d599ab235743218d629ab318d431d8d58814335846b486331acd01163b69179008a0282815c2f5058d004e315824f1fbe004c71c480b901619b280dc08924153a162e48e8481ff03fc10a50198d1602da75ac14b06d1296e75a8a5aa007163424a4fffa24e0d927b8c339102d348e11b8d229e830f04412d135106620ac2db88249aef0f0433a8832904b1d1c8bf467386ea20dc41e87910f4a1d1c33988a68ceb16342db87e1033228aa339d17f104a2f921d5c48d0e050e1634690ee86d70f0414441cda39a073218fc31f0df23dc217dc2fb07ba137c2d882fb1ffe1e841d781d5022a448c1c29003247e023c26f819d05f61be4374836b0cce19d46bb4387827614a47a043858f420ebc0ea82fb070a0e1c1ee438580e601b417d83b909be16343318385075619cc294848b20310e1617d838507b9406604f8e251066251a33ac407033a01443398675020940360ec8206a0070bec134808f1fff23141ec437982d20de27f8c9790ba6447400f81409c3b1bd470e4fe380e645ca7d6c0b708b93eae065820c87930eec1e58c1882a311ac1e481509f53019416b91ba8427031c1094f93852a3e4a7d3c62312660e8a3a5c3ad0c5624b20b6c12b02da1d2c5974fa587162fca5d3c3c1174d3e7e0c68c749f371c2c2f64d7589de19b2692c41d0945348e3f587911aea176a690cd251a42348a70dc62b049a386a33dc3bb03ee19ea7ccc685224a38627cbc6f90c560c9c3434f378762454a798c5ed0be21a8c373835c9e4317248014dd5876a073a2eec8ed0bb933d636a816d0e2620a222cc5cf08b218423bfc3b10efd19be827866e97f713b465e4b899582162465e4979806600840a042ad855a3cdc79082a91e61214667a85931a2d210e5228585144d1cf6589857f16210c262e083088ccb) (ReplayFast.packedGroup 6 0x208441584cb0f4a1d1c4918be524e60b54228479d87922f045d18bbb1cb242144fd85531771044e0898966836b0f2c86f8707036a44ba223c14b088d06d62c681b507491c6e0a5859b06e908764718a850b1a06d60cc849482271c6c089879d12322a9c1e58d97106620842c687a5074a066424a8aa5079620cc2c68d9710421e941d28199092a1e4419c821d0b0606d41a68b648f3b32645de8b6907961e74419819920062a8a3b9cc8d210a31ec2889135104215fc3d2877319011c6e0d581130e362d8c62e83cb106608742c68b6b0f3a066424a8c6a843b0f2c19c86b11b2e35bc4198821103e19042c687a521be1e64491925706ce0d940cc81e3021e087424a8dd88e3732645de8b6907961e7441981990b1a125438d445181d611426ecc833074a1ac43eb856916ca3b6c0bd4a9f83d63752089cde91bb2044c1e58aa682272a9c35886cf106620842c687a5074a06642b4849502262a7a553caa70b0e325a552caa50336321a6f4c9191bb30e3c5b1813d07660f2435886cf10421e941d28199039e07ac7138c191066163424a8569181d36e63b78fc88ccb0f2c19c86ab21f6436c7138821103e20ac3c481dd0f4a1e643a384cb12460d9493980eb0cc92a8e5518c809b2f1b4489a86b117810f266cb83c91745365e1dd83c11781358611582a282db07dc0b64a9d8b823582416c51110e514e628485690a71095e12b85890b0e31a212bcaa10b0a2a72128c3b10a5601bc28b851504ae091401b424186a609441208555000e048c4164d27862e0c8c06c4c9b81060a3a543ca870b123032649c0cd041931b689181d298d7321c2c08c7098cf1084446cef111192ea62c28c0c96c72eec2c28bb695a730342c28c1093370eec100899b209126062818eb292ff31c42c28c9280e701cc647496798e6161464a494796ce16145b14945876a14ac1fa81d5226e35ea4a1cc6b1919250683a8b7a927303ec041493586f6242e08d881a9207464c40d49018d163eb2473c04f05820a3a38dcc8d0afe3202003c0070e35148600385208a3f001c28f405d800e0172470c00715a519d600386748fc3001c3f048b7800e448205ac00701690e1e003838690ff001c7cd4879800e3cda203c007080d21ce003908e863f001c18f4869800e478a416c0071059219e00391748e17001c3854861800e219a0c8c0070321214e00391d2856f001c15b484f800e463a423c00722d5200600391568f6b001c8a946d3800e458a328c007210510b6003842c88cb001c2324269800e09a22c5c00721fd15c600390ea81b3001c06c4037800e00da2aac00721b1120e27981730d010fde0fb812b1b2d067e056857a80730ce48b983bb17fa1eb41f2810f0362067c01c858a87b70e2c577415b8c563872089c5890b06319a04fd0b7216615bc7fe407d8d8a1582039c58518d901c670287b5200901b60038db8804f349c36740258226056a003c571000d00662e28dd8800f01c40038e25004e0ebc036802500320e3c1fd838307ee027c45b88e10d620cd489f812510020752003c00700fa153c64d400780e6001a10bc405084d01b6036807180e63c62036c073004e01c4036828f04620e0c8e74073871e009a037c3db06b900a609e8852804f085c48580731e3a01bc43086ad0da620843d28029004e0ecc1bf884f027a3cac40d40c98c664012013cf19004d01be03e890b0402155478e8029090601bc064821500da0d3c7b945558a9e009a241c13d000d0c0e181848280df242c037820100f901be78e80c900de08547d04217804e3c7448580c900de085c434854f1e3201f410a897f06fe0804480814b1f41085e2aa80268053009c2a780270ab219440138f1906fe01f44398217121601f478e887f108e052c1008ba8804f027c013807300522502429c63d07b71a942954029813e0e4c1bf88e1013e2514485894721f6190c4a14027813e3c7442988b71e1a0f6c0958879013e25140148019004e239c49a85811272144c8bb48e7813e242c2c689a1128d17d631690e887b7027c03989411e1a251435686d310421e4445388b680e701cc1ed8e250ae30e4c7864555872615521edc07d0a9e01cc00385850726259a069c24b0c7901ce069809f00e601c4279863107b637f46f4858d0412153c4a343db80e201cc2798631130243841dc91d711cd034e04f80d30bea251a069c07100e613cc31886cd1e3a3ffc2b890e101a60dfc78c40d381a601bc1ed890302963eda7ffc07100e613cc48590dd103e437c1dc91d71ffe0eec4814fff8c62263403e45f580e201cc2798631013e242c87d90e10bea23823e8c4a90fa13ece1dd91af21a93d261da82c889071ab431984829e5b073c795c19922e53c762ad8fb29e33153c0034c9b8b0e326a2aac555000d3c362a880069217242c03e4ef384164442745c05f204d23be74785e0813b027477188ef217d243e05090ae813b02744878ed69cff0ce419b8b4c8243048440a463782960f42273c63709ce19b273ec6331aef35dc33641afa15e42a430f9072835b06b40d981af1edd06b677981ad1e3139ce93e82c88307060c0af4b3d8d5e41da568c089010a022c796471ba1b214aa1f0cfa11f6e0f847d745218db61a9c28fc5210a3e00da256c7eb0ffa35cc2568c0285bb16142c480ee8537087416e829a81d303a438d8b3c956b))) (q (q (ReplayFast.packedGroup 6 0xd6e118835b11dd0a66367881f0fb220843d2866524ae06d46188bb10a7230e2090c299024236aa457ca950b0e310a3b9d135103e437c35586650ee519ee7f188728533154c14c45cf959215fc2c18ad485330484366819b0be60e3c2e783f31d3a2ebc14c867a8b9f0484366819b071e1bec1eb85110d8a173c1d9813d0a56240c52b86db00224454457854c94af0ecc82245cf8daa20843fe87a50fd60f5c28886c50be62b6453e8135112a320c0088ac5175e12342e1829914ae189a09ac5bf0b9e17442ec81351d1d29f653e8bf90cca2eb23d5cf2b20510a6635886cf10561d1c40f8799104e1c4441087a5158a21dc71383bb22e6479c2738089052e0a641f181d706161eaa52bc29514ae161c57b4241827a3a7431e84110ca2090450f81991d420ce45534ad986aa137c2954aa7875245cc71c4a5f8df641124adc3c11b8923ce1e590488ee72c343b9412182420dfc1d98e9d027a23842a7838f0a56156c210842b08661b543da8821103e08c432887eb0f32178400e8ea11d7a1db467d4121871e0482467caa71ae62b12445c42114f239bc35885491d8104862ad812087c3052c1f0487592b6233c44590d310e904861bf81208cf721d42c388f2836338348b983bb1c4e06c452f904913ad048653c8e75024243f473644df88421b5441087eb14f239bc73a8d7302433b1c762867b1481045e36f86a7022e048213ac27509be3b42101cd511a66080c627498d81a600a462a833f08662d923b6ca3d20d630fa2e3cebd1d290da6094818085c718d44c641818f32052c6ab836904320b8c0c0876d0e02171c2858708934f0ce44d34a978dc61b94164442d8b0a289212ecad917dd092609e80290a56097412443418d460cfc1a0842d206d2a065408adb14ca37c454b4aa7954e16245ff4f2184aa3c8279bc33907513c762bf8aac9ce710c48c84e1b827a0944219842b04961ed2060c2d7018137961da80a51c352bb6739828e92132bb44844bd78d5a2f5a428c8510b223792721ce4314f12fe670e8bf89e3310cc21588469e1b2c7c2c28b368e5318a43944beb877630aa552cb7b046e497253dc4f31c5e15dc34b8aa4863f032c066820b07ba0c7a53ccbeb14f2161453d4a91984216245484e878c8643ea6cfc3b10c562b2c12583250c1a0b441478391009d345e2c48e8697af1abc3588bd6981f16042c28d1681eb18ac19287cd1b3e093c07a82d093c7303c4f1424984921552781c9231d350eae78883ab0e713b3636681129d2f04d4711c271045e02e471182a095b316145e64203a1b620ac3a3881f0f321ac41dd88771c4e479c1f1829715b2080c8894e69809e0a3a72cc8950ac12fae2c38bea9c8721c4534418b8a2215f40c58c8297d716245e34bad960e37ac6264a01975a2fac5fc8e59140138e65838295189938d65f58585179129f653e8589179138963c78799222d388e06b8fbc9c0b0f1487d8e05106538766288d531672383614a88769c0b192c86d882b0e8e43ec2658e23214a37f60ee8f029bd303ac3924dd996b616145ab4dab8d9a15826cbc5e51b55364671a828e9aeb1f3471c4cfd8b9236442068ef499670dc41474c99971a16145bc4c919966161467e4c819966162455e4c0f8b0e28fa28fc51f0aed2b3612a8243006d21ae2c6886a87d3303c2f640af87d202ba32dcc810021113693e828e81eb113407a43f187822d6a07ac3f101ea468a13cc6c70cb609e430944d589aa07dc0fd8a3e95072a0c5664c8f886e1c2a646ca930b12308a645d11d22912b36566858919952a0e2c38a82990b14442a644d7892a135c32cc51312b9116e32c845b0c21320e36d85130d4d320604a91b098ff1b9c87b4c7b970231ae2c28b94981f0a04245413f834a0b3a09ac13f02692ff6340807f051d2f9624f8702977b01847e643ab8b1a0eaa514c58514512ee63c48c3e9377144c4dd4b6b8f160c3a5b4d09317152d962158036962349a48c34ac38d4a1b4c391c4330e452abe7ba8b90826b04d401b4aa7958616045574aa58d42184a551c1991d2d287e0d08e0c93f704cc01b49bb8db639a44dd49198266001a3cec585143d1e262c28c208ee731343eb8c508ebf164c10445df9d9a3242228c0a508711056774804f1ea50b7e31a8d7485ab05943af419b92ce044e08982d505be44d441087a5082a0f2c3c483a50b1a161c0cd4415a26a207c3c481b508290b7e0898aa685ab044c48c419b8332066c24a8c7e82270b54089879d226a207c86f8b6307961dcc228912b0bbe06d41e5913510421e945b2911f1c9a029c11882df1621177e1e59135103e437c89583390f321aac1b2826121c220840da86310fd61aac64285c30c863dc42ef8c8288a30ce489a881f0f321aac1e5836504c2438431888210fd632442e186431ee2323c2ef845116cd177e09e85df04622a6431e479d99322f0464b838f16de393458a857f0e96322a3b9c3cb0ee50b7e14882de85ab0f243ce89fb05aa304489a8789103e16440da8c0e942f31dc2c8859b18f1262e74e88e085ab0ce40d590db22360b545fe882103d6059472c87910f4a262c5f283b3027a41824fdcc991832325c86d8e27104207ac10087a5142e0e9409b8199039e37541d98b151c9a2dba228c7910f4a392c92e8923162608c4148862b076a390a16ac33921b61e2487d911b17fa) (ReplayFast.packedGroup 6 0x6d473543ad8d621b3c41387110e6620843f580bb002e35cc21081ed0a9e11247668ab5075a2a0a224c3410d621b3c410882b0e8e1e9412583b10c5626721a0c6b117721b3c41087eb1ae610840f68e74856f0adc66b84f119910ade2c284ed1a6509667d58464828b05140b741f584a609643168341027304e415b40bb817629e40fa83d58dc21b2a0fac0bb03ea0da65f68585179507d60fa80bb14f107d636580bb07aa2f5c36788210fd607b421081819ae638d2093c633180612a433640bb8d9a02ec09386e10735049e05d83d517ae1b3c41087eb0302049c1b481f503d90da60c0812703622ee20fac4211ae62ee20d8c29d1bb1049e0c080bb1b560f545eb86cf103e1e644108791189a314c6188127161206c40f68aa4824f24a43668126830302ec1ea8bd70d9e20843d286cd03021bb41cd41f193ee16144fa41ed93164ae20d8c42101c633542c2876c830302ec6d586cd076a472c093c39b076a386a05dcdab07aa02ec2248e7517ae1b3c4138733030210c409381b106d220a438988270e2220843fe86cd0736052c2e2843108ce094c79887bf024a1fb455a8cf502de3eec319866d1cfa08043ea41278d9a0e6c12984d51e6102ee6d583d517ae02ec22485d70c022a4436788270e6606c4093846710521c4c40f87d910421ff43f58cf91ae617fc026842103e207d436788270e6606c409388290e2607b409287bd175d07c60f889da8c032a2c2c48c1a8baf0f540c08bd70d9e207c3cc906b06d30da44f0858513b906060c08abb0b0a2aa2224c8af03ff279471341f58b0e281a0f6c14b19ea05bc0f681f5031d07c60a58a8f20162a343de812519ea05bc0ff81f1031d0da62c48587143906c62e28645089218020c0c5890b0e32c2093c5c50c8e249205dc3d517ae1b3c40f87990cca02ec09381b1191902ee5eb86cf103e02ec1b485d7053a161c5c640bb957a2e1c05d8a30824f0f545eb86cf10421fac40f87990cca16a41d8824b19021a645498a091242312c67c8d73009a1dcc092812706ba0ccc0c0477399ea07e4620469987aa2f5c36788210fd6207c3cc86651902092c1d886991ae6108403784d5824a135467a89e28b9718b412781091c023ee42e5813b13f50da62d48a4906d22e5a376c98b027a0ecc3d5852a8dc3094c1244699949241ac683436990e20da444040398b12160c01c46659a1a29348358c528cb33c7455541b18d9e208440f87990f4a06c22ebca6f053a2b5a29bc8710842175c44643ad8c66359c2f74299875a3bca05ec6b50a6d003605e800c84930a6474e8248803b00cc00e46518dc21b7c101414580ce05121c3c525070d173e088883480271f3400945a381ce3ea2293c1e30b450546020815081771ac44d9400d817600320edc0eb03b50c36073830c80331ae400c44df8d5e05c226bcbc30b0a2f4a22dc15d0a2e14aa1b4c0490f320cd441f836887c33cb40f58e2687ab005c365435b89da435a14ec6d510421e443f585c318ce35ca14cce9d1001005e1c8801684834284765846b2135080e16882cf062e0a92090ccc31ae6171a089c659093e1f7426b409785ea13ca00bc38f002d009e576804f05a1005e00b824b0242025c00b824b1eb20b2c0138acb064a49f48e18bfc804f1b3400b8f59012e34bc210837f02260ec41258c550be6137c09e88e10c7a1a6435191330daa20843f582410c62009c10189450e0609f429f8f8884831a8c34c86130c220a0c7f180a511ed009e36a88210fd6009c1208d73161a43846aa424191de3002013cb3d004e09046b98cdb0ee62f22120cb3d19d20a645e5420388421b3408982a70be631b466180a51ae610e47508ebd08b21ac41018cc90c62009a04bc38f002e092c1d880970c562b2c441832524fa26346c84097802e092c04b812180520dfc22d4097802e3d641bf8421012e10cc2158421002e3d641d8824b18aa0dfc4c68f190f6a00dc203852704e2153c1178b3d053a1b4441087eb119e30dc7fd8df714f5025e1f98e9d10e9005e1c8838f0242005c12987810dce0dfc7ef85c9206e3154217843704820d6c0168091018e033c198809686b7211c71180368483005c2e49037086e10bc12987810dbe2254288884722122302106c42f108d025e62a842f086e057401b808d018e0f541f98e9d055a083404b889310960f8444c4121802e172449e401786fe0e441c7801680472a6c2c48c2a802f048459e86cf10421e943f58349004617cc366845b076604f447089030a56158478c842b0c7a0904328835b002e287c2e78c1c88b717cc09ace6d14f2199473a412186920484011c0c7042a008a090c135027a144429584210766240c09086c50daa208440f87eb0f4a437c12086a308b640a46bd81990dda3a642bb858d0a7e184431887c7176a38746b98c5e8ddb1b142f985cf0bb235cc3448cc30aee163429f86110c621bb48b98c048b9f39ac3328a00848304f4295863d05160d6c05f8240826b0f5c28886c50be62b6436a88210fd61e9453e8135190622542e78baf0782397a52bc66517f104861bf838f024123be87982991ac9048609090f30d9a1b4441087a50df62a542bf858711de2a0436d8a56952b2ccc69f8bef1bd6351a477cd2d18762f9c7068b2c90e73a7429cc0291e3218f2090c37f0241146636d8be90a3221ca090c3910241)) (q (ReplayFast.packedGroup 6 0x140c00b8bb3103200dc02a852a80a331541eb805106aa020c06380cd080e1f5472c40d387260e3c37d839107ae04d41d9813d03da3a744c5856100fa005c5d984910dd22164165862f01a644cc13a81d511ee44dc693427584960e4405288e7006e19ec13a434f88f20d3c7494135871e0e4c2f981351cf119f64de88fd0cf9220600b8bb290f335b4839487780aa020a435c05500fe395404147f785d6005c1eb886a841b10dc10640cf802e033c06887f690eb0f2c1e08ba490d72ecc487409181a2033c00b866301211fde33187f68123024c04883d713922ecc0d747f781220f5c4e488a913aa27345d987f690a734ec2c28ce090a33cf485584b321350cc662483bb17e50bbe17783309027204c619484b804200d4049852121f1211e35b86ef20be20e2409c3cb174d05be414871302dd202e409880a906b3b2c855846d2141208e59f82c88ee7433c3b948198426223a3f6c0171cf101f635f807c8b5f032c3f64459862a0f742d7854c84eb09d422c449b8936214a409c8511a56163c687480b90a234f2400cec1156a39e477d8e6c8fdb4694163426ba1964194862826b217d1f8623490b88fb3039c0a847d58db646da31cd0c30c723ba2365cbbf0d962eda3e6c5290139075e0eb81d90926458424b47c78a7e42723dacf5b0066128a3d6c56f1db91eae81f846d206511e648d816b08f11b863708e9e8f1b442c04e4789a05a3b3c0b48fba8ee732a463984ef19290d3e1a78e9e8edb0b943c646ed942a28442778a128dc33f442378fba8d331a6452184ed14391b2e2778bba8937126c06c45718b92204c36f85e8813315c404c469989d613c451246018c3e356423586008ccb46ac323c0cb234915ce50b8c7718fa325a2b8c5730ae119167a7846f1e85187e76e8ebf0c3e3ba231cc46d2195180686190bd0c3e41fa2ebc6351015011610c804513bd160e27684f1178d15c664e8caa8a6f13ac67543dd81ae0f7204cc099194d135636d8dba88931c2c3698d7887c310dc09d87bc86d3303c660857f1995008e0118a8706d216245458e5315250f0e05583bd8cb20ea62c38583197900661f8801919610da66158c1b181a394c61142cf8a260c34207857c853b20742038866848f18ac12342979c8a21ac72d4249852e0ef2123c32504ee39a41684029a28a452c4534017802e00a45e58029002e16145f641ff84620cea00bc029002e07fc53c81e912ae04dc00e91ad061a0664124824717562d344118bf2848f16145d28b4b10462f420ffc029002e29e42a9813709ae1abc0f487bd0842152471a4181824a380a014c0170aa61ac40c086d1103e437c01481ff198616140da8d4283ff33346748eb7196906060148c4300521122097c091011a0b3a07ac62b0122023474882cc8053005c2a9802880df46b403784370f6900a600b8391005102ae2c485810b0a2b0201ccf5901e900a601c81810052005c53486b10da220843d28137235a3dac795830c807300a40c0801702c61ac4368882110561d1c3d280ab0b0e00e2055c5d510e21ac436888210f222cbc0248335103e1e643d28e0d077645cc43b8367021e086c11e80ab025d060600b81ff16d200a400b818103fe091a0a7c3c3029e0d9a123c8710d621b444108791165e01240928335104e1c4439887a502c6171c2ad87bd1d9a10841238d331992267c46a84ed0e4e11c423b84c90f5a45ca123c6b10da220843c88b2f024a1ef421088710092209c38887310b0a335c4ac84f10e4e11c43368477099207cc71341ff8d621b4441087910a9214dc5348137048d06060ff86b10da220844458e6f14d2170c0c041ff805207fc14e83691c1a20621b4c6b10da2208436685c30a92108475985071ee10a7633482a7053a08c41b4429d8d620a721b4c62b076a1ac4368882b0e8e20843d2899c853b21c44cb88cd119638145cc42478d620a742a48e031ed507fe2ad80168363091443c40299cea005c2ad80290d621b3c09b81b118221b3460f891f235a209c38888210f4a160461a801d0f7a0c3421b8199006e0ce41d48291052a2c141da862d03fe091c1648c4505fe24ba0d8c13702c646b45d48e9907e600740d882498ae209220d8d1ad07e61ef4210830d03321ac436788210f4a1e4441386cd1bb2161434281b1137e2c02186c51322f612520d8c7110e620a9c0ff8c2709e211dc33686710c720c32014c6b10d9e20843f580170ab600a46088c3f21ea307a014c7890d62265c2a481b104621084014434183f22c1212dc13b02661c2a0ffc17d0f7e1f842188d8d04b624620c0c791066a414a00bc01706d2005c53c80170d9607b421086e10daa20843f5818083d33d5477540bb8c6a3bec6e28f1103d219b200bc01709aa07fc26a86b10d9e20843d280bb0dda02ec26a80170d621b3c415874710421e943c88b7b06821a1205dc4d50d621b3c41087a5017604f48b98e2703322a7a05dc0bb034a135400b86b10d9e20843c88b7b165e049435886cf10421e941f044d5802e310c224c58518490d067d98b3114da27ca00bc6cb002e0d0422483411ce912a6887877887ab1614676434187aa0d021f8c4f10bdd0eb61f88b9486831b2c00b8341075a11267368e8715050eb61a090db10421fac1d681ed084235cc52b8e871c390eb61d68e6f075a1ac4367881f10421fac0f684210242) (q (ReplayFast.packedGroup 6 0x3bc00c8109079a1b1c7ef85c90f0209dc7f28f0907121b7c67e84372292112406382ef193504c636d83f30a26219a093c84f0a3d0066093843109f60062093c01902121b340be86fb04de0424093825d1d320f0474d412780a2006409386cd01de04242b0801d0d9a05f44ab83e10e16144c36d86d5103e437c413871110421ff43c88d7908920ccc1a187bd024a1f1c1c3834d091a2abc6ec8b9d052e04c2093c6cd021200640be86fb024e09be31683b50bea13548c592690021049e36681090032154c32f86d1104e1ccc0be895704de330c0938e9912b63a6a137c01901de04dc8d6801d07c200dc369841901ae0a84137429785e20a5c0a6895b18250bc65a78b7a824f34c40938581190e33dc6948e531a59049e65b8ced19ca31c47298cde8047015c178401982121b3401186d5104e1c4400c8431024e3b0455a8e751cda20046e48635060e19b42da91911631049e01186d510421ff441387111d82049c55a40198212008c36a88270e221ccc293830304ae2ad4760801915050c0e36686d5103e437c41387110a5a095c55a8e751d8239b4400836915060fc41818ded09ce0c2c1e38def12aa318a293c0230daa209c38882571cda2ad40a68ec0804739b402881090a4e197c36788270e661efc01191470d9e20843d283c314d21bfc0cc91448047197c01188ae8a4f39b40778109228e1efc73a89571fb610dc364870b02ae0f0c4ec8d7082632b845be813116f113ee2f6895704b71a8412d852a889310dc217844887f70ebc1fd84db9b02231220cc553026e46b42d88be487230ffc1f780110be90da655a8ec11b8a39b2089c1130f7909be1378f5e84bb330c74d8de306d104261c180ef821207a402881090d9a03bc00b83af07560e44316831904ba0fcc1d98431059e1b540cc88210f4a181c14882c905fe1c9c2c186ca872304240f48051021203bc18c83e1002e0ebc36a88210f221e944538125102a06641c88585179626fc578439197da26fc57b4319969616145a641098722005c0848d6305221ac436888210f4a3c0a084c39101de007400b83b509aa38fc18c8109059e066435886d110421e946b182911e6d0e46077801707220ebc02886b11ed60cd436889631042330c09287910f4a0f544df819920523f947788e1506d10f5658b8eee872303bc358805107221ef4092896309b62dea1c8c0170db61ca41678431033213ec35886d110421e941ea8585072226fc92b8ce887ab1ac436888210f221a143d2881f07aa06d420c44fb96f61ac436888210f4a13ec2c289a715c113ee4d38ae289b71ac43688821103e1e9423c858515c237ac5c04479836a2e5222acae30b0a2b8220ccb37076210621eac6b10da2207c11d86b10da220843d2925707a910d65c0835b16dd106630382a90e4d0ece084825b1c010c6631685cd0e16029418c43ab8f7e05f207dc0fb05a10ea631682d0822725e4089423b97de06d46a340ef802e03bc3168ca304760c847ac8d630c1a0a3a077c017090a2ad400b83df00a20ecc0779135159e1b3a077c8270e220ea455980ef1572372431a89748753207c86f88210ffa1e443668a69075239b453c88011d82161c34283ab05522c621d9c01707be0b72093c1271a2d0ec664b84ed19a50e4e40983c9088a24221aec35d16310bc641182f101960a921c8caf124ae2c7a169c41105a508be353822f0aa90a6e22a898f05350dfe51c848f144d0b4e88382d283633a7409e8251086610ac0d8803686bb161c2c28a5c86b3016c101435790d60a3a1aac0c701050cfe66c85851a690c064ae8ffb0fba15e2138cd951b65094e29582cb0822174a0a3c6990dd901be100806e8273256c6a641318c764012028c37f00a101be0fb8a6080a304e40a3825300a2451c34d813100de367a09cc38f072601440a38253002e2ecc8a386a30c523a241eb82a304e2094c09c808d10f222a20a3c38f0726005c5d9805107220d5c0a38d4906aa0a44565916e828f0d5c1c78393002e2ecc0288391067e35045f889ab1a6a29144d786b706720c0459a8acb0522248c47c8dc10f4e1ea43a287a50c9619243ae8735107a1ec46ab836709f644bc1f281470ace37a2180c3390d6e37ac14a87a70f521d1447c8dc10eba1cd441e8305060219246ab836709f644bc0a385670e490cfe1c783930722005c19f4357871e0e4c00b8f5d188d0d5652a8c0b04021e8c86a433186620f04757433f9eba0cfc79a85850afe289c662820104390cfe2c28bce84eb043c293424b8b0a306a106d063186907d645f8e92819f1f4c38184db0832201a028c38f002e0e4c1eb8bb300a2033a037c253076218b40fa9191126e363421a86a10d2a080c332882280a3014412983cd071e0f5c1c98017176601bc067c2eb121d01be028825307260e3c3c085c91fca3d6437380cf041a10bc74b806e81233294639848f19110146028838f072609d412583b104e202444c64097a4fa025a13ac38f002e0e4c13a828b06ae0f5c5d9849114bd09d61c7839300a2033c29c8271871e0e4c3f641ed82d23eda09ac271051d034e6898a550296302a028c39300a20e3c3fb405181a60a2c14280510c7a07b474e877100aa3f8a028c3930722034c142805106b2158428885030a56015421c4051871e0e4c1c880d305160a141eb8c5500a20d74352833f0ac2) (ReplayFast.packedGroup 6 0x3e9c3a28689107a1f5a393c2b110ca1e0a1f3c7270b760f9a1cfc33707821acc32185c513863e9c41b87a5102e4514283839e900320dc0f583bc83af075c24c4251827a09423fbc2ff05221f4a164c805135a08c43d282c90f6244e23f6c51d02f91f9619c8deb07961e9c3f0c75d1aad05760288b7a82ab058c23387e102aa439c23088fd0066057437047e182c6057c7e147d38c563d223e7c64316f51eee5ad8b91060e2b8a3d5cb7f0b0a2e4a3d1c01f11a50bee86187e1219509a6134808d05f516b62b185ac86cb1adc1b28119225d1dce2a8869680c7018c1b5475f9346327a396c61110e11ca61e58fa68ddb0bac74146cb852a1cb445346b1849e03ba34bcc650b0a31e2308c23101dd0be62ae82f886ab2d2411b8aee85f31a5c89b85150a221a94350869d0ab23bd47d6861105f20d543e186630f9e0a0c63f43558422145c28986e718d9006e00d835480531d1c3a08745005119ee65683c1182d19ce87083ad07821d7c5ac461387822d521d5c61307561a043148e111ce119b63d58eb087570a1c1d546658b26368a1d5c613228e03bc6bf8e49075639e232fc6950d464792309c6291c662214770447f993e32b43218ca486b30b5c6fa402b8c961b1c015427980c20d6205ac33b128100ae32586cd04ee197c8e8861309ba00ac05a847f0a5604ec332827910ce461c1c183d88ccb09dc83e898088ff18c4325851307063a6c8828e98816b00ac32582770cbe184c291864b04ee197c8e884dd0706192c32f802f84ee474420680b516222ef4433402b8c9609dc32f861323a2137413c80510baa00bc063838307b22c44015847f08f634ba015c6a50a220e24015837a88ff0fcc23f852b0666049436a88211b3a22f232fc0510c961a8432f9109070619942958125113622f2332c5d51a5e156c04785291b69197e35088b70a5610842df88548cb322dc295464b8176005a317c2370c5d19261eb801088bb240422e462f80a22d42303c41b1c65173e89b87c28b0703fc0ea4539819648b229bcf6f1d5a059c7ce415588c6118406681548a4f42ec63d451f802a39e228dd03f208619ac80e441f8a36107c9a2854c8a3b10c412d85e8835b06b47f081ad16823d9227dc675058d02061758080879f0d141e74417900e06a423084170aed139e647825a84bf097c3f28e6489ab18ec6a94289907a0a22012c0251215126e19586f9232a1dea241c41b094511e609d8e8b0a55112e78b8d4088333c7c6a243f18ee6351429b8ca887c308ac41143d59e6a352210bc7bb042d0f3e28e89e6877b1e443d2823a847f08fc12689190ce902ee02880ba86d31be484342dd839e4734295423b914e411c4d640bb817608ec5c08bd10d6225c4674423b8b0a02ec6358bf30d6225c46a140bb85ba0a9c05d83bd047616141b443bd8d5625c21b4c3cf179502ee1ef82dd054e44d4413871104760da440f90df0b0a22e445d80bb16f50da61de82dd054e0da45be8bcd079f44d440f879910421e9435583cb12e20f521b4c58504770ef489a881f0f32437c413871110421e9416e82a707be0da411d83cf178e25544a980bb07c10f3e1de82dd06d208ec1e79135103e1e6441087a5054e2fb41f0c3cb07ab2a746dc80a6847744d440f8ccf04763d121b4c3bd226a207c86f88270e220b7415383df1722230c46380bb17222d3489a881f0f3220843d286ab07960ce41b443cfa26a209c38888210ffa1aac1e743198b0a2dca16ec31905ba3de485d8f0c85bb0b745ca431986323dac85d83d486330f8418c90bb226a207c2c283f0863344d440f81b506310fc60da8af087c344d440f83e1217606d457b43e1a26a207c23c831887a705dc1e981ce877b07fc37c832b077a1d2c31590870d060f1e91a8010877b0f841de86b118f625c41e343bd877a2d4a1f0c32b0d5644d440f879908320f846b783cb06720fc431883650d0209845314419a26a207c3cc86ab03fe318418f832b07c235bc1e583390c620d94130848307e335bc89a88210f4a1aac1f88edb12e22a7459d43f196f637ac57343e1a26a20843c8831924ba175418c8ca10b0a3b6c57843cda14217f482d43c7a1762d0a1ded0bb15f90da6491844b0ede0d920ffc05103fd0c0e3f391690fd107fe0ff8303002a08c41b488210fd60e1e67c8b7a86d3436c5a5435d85961f92181c589060607fe0ff8014860729cc3558015046244d487288210b861fac3c88b7b14fe178470f8421024a1ef472e418185aa0d9a00ac01501de39ba011c023040502ae13b85d2802b01440c080151cda44d4410882b14d239d43c887a50e8e0f040148825155900560288a69002a3b042a486ab1cd900562108e6d015600545a7418181de060473742f19042209c3fe87111aed0b7685d8b36830339b41b483df226a2084413881f0e22437c1ae82dd156a060415382f10b0e21f443d80bb1d8d0bc61538ab5226a207c86f88270e220f7c4a9895501763b020c0c2f10fd60e1c2c38303030229721c3c7eb163232f40c0cd23030236c21aec36907be0b741ae874b07790d761ae838314f10d76726835c86d30144534430b805e126a181c0ab0cb100b600f802c85e315fc51542ef80a219ca162c0670b9d01b616288e6805b00b4036429787da0b1a13ac4cb04e909be4768db084bb1a2c20d4109875e24b2077c0191eb2))))) (q (q (q (ReplayFast.packedGroup 6 0x1b8c0d28551050e0b3410f86fa862b08c41c1809d13120c541a0cc170cf62db464a82010f250c5636a913d069a2dbc309883285f7347436a88210f220d347b542b98cee13f207dc04f01f6020a157c0371ec60502155c3eb0cbd09be19286fa81c3497407042679c523daa128c157089108961378e4a83f7052c4c44185889a0b1a0bbc2870d01054e0288aae82070f9c562410180a206ca07bc5130f7a0fd42be40df908a07e440a406f80de275c4f481fb13dd01be037834114b1035645480d50556404480a85351f29030637a862b1c6101e62c281b2808f3a74128400f801e037c09290b9008e14b404884fd18ea19a4774846b218615140b98fd5020605a484b805100f207c438c8721237e47540a982250eed024685c804721960bec259846f1dd20a342a2853f0516425c7ea90cd050a415c03381e7097a41a415780c0801f14b485c80412196003c25990c318d216e429f90cc808342e42b085110a5a262429c84fd08463ba402080f709fe05cc8ad8869096e430c86387030572101404887c10e1a10a42ea864b030a1df41bb84f281ef42e4288852d01b603dc0808f53208614ac04281691faa15042a2831502ee43348618377215e131c15c906924361c7a0c2d0b90ac2144474186691312108c7748065030a040c07b8101212e3d4c821852b010a05a47ea85470a8a0c541b9836f0c0e430c857888b218d06164a185390ac214442968e8309fe05cc8ad8869096e430c8638703057202443e2864b22e20d7c645877d030a0dcc1bb85bf215e41a413383fc884731d4295441581320bac86190cb217212ec15c84050f821c34213800f0082105212cc2590382324a1cdc05107350f9e2cc8cf8875b0e5c1c2c38b07ad05162e4814485eb18a46fc886705e90c7e1008062801f11a4007411f823e0d1a0efc6ad0d7100c60ef88d0805b00c401641178dce045a01fc03f25490bbe30782ee824f222409340cf8db6033a0a7c6bd029d031e063831e86fb26841e08295236a16348ce8199070a15ea17ac6291bf210bc71642e792862d8c1c582e685e3184492e42e792ce0bc44bf83830d620b9c64b8c19162a0c1c1f342f1871605f412b42e781de08c488f42b1875e1f8a119cd8d02b60bd46ba40139f2e47742698012836705545c980e102121ac40c78b8a82ab0e5c070cb7b02aa2e445ca863503662e2c0708b7483df059c7e8415583de23240aa8b8b03c229a20aac1ef172605541588b8c83df29a45ba81090c560ed42de8ea2836705545c68f590211055608481b30be605545c98fc710561d1c40f90df172a2d6c15388c3118e0eb487091430c9a193c8bf8dfd24e506ce2f9815517263f1c40f90df172a44645ad4155871615642a88b67170611145a685f302aa15744fb41458d7e33f42f6410996f604245c98ae307160e5c1cc8b4d16b607c44328551170504260d98b8d0d5a2b8c0848b910da220843fe8884821329a40a286f9031e2e2c31481091d4d063e1c180ba828b2b8c36681b3171a1ab446486d110421fac0f08b8b028a2d9c6b58b74828b232436681e117162e3472b823301c6013435686d10a9e10842ad81f11706119c415874710521c4c5ad8b95118e2dd47b584230f7a0494339927322361934327830503de063c0a241e18c521fb20d9c1b303c22e2c158c02b14d106ce5c881e1171606cc5bd41e196f60ac45ca81e117223bec1c187ba85632e540f08b9115c62d345bd8e7f07961a220f0cdf916f62e543668b7514d210c40be8f6c83672dd40708635172903862e1837d16ce03845c981b30d5e153c5c141b38b861b44178854881c3170c1be9066809708dc2e18337052a49746f087c90f2a1e3c02582fd0e6a1c1c41782b10c46189c05380e1036612bc17384c503c248ca317d19f0f7914767d78ec302ce3dea0aac14b02a909660e0825889c740cc816846b1d6110b63178afa87d3156c2ac88430ab614741f4842d09c5166611880148a3b156c28e87bf0462370c02881f11c520494435451d8ab614743ce84e28a3b138c2ad851d00a200ac0f88585153a288228ec6d510421fac00a823119f222ea271c55b07d2290c2718a3d10be18a428e894a89c7156c2a78a2d0d5e1b3c41087eb14820fa45218cf90462138c4468a3e89c7156c46043e98ab622fc523855b117e29042a78a2d21ba207c86f88210ffa43c44418f110c6a28dc271858d0e0612342cc90e30c4228fc51e85bf086238bc45e83e923a123060288a9d03e122fe45f855b145122fe2ad86ab0b0a1b3c40f90df117e0b8c51148bf8a9e156c50c48bd8ab627fc51e80ef0462014443881f09177161451148b9809e061c46248af871e2dea454cf1b1e2a14d477b437f86fe294244ccb7b0c862e82449c3d70d2e204c41a488f8d66369235cc6b30d72344a446c02b0029222e26081da8313046c78081888c5f18bc5fb48859f262dea2a4c54916f5220e31a8dfa90f7015c08a81c3028121e62e485e9089e36ba435c6a10bca14aa433c47b1b5d07b676581ed204921968358c3d1be121561e28da48e530a5419c8728875306941d44825a0ca432c2fe90be8f0f42e47a984af218d076e11281db0f0d12762b1849c903301440a041a78ac6069a0c6c18d22a1085e19a8e25165d003e00780470966085a40ac14b14e91e0e2b18d868d130a541d1c6350746) (ReplayFast.packedGroup 6 0x1a6c364827f0c2d008e36d801f222a0a2c32d401f8aa6153c1c18023003215440d2802f003e144401386df103a14ac21c805b04ee2ef42c1851e804f144400f852b034a009c0d2801900da013c1fa8075012a1ba203ac0230032016c01785110dba207421c406d8a220064364813f05d24694165865080af1144295404d861a0f0a011c01f003200bc36485110046069428886df017e14ac02a80fa8047094c6bc401f803200bc36485110a5a007c36f862b1af2008c026822700ae174c71b841109fa0184142809c80c3105404c82eb218e42e425390ca80af09dc026c01f0c5600bc36f804d004613cc0ce91511af235fc14783170cc6034413e88b70785013600c802f003e1b7c6bc86c90aa218ac01180511fe204ec092835f0a2214b4175804d00da0a3c16380750326020c07e85290456003c71b82f301320284135837b0daa1a640a1816e809b0064017801f0dbe35e436485510c56008c0288ff10582013437f84fd037e0bac1468529013a0264007404d85d614b4241828d0a5213f404e841501321e1a011c0510a221b240178019003e1b7c6bc803b00da008a01dc0b7044e18242e940238a221b2401785510032007c36f862b1af202dc74685450f8e013427e8e2f06be0694153837b0046174411587a308be362c1638ad1035612dc14683fb01fe023400780990dc2191404087890075003e821800f1ea5008e01182af02660f0a026c13b0785008e1798296803f0694011801f00ad008e00c802f0d9214440268d7900c2008c11380aa811b3afc75d861f053502062379055207e41943b690ca8047008c364802f06f601346bc8061034a00642a885110dd202bc37d808d04560202046c2470ba50186017804d0046069436480350dd201841bd80af05e6020693b8a9680c3013401780231af215440d286e924fa023454b404d8046069407d852906be14b425084f9092e01340338061006a100c1019261018a124c6c2810f0e861c0410c821b094a49f427040618db6144403080812206496400840818db61b24288854d138244540089239012a13da030c4970db61b241af852d0be601842a6911500220dc491f84a5012a124c10c84f705ae09b2030c6db0d361b2429f910300220dc4922861a8047069404080610122007c011409181f602fa030c0810d9206942888061004502060ab8551027615040408091016a43a40d280f707061bea05ad237002102460d280fb005e1b2405f8482810304ec0ab8019005e1b2428886db190614642bb84951c6e360c115813e803306943168081049e04bc00c8157089217c200cc1a50c5a00bc0408d791ce6154c127812f0b9a1444742855101221dfc00c80b5086e112407d83cf03320e0c06c83b905e632cc4118d7501fe068427e83f11a4a041413881f105922832082cf731f3a3ab481a816706fd03660d2802f0c5a02046bc8e730aa6093c05a843701f6197c57640b5805e14440408e85049e00640d2862d025e15441d98e78812302040d2824f0aa214a46dd83831fb61bea02bc05704050236155826e81033d6434d862d011a004412791470ea60202046c6db0c5a36da030c01f07c100be2a8854f0aa60184092802f01220d141a1833d06661b240d2808d173604ec01b80d9016a032c13980830a060dbc17d8d710b1a14fc29c8314816b0244046806102760d0c1a281a5173600dc06c8113228202d405182cd0c5613f41458104816b023406c869f012200bc030813b034a2e6c1a180b5025a0d1401b830b02261a8c364836f06da0e0c28186fb0e6e115c20f40b586860d140d28b9b006e0c2c05a4113834a0afc18b832303a20c2c45240d980c2023409d8343068a02440d28b9b006e1b2428880f702260c8418b832306160362089c69f0226013c2d7808282270db414740f78c560c9406dc0fb15d90366046869f0122036437d90e906da01b206cc1a5016b46e40e8408d867a00bc08983c280c300bc6ff405f864a087c166402f870614a419e83450d3e02d4046844900c20c9402f8343006e10ac2a9804f109e024435183330d92144406d818b01ee049c13e80a3031216348ad80d9005e09cc147838b084208c40bb8631069e07c41a5878f21be1bcc52587c914a5036e04881a52372073c1e1406180be0d0c1a2884f0d461b2403080b50146017c1a18345011a00dc34f85530856069406d91230aa20c2c37d827300da1ba206dc0910a52375205ac1a500be024429481d506860d1442786a30d9201860c583c280bf02441a28343034a017c030843300b60c6c2a884fd03aa00540d183f1035a39ea048c09101b6016c05a40db8122154c2888e67016a01540c2838301fd02d604880210a2214ac09d8301078502461a1821307060ddc2a982110a9e18b40d291c10326154419e836d06de18ac8a091ef226e0d1401b833306be14b406c846501fe036c16382310a06198405a80910f8e027431c8529109e028413586d5028e208428e87910cd60d2c557409186660cf405a834518da14a404840b59286262405a83408123049413380911ea5099e19e826701410dde1c1869f06ee43a42a98210842706941c1821286ef1b8c1a181a507fe154c1bb8211040602a412c881a8427472c109437787fe1b8c34f86c9034a14442a9821106ee206c1438df3059a191c10a437787fe154c10881c70a9e)) (q (ReplayFast.packedGroup 6 0x25404e805d00a602ac048808501121e847948089010a216c8b28ef91e5e445404c8add0a6a017a048c05310b602140448d9900ba02441eb88a50d86120a048c053013a017404889b50afe2662055c05d1c1e17ec03e809d00ba014c04380851e163c3c78285510dd6017c4da858f1331027602e8053268a0256042808b1e99024604280891e663cbc3758f28811b24ac1e089ce80bf244c1e0898280bb1b6c5c7809480a7014c02f80c5171d014e02e805f011a02ac02980870112027405780911fda17ec7fb4091810e022c04484ef012102be05784ef078225ba057c087201102ae2668b9e813b1614486405d929e017202fc05f0dea025204dc745051102668b291150d8212ac2a64095812a0236043808b011224744d289a9011a26d204ac585010e022c044890d12ca02464b7895f011b1ce440187450f71017e0e081c3076a017c5c785f50dd20af42ac808d07ea14ac3de85150945023627e808b0112404c84085bb12aa26a4276893e81033c9c7a885fd1e8d01f6710912280bf022c04280890db6031403e8d9900be368203ec0c516be1b6c8d3807505e60a9400880d721f101d60629161011602246e68e3d09722ac4720406d9122019635b915480bf38848a6405d930e16044aa405b808201441c1805b02aa26d44788e7f19ba15442ae83cb0f4e25dc3f0885c80b70e0c3cb83370b0a15442ae896f10ae253429d88e480af161c2c2887c80a716144b24041935e16144b4403b849630b2018c0510a4e063c02880311db63762018c0511db63d040d9402f8b0e21ba00fc8a703650066002801e801f06942a9800f005e206c2a7838f00321b1400781a5005e074c05181cf0a2214ac23c8553000a06dc7ac83f50022213200cc00f034a00bc0e980a30a9e154c28884790a56018421081cf0aa200141678ed9003206dc1ff83910022421c02b885909fa0bac02d8769062607d431c883500be02ec690857f041d0066288802f0a56003c1678551000a0062017c529034a153c2a9800f0a2211e40208031027a04cc2a88005005e0f5c40883dd06d200ec28086e30c5a0c84630805d0d8a014c416812d068e089c147405d833602742a1901908bd00be29481a50a9e154c007851108f20104018813d02661544002802f06d200ec371862d09fa066c1908401038e318404e81850a86406402e4053800a1444362882d068e1a2c11584fa8077153c01883690a52003c14c84fd034a154c2888479008204f40998551000a318402986a30d2a1c2c0cd809d203200ec02e8e2a80a7001463085290aa2153c2f4819b0a9e00c41b48529001e0a6427e81a50aa6144423c8041027a04cc002809d0a86406401b805d044e38aa020c187010603c40e840318aa2003c2a9854f000a1444294839b0db61a4c14c88b9006211643da8010806313e424986db035610ec2a2853f222a195424b876b006205cc3ac859d020e026a007c551001d006600b8d1c801f154c002839b0082070c2a7832100a604f40df8133011e069400c84fb059a0b1c27e80350dbe09fc1458503023e14a41758553001e1e3404c40198aa600141cd8041038625441908053027a06fc099808f034a120420086e31946006433a827f0516140c2a78005068e0a940cd80cb01ae140489180cf0f99014e020862b0266019400280530aa61bd41cd4053a29a43a2020c02f008200cc02980658e96448a029c5110a56010421780210066153c017838f0aa6001403280530a9e01040d285530a2214ac0108061081a10bc01784210aa200148c981ab00b601b410581c106420b1c3068e2a80db13f40fa83df0cda0d3c0a390551dc63f44024837880c318fc04180f103a9014e288852b00821034217840f004200cc2a7802f071e10842a88553000a464c190806d00c2014c5028cbe80db154c032c07d229a2132030c4fd00b607d402f80bb04fe0adc86290bf1dc642547e890650116130401e80e702ce168c0f28a4b03ce20ca02fc4fd07e23b8c7e881671085016e4a1897f1d9a32b43af83f10612214a020c54f005e144429585510aa600141908041087205f412784fd0c5a464c0d283a901de03ec0e083f1108601361388536808300bc19085110a5602947338055030900be00280238aa2007e2a9839a80334a2c16840058a9e0e0c011801f003200bc364851100da007c013805b0d9200bc2a88019003e01840d28b9b047e0a2c1188d79016e16fc002809d12860ff44b3400580b61b2401785510032007c2a9802300c206940288b9b047e106c27e9087057219a46bc85bf016e1444295827f050e0a2c118835f0a5a0a9c0268081096e1344642837300be0aec43d808d000a01d4020400580ca244404882410c02076c002908d02a2424202fc01f034a13f4315805e812303940758ec28103016c00f81a509fa18ac27f80a300bd01d64a183fd08fd0186011801f003200bc364851100c201b601382d280c3016c0118553003e00bc36481a50a5a472c8e09137047e01b46ee80b700c101b620e884a80c30a2c3e1809d0cce05dc030405b8046154c00f8019005e1b2428880271af20b4c0288ff10a55013681c8eb1205a40cc3ec901c804f0a2c05f4023803e0934288802f00462074364801f0aa600640d284390a56009c02e881907063d8a013c511005e008c40e811502660132011c01f0046) (q (ReplayFast.packedGroup 6 0x41c1958384821f156411986291d12041c146831d07160bd413d832b07561c0c1c9810e822736f41a789d2821f10ec0878835064e42bc1e6880b2159043e2b990ac820f041c31486f50d0e11f433f9167021e37e46c4410f8aa20812083c5590c521bd46d79196820b0eac38140ff8f22497453440fd81a216c207dd25d0365027670c854b09960f1419a87470e821c541f183e50d0a445c07581dd013903ce359863b0b821cbc39987e706b2180a078c285028903967d98684817f09dc1c4811b138d01d636a88210f2201d405f80ef04621edc2e491ad18ad02fe36a88210f2203bc118807506960ccc21885710a2a145c4ab8acc80eb014405f853308aa172405f8dc3155e03bc03a843104621b5407283830b9246f429980ef0d8e22d45ab858914ce364c790907d022e2b32072cb7b104e1c444108751200a435c86880f70c620a445c084b11ab102fe02880bf155e0e0c36a88270e2203c407980f716aa03945ab40f7860e3bec5bd40f3886a2d82078cf5900a202fc55786d5104e1c445708adf01cb43bc46a40dd95d62b840a68ade81b3435c7e98b60817f03bc3638df919fa0a0405f836d1b2d033e17182df16e103164a18031162900fe0fe87d48007000c01f40c38006143a05cc003099102de0018e76816b000c50140b180061c92057c003058902ae00184be813b000c6c7409b800610fa04cc0030df9025600188308123000c061408d80061d22045c003244d02260018704810f000c8ae408580060c42040c00322bd01f66738295163901d62e48e2f1c7501b641086d480cb00142b0405f9f46440202ec09b014d016e58189ed1651015e11b88fb0d09014e0288f6a8097331c68f40418a7a0472017c6b712e50036001804a8013200451d400380061b5402888210f4a33743cb400380b6000c004802e800701042ae802f0006161c42e400380a2000c006802f03ee01040438085025606f43ad832f1092161c1c588f0806b44c4939402f8006015c443400d805e06ca004c5891219000e020805b0716014c004800d07ae1924043808b010a022400188ab120a0eec1d28ff51e761ea40e282fd0e6a0acc4e786f5114226e42ff89ca8007014c004800d07ae1924043808b010a02243dc83c10e8a3fd48378f3b107a070c0e08f7f2042000c85386f109ca1aa46b04003810e02243dc8745107a163400188f10afe0dac47581cb11d1000e04380890f721e9c3ae83c103561adc19c80b1000616dc0c0400d810e24c448e88dd0796495c3a2883d0afe44bc89389170b1a072c4894009810e00242c680350716003446e925724e24492006c051071600d4004858d010e022400680651161003602980090b1a00d41c5805d07ae00342218087010a02248aa83c11bc21acc35b8f05046208dc2d4829f0f0223d202ec087011201b201ac053001a002422189b5071622ac49880c5010e021404483d7120a0eec1d28f050f520a7c17e82b3139e1bd40e48fdd04020e64436400d8012110c0438089001a24c41c583d7120a0eec7f4400d8012110c006838b010e02241eb88dd07963fa2006c00908861634043808922aa0f0435986b70d6a3fa41eb83d905ee3f9c1b9800d1f2100260298087010a022401a805d0012390479781c500be24744da80990f721bd445087a9133e1cd42ff89a480bf022402e8009006a021479781c1202a3904029805f126201f4100907110da0e341eb405f8012022402e808700be1ad48aa838b011201d202fc05f0aa2244a03ac3d711ba0f2c838405f8012022404387b922aa1ea43d286b30e6a1ec403a85a88013014c004889f0b0a225a004c05f001216a40298087010a02241d387a905fa1cd40408099134a17fc15a8fd7133d020602f808701120e9c3d287b10b6e16141f2890c80eb022c04480750c4e18942df86311b3615442ac865280eb249c8b6897b0aae218a02fc05d006a014c2a8805f010226d42c789990db601f403a838b013901f60e2807c8103164c3758090801315440044075926202140448f330f423ca41dd838b120900262f9805d006a014c0428089035200240488081130601d456e8535088a3be44a4855f023501d64988089038a070403a807d011a1e842db9016811b0224807906d04021114436855f1291020604380890b261acc3fa891280fb021c0428089126222ac1dd808d120900262f981a900ba00d40298087010a022403e81c5038201d400480810dd6027449888ab011b0e0446d8cdd1bc21ea411b82fd13720acc783808c81030224839400980ba00d42f981a900fa070c02981fd001212ac295407d810a022456e85fd1e4601f48d98f2880fb0214044805f013a14d41c6811b1df1017601a8053010a356c06e80b90bf601f40d085751ac21b0436186bf02c206a42d4805d0102025404e8f250bfa3ce204ec6eb12620eec48240959e7e3d2c77e85351025017602982a1019607140e181c100120b7201ac053012a0a8415180d7006a017204cc087010a022404e4095810e02247f780950131027648e89b5113e26a43dc860b0565026604480871fe602644da86eb075a3fa204cc0870112216c02987170b6a3fb204ac08701123fbc02984d90c62216c04380890e2e3fb404885b91fb203cc8e38021093d0246043808b011224744da89a50f7224cc312405d8bce144c9b2405380a6) (ReplayFast.packedGroup 6 0x8c4130855119e615640a24073828e2f14031405b829e018c100805b009608dc04481471ea901c602d814f00e2018c100804b046e08b2038c14f00c60804025805300e20cd41e289b1088e1ebc2a890df192236fc08c4071829e051c031820100b6012c029813f17c618ec0384063828e2f7c025805b00c6014c68a80831a360c1c7288d1880c7016c0a7804b046e0d24029811f035603ec19b878f21be1e64383838b00e62f7a02dc05b023e003c029838b00c502ae100822c81130cd41e2879280c7018c6578063029e0804025859311c62f12031c1490096053c1ef80531a2a33c44c2814717be083419a814b1aae15641e883750f361e7c38a875d00ae08d411c859f0b421e44398883d0f662cbc70c83e507c604a405a8f7702d602ac044843d08e5016e02583df1652016c0a88063164105462a880528293053c0a3804b00a6052457a8b29066a0f1422381508293053c2ea814700a6020c025811f0c5a055419a83c5001e15640af805709fa05242238cae8293047c0078053029233c45fd814b1bae1b648744155828e07a20a8c5511641053e50d8585146d05260298d1b165208cc68a41478716014a0a1c2310fed04b64ab81e0824344d44158747103e437c41087a5228a384c88d8ddb24e644140f182e101d6132c80d40f3878203cc709405380a6171c02881210366014418c412180a6347436a88210fd6207c02586ab198604b409040539a3a012c0778231223e014a039c6b70796449403992570dde09d41b3413f97c2020c5f3412f81d6021a08fca7117110466679808319ed04560288b9881e71aac8708b4f223e1c3c320804905520b0a062c0eb03ba021a021d1830652010a053c0a70c8618cc6aa40a789aa3542039c6b507962c6a02bc143018a0e5c5698c5d018a2d8c0398057154201440aa8e09025d015e062855116c60314039805102aa0cd405381ab1276015c08c869701861e4407986851c8e250a061c3c50f361ec441b91171aae053c1f1854b1c320b94075859f018503ce5b180c500e601440aa80a703d61e443d28e4b16260ed408a40a780e62d8c1e28057018a0f943d887b30f221d740288155066a1a143bc9117046209840538551028a250a053c0c51c962c4c007855d03f61a5a039cb6302a2262410088e30b26029c34b405780ae01ca04dc5310135015e62e8057023d029e2a880c480af015c06280f3027e020c4a1855d13121dcc2e083cb066a1acc824871b02961e6c38a83750f221e947b8883d0b421a1442480a70a1a270c11a82e10c8605ea09fc0f3079625fc2fc88390eba03142a88697209204be2ae898881e7015c079897f025e0314359838b0aba0e5c0ad898917460f243188a3b13860fdc0f5883714ee0ed41de412f87b60312079c057025e03cc57f8a5b0232031409f82b081e70f0407982e6827f1b6c39e412f8c7619a42f98119025e095c1da86ed0dd104be12b80c50dee1b9456980098c761acc00440f38b8218ec4e184130cde052441b8839107603ac07985bb0fd61d9c3ba8dcb0f0a1cac25884f480af04bc02b82e7066e3572097c051025e25fc31d86b3018a051c2a88697027e40bc0d9413f906e1ff47c9813e828f0c1c894412f80ae0314028838b16920cdc062838b00a20e5c5d182a70106250c1aa8b4906961e3c86f85510d2e0dac5dd405780ae04bc4a18051018a0e5c8268b5480af014409789430b82015c3e7812f12860f143598e191b4a0c0c41b82a90f4a248a097c6b3018a020c4bf863b025e0c1c42a412f818a020c4bf812f0e2a20f42fc412f818a051c097815113121dcc19a835f0792355a0a8c55d0189051e0628051072e2d5209fc8af182904660288947025e2b4c37386df0232250c3718dbb028e1614589813f0dce1b7c08c8943018a3c1c4bf830705ce39442ef4147827e1b9c37186df0232250c6dd80c51e0e25fc6378b0f060e3944173413f8dce031436f811912863c1c4bf86e31b762c5465383071b8e0b9c08cc119027e2c540a18bc11c961e3c383812f183237c4653413f825e04fc606813f02322c3c11b822918dd00261e080092231050e1c580c4827f046409780c5071616142ae89890aa21a5c5898c11177608dc31b41198bbe317409f811918d21b9c06286df18b225fc2a8869705c6157441e89890e8e45b208cc13f0b0a1b9c06286df18b225fc2a886970aba262408c838b177504660a58118827f04bc5694119a00e04643bc412f872e031202fc05f036504b62e1896c818b03144a189670daa20843c882f1023f01444a340c592ce192c02885df04ae251c062897f00562a7403940c592ce1b5441087eb1ae610842e18051128e209c388881f0baa00c4062800509be1a5a062c0c516260b7c5874117a23607ac08ac3c10475044e14585ea821f07bc7714107875e136a07ec6d510421e442cc925c8107020c37a86290aa203f481d86190b1504161e690ae810715442ac8105020e0cac1c582ed0aba045431486f507160bd433e810f1d12041c18e827b065a0cac1198fcb0106044c193811702be27e414385f10a520d3a08eced51f8205a48184113820e0cb431486f51f96020c1c582f50cfa043c14385f10a52057c08989890d2e2d8c2b9814b1f810456083832b065a0bd42ae8114822f428c84f83cd1015045637a8629226e13fc727410f821e)))) (q (q (ReplayFast.packedGroup 6 0x1b3400c800f064a379475982cb024e16c406b82a50fa608c401880fa803301d400b86d510421ff43d2805300a200640158b7b15ca2d741be81148057006403a80170daa20ac3a3881f21be20843d2879111360494042819900be00ac6a989bf1671017e0298019189a26fc5834021800e01d4010805f0032014c02880a5189e028c55740a58daa209c388805700a600640528c21029a3132052c95b00a200640798b7a80bf1b54413871100ae014c00c8d5519b62ce41ad8c50804301d400b86d510421e4402980510032029419980210f7a04941a68aaf16f62d744ad811480430294351801700ea003c0538021014a1a8c00b800700be01d400780a704ee1b1c21c840d0c2d0086003805f001e008462b40a5802e01d4003805f00a6003c053801d07e6144c36d80cf059e02fc14e881d24ee17ec05284fa814f001c02b805300a2006417584170192029c8618445170a30bc684839f1a15032602980190191033e28980070d9a3aca064cd4b189604e46a74075802e00741f9800700a21b3435880ef03c208c412188610c5e014c36a88270e22015c0288aaf16f601d427680d901b9005e00386cd019205f400b40c98096005c35886d510421e442c082f100eb014c0288aaf16ae2b8407b8b80800f001c00c8e7300a61b5441087a50f2201d402883b51cd600c408b81b280eb014c00c8bb8800f014c36a881f21be20843d280070032014403a8c3f02120484735407580a600c200bc04b00a61b5440f90df10421e9400c80510b0230845bb812119b5001e4ab805100a6005c36a88270e2220843c8854f00ea03bc12a8243046210c436681e1000e038409283510b0a2abc5bd8c991bb2032457040538706318402f80510d9a014c07784310462090c12a854f167a1b3c7218821104e207c003812d0f221c4486f812506a2007c5578b7b019e31ea051c6d510421e444158747103e437c3d2802a80cb472c0f0403f819a00fa018c0190b0a39ac7a08c208057028c92e4019803200ac28981188057192c018802b002a038c39186cd07120192071c6d510421e44028801901c614ac0928585003d038e01580150daa20843f580190baa10846b980e30bb216fc081855b026e10e43b485851c7634e2081c42100621b34032842b0daa20843f580190bb216fc0718d730b0a330c0988d388057006411880510daa20843f585e1084214ac092861500f100660c78031003207fc00a86d50462208419d87eb0bb633e42df865d070e040c4b086c7067a19e412285208033192c01883b500561b5441087eb0f220064352833d025235cc210852b024a229c5ab895b170100660a386d5103e437c41087fd00621b3400c802b027e18d46e490e30b1a12343818567009504fe09f8c24828f051c01883b500a204a20a3c6d510421fac67c82310c7a2e0436a88210fd635cc21085c30daa208440f86cd006200640b886af197503f63de804a808f1964353402b808e00c407e800f028e00ac0088c2b1836308c89a881f21be307c2c9873f184900460088368828f011c0c78c2681fb051c07e8152828f005411886d510421fac67c8031008e30943a5805101fa29aa023c047028e03f4676802b153a338a0a3c04700a22e02023c3df226a207c86f88210fd61b340188019027e170c6b98cf9084208c400a80470d563d040b881b2827f32d41b58ccc82531b5441087a50f222dec612811719d101b62bb804a8063063c018806c824345146ed81990b1a15a4083410b8332041e24a804a80db01b48d440a383560f0488d8b4f1c2626b46ed927301d6042c3e58757252e4754404895b1dfd01b636a881f21be20843c8806d00a2041c78686ab07823d043eb81b3113a028c07d410796663d045a2406d80a201b40908585025101b6015806d0f221fac0188149020e108402587bd024a04f409f88a7028d05266b98ede828f00c45758f41021104fe01891a8825307fc00a82310daa20843c887eb0baa176c3f3868d06962de436389bb14d5048602886d510421e442cc80fa820f15fc77640a986be21d45f540a3846a0482042c2cf0f79020603388ff13a226ac827897c8023020436f83af06420b4404280a90db61a741f780111db214aa042c3af06421b7492c840081030e5414583df010212440088321091a195403586db054e13dc16c8361240a43e49a2859d096e13640bf80850cd6169a040c6db0dba1b7c15383af07be0fbc08383ed04fe0f4c0eb80a3057613dc0ba92472472488c13485a5010219a43418085098615aa040c17507be235c25b8080823f1ddc45381990f1e195c2bc4035806a451208cc581009502ee26e845c816b1af475a407395e62f52038cfb5204605a47644063866e4142006c00d0d95017e039805f04620144721405f80a202d40318b7b18f61b54413871100e2014402f8fd280c7018c396806300e6005c1d782311c5204942d591ad03d2007456640b580e201440398231155e43cc6af407381de018a038c01700c61b340be805100e239b4314877b0c6208242bf83ab0b1a067c0254071890a08c40d9911f10e22fca031c01700a702ec2e380bb00a6207c73580bb036a38d2029d1351d71012e029804b1d31014e1cb805280b710bc21b86d2809701447b5804b0aba014a025c07300b601c40a780630402012c02983350d6e0f140448a89088e) (ReplayFast.packedGroup 6 0x5540958147010a05cc44a40238056008c2a8854f027100ae2a9855100a2009c0198011004605542a78005005601862a88011004e0554002810301fe03dc19a805ba0a20052015c0c3005602fa019c0050aa20e6a015c167018606cc11280d8804700cc2a8854f000a144429c84fd004600ac063915b10d205ba011c005004501360d9816901b100ce82a85530aa2009c0aa854f000a054c026803300b6059c85a83131fa214a47c6810f02ca18fc81f404d8a9e1544002815307360e3c0138155009a42d40b380f5001f003c093405f82ce42d202dc0050aa2054c1cd838f004e055407a800f01c225e47c6404d8a52216421c8f8d00aa3b8c087816b02b240fa013c553004d00b680490c90ade4312013c511004e153c016852b0aa200141cd8437024e0ebc030402d8aa2153c013802d027213f47c6854f005a13f42a8813902a6043c2a8854f004e00b409c84fd000a15042a28f8d2326041c2ce839b07be43248048ee3217e15bc2d9818b218a40fc85a878307f20ffc8868dbb205100b62a8854f0349009e2a78551000a154c01385290c5237e424d839a804f15442a78529027213f4288802b026604f40268005051600b485a80271dc6062c4ab8347217e139c2a186a6809b154409385510aa6054c2a7800f009a05f409c813d024a05440d788a70f2a05342c2871101b2435c08a404d827604cc002839d0a5221fa015c551024d007600a80dd0056017c0a48728800b15441c18005003a04ec093401d800a007421b8dfe800b007436480050a22153c2a98137024e05f42958e6309fa04e402691370326167422483cf1ac235ec0d68038809b007409b854f024e05f409c84fd0aa6398c288852b02a6013402d859d04a209c202dc01d0a2214ac0be80610dce01ba026c01d0aa604dc0938e630a2214ac02d854f02fa04e427e81530d92381c22486a702ae178c037804c826f04dc0998126826f00742a7855300a205040be81250369048609b8120836b0054002855302a6153c00e80510d9214440d784fd0272255c042814d0b0a05cc08a80d9003e35842248795052a41e417e84b50565007602885510a9e00140aa801d024a154c0a98383035e059c2c280d91ba606ca0d7c0f701c603bc10087fb014905be042806c803b06bc2a885110a56108400e815502de06ca00ec551035e14442958421003a05540b7c237066e05ba0d7c551000a04a20d6c015027213f484490c5091e01f2049c09302e905ee07b80f5069505167c58f8f0ade3d9a095c5c101fe3a0407b411380820082070c0f702560382056cee50f5a3a9203fd03f20660624758406f886221dc066828b1e260a1407c80cb003610dc49c804f00fe10bc744914f0f0201bc01b82c71326198409981d5075e02b41c590ed055a283c839905b035e04143b740ad828e04e4412406f8a5210c443b80cd02261a5400d84371d121554789806f02f601b46d4812680df10c421b8939009e01bc2f288770196178c8a782c7019a3c4c34d86a101f201fc0288175028a0edc1cb80ac828b1ba436c80ac80df01bc36f811280df10c443b80f9009e044c3738f690862006c1458437050a24dc43b80cb054208bc02d81130dce01bc09340ad827206b42c080e080df24dc218887701960a840668f13086e24e4027807f072e15440a290ed0cc214a42d88061015a0ab4108806f141e146c5958a648357157403f41a582fa049a0d1c43109f904c609880750b1e028a0d0c01700d9015e23a8056833f11c402b419b88ee015a0c7c44100ad06362348056831711ac02b418988da015a0c2c46f00ad01de03b8056830313c402b417f888a015a0bdc563231905de2b19122809715ec02541758afa012a0b9c6db0095039e04181e08007039c0014109803a04220b8c33907960e8a0b7c7c9002905a611280be82cf109402b414389c6015a096c18d0a5504a606c858501fd047e3bb81b281eb03dc11b80fe818713ac02b40858ac604b2008c0110e9604a201cc1a10095004e00780110026017408b8011001e017401c8011001e01741da8151027e02062c0804b0102161405f4081910206ac19a80070b0a08740f583bd0185017644080a501ee038c07780f30206164c82e866502860172009c01302a100762c280f6802704fc3158013002a004404086b5076a058407a812d0db6144c00e839f0782051c08f86c71d5604943de808504f2066420391c50591058607781178b0a0452040c00f00cb03cc01cc585022d004e0098039076a0192003c00701010556003833e80fb001c03e4153800e210a0a8c0070f55053e003842c829b001c20c4149800e22620a3c00710a504fe00383d48273001c1f840d3800e034a050c007014104de00389948263001c754412d800e3472094c007158d049e0038e788243001c4b54119800e2f6a08bc0071a0504560038c468207001c5e740ff800e2c7207bc00716fd03ce0038cb881df001c61440e3800e3342070c007156d03760038b5081b3001c59a40cf800e2c2a064c007168d02fe0038bf0814f001c6b440a5800e33ba051c0071a2501d60038d4880bf001c5d04053800e301a018c007164d00ae0038ae8802b112c003c007002a08c436a882100a203fa010c579009500667fc90ad0ade42a200bc5130095001e0108075002e007428980070daa20843c8805300a2)) (q (ReplayFast.packedGroup 6 0x3ac3c88b2f221e02bc3b0878b0116081c18784e90a0900260048010809702b40c490bd218215bc800400d8ca6113c006804a8073204401c40c98ca6201c03640c3818602a605480c917a100fe2c7859b0061004600890b4800706ac001401d803a00fa054c01d0151039e00e83928107020c00140e3803a173a070c01d2381037e00e80de8183030400140dd803a096206dc8790005036600e889281af000c00e82f881a7007419840cf803a204a064c01d10e9031e5c78002817f007420540a782b6000a052c01d1211028e00e89f881430074507409f803a237a049c01d02f1023e00e9136810b1b5c00140818d7e000a03ec6f5000501e600e8c4c8077007401d4075803a0f5a037c01d189d019600e8a0680c70074505405f803a316a02ec01d160d016e00e8baa80a70074624404d80060a2c0784039803a0852019c00307160e6477387ef0225005606680d709a20052018c0030066020c69b8031000601440d98033006e3e94001801d148e001468280831a6e1bd4624835f044a052c59b816d0c562b54874833107ae057c6e840378aba000a019c051000600dc0198d370aba10840028f85003a000c5238d0518921e6c8358fa4806f00cc69b8d4709fa0ec402f8cd2806700cc21091911cda00cc2108d47006e26dc12d804d036500ce73681b31a8e26dc019825b006e00e4026cb370bda350c1188726807326dc2e54037803a31244db83070b962cda019c01d000639b46a38c49086e157401982ff060e2cdc1da862d049e036a019c003000a351c1d881a31a0a19c44078763018e34f435f8cfd05064252018c16719a500b62ac8002804b0e2c00140238372236200ec3970005005643481a080270014149845a80130024767818d1dad004685f818b1dc50036056809f030a00b2004c185031242c2003c0072276291a003c59b0b2228b2001c121000601f400386fb0012000c0428173006500260288007001203bc0048007022d00260938085001a000c00b8009002200e427387df010a00440cc8109002a004c0928074802703f40ea8f61002500560428003002200140df81c101fa10c48ec85608027001478985b1034100460428017000a014a006c231021204a4031813e8013023c0494003810a049c011800300de004c1da80170ab6001c0028873027a06c41a9890b01c1000e001813f00de0044002855b02a6002406c831f00610026001813f00220554028800d00f208dc0314003800e01bc09381210ab60ed4004814d006e007400187a11c2d000e09f80150c6a00441e081530006001c00290a3033a009410a8fb1203e059402d8f7c803b114c23d801c806f001c1cd400d80220f040aa800501e603dc07a8805001a066441c80368023001c0b04003800e008c0088349024e0014050806501de01740718103009a000a032c13f014201940938023076a001c00880050b0a020408a40a1824e008c0088349002610ec093802300de0fa40b183b5000e472c002800904ee1b1c71d8e170ee222dc3d0893480130044093800700460ed40b08147027e00240a640758eee0f0409f406f804600441a481270026000e00381270022055409c801500ca05840378075014e15fc001406f82721ad41e085d70299016e45b8e3a8047004419b815500b6008a031c229002900de35a86f10b1a166c0834023800e00440aa8005019e00c4064802301b1009e6d180350b1a166c0854023866e0d241b588370f2216140bd401180a20542001c3371322001400b8eb3084235cc3f487f10fe61fac383873b0e8e2034124819f033619c40c7856102c6000c1df81f307c9001e0428383002201440028017004e156c0a98007002a042419b8063024a14ac210843102aa1f240a782370062036482c80c8800f009c00b806f024a14ac2158421024e01440a88487075e16ac003853302aa0cdc3918015004600e401b87c904620c8409a406f80220e0c0288151002a018e19b8005029a04fc1a686350f1e018c86f80d280c7005c002802f0332014e0838fbf02e9009e1ca8052803b03f400b81730d8e01bc06e40118022001400a8383072a054c00e80a501e61f94081401d80a200740aa80150022018c03c401d800e00148e483950ac100460088128801b005c3aa4007804e004409480a102aa01440138011028e00542e28005027e0e0c3218007001a0072050c027108235f403ec0e7024d009e03e80270142051c00a85c500ea03641c18729017d01f60138015029a04fc2c2838300fa05c40814053800a1582013c05102a202841758395002a051c00280270b1a04c40d081a90706171400281310b1a068424686210e6a20ec3ff81070236077c19b874d014639841e5805301a702fc17181188147001405180d30a5e3f12013c13f0142051c00a85c51cb620dc41c87fd0eba188c1488d6302aa0e540a98015028e01940a68383004e23cc0814065800a019206ec01701b9038601c812281bb1f7401140c782fe067a037cac3008d01862bf80fc809b0014079899b07d100ce2fa8126805714ac02381331b9e0bbc54c40278c6612b440685ef09621f42011c1751ff60082007c3350d6e2a22002c551001e154c2a7802700a21544002802307360554030858502ce0132011c051004e154401181550a9e144427e813906ba097c29582230442049402f8551004e) (q (ReplayFast.packedGroup 6 0x440d38023017d004601b800b0a4a013c0e6400f8072013c79e8851215a40947db8f81007e010a005c005006e002c00780110146006c004852902be0d3a00dc0370016003c00880a3000a033c02880851fd600040c1828d009e006c142804d09e6185c3b8801d0d36011c096819d012e02fc06081f901aa0282008c5f3006e000403a8011051a013c14582850089007602a8877003a2132008c01100fd003e01b8085000a014403a8653078e068422e80cd02be003c010887703da001c8564021825a00e2007c037000a02140288653078e11740af80d1017606840058001019e028c2c780c3006e0214002903d1f9e08040b280df1f1a14a4015400b810a0014028800b035211841e39018801700dc0008075000a003c295800b00fe004407380a300423b4c0b58f82804316e4025816b1da9004685585b92159002e0028037000201d40c1828d001621da007c005006e000403a82930a52022c146812d00170a2c0278285019603348ac866300160414022400b819e029407380a3104a36b47e1814b0302164c604400181a600840028051001600ec04180011a0a003c0d94001800a002c648805100762f4c68281b31cfe33ec4598001111e270c51d8e0b00d620f4014801080430014005803b1a0a2f4c45980510366340401080910fae33fa013c4cf08b9007e002820521421864856803f0a6a00cc7db400b8202007c19b8075006e00b401886b50092009c005803f2159002e0168031069200dc03a810700660664043811f00f626b43d387450eba20f437786f10996002c0ee80b723ce27fc0b28fb68093016c032871b1aae041c551879a803f163419b801f00a6016c1ba814b006e019200fc58d069201d402e86b5004e1bc441b883d0f221d1c01480fb003e0f9402480eb05aa00dc3f78fb680bb00b401840578b0a02a2010c037000a3d5c516400f800a01f4007802d006e18ac05380c1064a18c401083c5066a38647cc8847012208c41308a2d06ae0a3c2bf848901f9008600284d6801f00dc0418005001e27f45e980730155003e01b8021010600141e28057145e33ec0488201225a42642a5800f0f61015e1e28037000a015c41b80910f22392c4f54057810200dc01085c3066a0f1435b802d000a17cc377854b013a18c42c686910a0e159403681730ca6373c27982850c0e0362010c083000a2f646848a3319fe0f14704820101222afc044912b046e05cc0638b24801f163435b87a5228a248c0cc85690c3a008428383a080170004012863b0016190c600400b80a2190c5bd8631014e020c01280010c862fd448a8af9046e241a000c0010c860572000c001001e17f400580630a0e17042f9800500761424285850d00ce10846e5805f0fe21fcc11c80990e761d0438c8b2f005a032402b805d0066377a033c509000a141c1af8ef10a561e3c149802d21be03247e183630a6244ba031c5c1066a1acc35d88170b2e1e3c3ed8421165e049400280fd017a00ea02fc5dd0d0901760cf88ad00ad002e0078069001600042e083350c9a18ec32786b3078a02bc3bc80ed018a1ec440b8531000a035a007c001066a193c02e83c5222e085c007879b0eba1e443d9868507c606ec008405d800200b42e083350c861acc002803b02fe18143fc8715016a00dc031400ba09a0006321800100f2000431d864300150006000833500be017488b405f878a0cd4326864f0d6617dc03387a70f4a0cbc3ae87b10ef20f94887805e80cf1acc327864d000201a42fb8067124601bc1548da680df16341e2833524ae3ecc0cc87b1102e4614283802080cf0cd41a5808907a241740cb878f03ba0c143838709022214c404a8201016215b492b405f878a0cd43d387450f4a0cbc3a6883d0f622cbc086854b07ca026c1f1405d8f361d743c887a50f660392000c6430c7618c4000800b00de029c02e400b8106017a000c3350c76193c35983c500ee019c000800b016620fc1e8875d047a1ecc3a78b6b07c501de318863b0c86037406d83c5066a193432786b3015e445c3bc85f704c617f407681e7018a1ec43d98791102e1d8c1a68685021a012411e87650a9e46fc0468099231201dc2048056818b0f9406283e281bb0cd4321864d0c76193c359863101ba038a076c8e3018a369a06ec083078a00dc05389f111460372071c037078a293c4e280dd815e355a06dcd110106029c59140d7a09a190c31d86311a22029c59240c583b204ba057c7150eba20f43d986f107ca03141f14091866a20dc41c883d0f221d743a3834d01da1de2045c48b0011012e74981891f0d011682d8f3d209601148454039a13642ac0c28eca801b00140ca802d01c6023c012808b007216c4006863f1e262164227852300da036401f817700964322006c195011e00940288081001a1f5422e8009030e03e406b812c801b065406e804f001a0022045c02d004a01442e48083032a0204047800501b61b7c22e8f88810f06cc069880480d7099416d8846802317040088235047203ac0458237066a1adc043806900d620fc3cf87330c09021e075801103ba0cd404380911bce1c742db88371072081c3c8875d0951022e0ee83350d6e132c2ca8e19106e20e43c888170eba2cbc3bc8165015e1d8480640118b820f1419a86b720ba152c1b283750d1e238c11a8237047220dc034826503b2) (ReplayFast.packedGroup 4 0x12800500ea0004001800d000e00dc04780e10b6200b42318009215a164c2c881070342064404980d88013000c0008037000a023c2d8800700a201d40048085215a163c0b9800e801300040018037000a023c2d881eb00762f7454281990afe041a001c02d0005001e02b800080070004004800700063e7c030400780160024002800100ea00442948007069e00cc773849d028a006405680cf02d6163c82040078012004400282050a52002c028803700ea028c0f8801f215a42848128f811d9600ec4fe8a35000e077401e80e9006a02e401740118016002401b808500ea004c05190ad000a001c0084013800a002400b800b006e02140008075040207e401d80150022004c2c78070802b005405f4017810a01440a18499004d005600280cf0016002404280010022163c2d28017013e005200bc051004d00560058005019e000404280090022163c2d280370026028c028811d01ce3fac00a8525069d0056295804702660d1a008c05102e60054007c1a104ba127a005c009000a1862004c037000a002c2d6903b002e002443b812c80130014042800b000216b40b98011006e1fbc81d8075001201fc294800f014616ec855401180a2406402c400f802e14ac43b834e801700dc03a800b0a4614940208517002e003c051834f009e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34447 : (runProg 6 (evenMask 217) (s34447,get4 s34447 0) p34447).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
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
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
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
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4077 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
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
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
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
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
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
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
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
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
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
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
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
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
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
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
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
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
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
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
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
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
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
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h29 h30 h46 h52 h64 h79 h84 h92 h93 h102 h106 h108 h112 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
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
  have good : Claims4 f s34447 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3806,(R (R Z7381 u52 52) u116 116),(R u1 Z3 1)⟩,⟨Z777,Z4807,Z777,Z777⟩,⟨Z1656,(R Z5503 u117 117),Z1656,Z1656⟩,⟨(R Z2634 u52 52),Z6316,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u84 Z183 84),Z4088,Z7673,(R u84 Z183 84)⟩,⟨(R u84 Z999 84),Z4963,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u108 Z1853 108),Z5681,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R Z2927 u116 116),Z6708,(R Z2927 u116 116),(R Z2927 u116 116)⟩⟩,⟨⟨(R u71 Z369 71),Z4362,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1184,(R Z5236 u102 102),Z1184,Z1184⟩,⟨(R Z2079 u102 102),(R Z5799 u112 112),(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨Z3319,Z6920,Z3319,Z3319⟩⟩,⟨⟨(R u92 Z580 92),(R Z4618 u127 127),(R u92 Z580 92),(R u92 Z580 92)⟩,⟨(R u92 Z1424 92),(R (R Z5372 u102 102) u127 127),(R u92 Z1424 92),(R u92 Z1424 92)⟩,⟨(R u62 (R u46 Z2356 46) 62),Z6004,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3528,(R (R Z7143 u52 52) u116 116),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3859,Z7455,(R u65 Z23 65)⟩,⟨(R u65 Z845 65),(R Z4854 u102 102),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1712,(R Z5602 u102 102),Z1712,Z1712⟩,⟨(R (R Z2740 u54 54) u61 61),Z6404,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z272,(R Z4228 u112 112),(R (R Z7780 u52 52) u116 116),Z272⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z4995 u112 112),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R (R Z1921 u102 102) u117 117),(R Z5701 u127 127),(R (R Z1921 u102 102) u117 117),(R (R Z1921 u102 102) u117 117)⟩,⟨(R u121 Z2961 121),Z6772,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4449,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u84 Z1219 84),Z5277,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u121 Z2128 121),Z5823,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3357,(R (R Z6957 u52 52) u116 116),Z3357,Z3357⟩⟩,⟨⟨Z632,(R Z4654 u112 112),Z632,Z632⟩,⟨(R u29 Z1464 29),(R Z5417 u127 127),(R u29 Z1464 29),(R u29 Z1464 29)⟩,⟨Z2420,Z6080,Z2420,Z2420⟩,⟨Z3579,(R (R Z7200 u52 52) u116 116),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3947 u112 112),(R (R Z7486 u52 52) u116 116),(R u1 Z39 1)⟩,⟨(R u84 Z892 84),(R (R Z4885 u112 112) u117 117),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1770,(R Z5633 u112 112),Z1770,Z1770⟩,⟨Z2834,Z6484,Z2834,Z2834⟩⟩,⟨⟨(R u7 Z314 7),Z4284,(R (R Z7830 u52 52) u116 116),(R u7 Z314 7)⟩,⟨Z1118,(R Z5029 u112 112),Z1118,Z1118⟩,⟨(R u7 Z1990 7),(R Z5727 u102 102),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z3047 121),Z6832,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z487,Z4494,Z487,Z487⟩,⟨(R u121 Z1271 121),(R Z5307 u117 117),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u108 Z2222 108),(R (R Z5848 u112 112) u117 117),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3422,Z7010,Z3422,Z3422⟩⟩,⟨⟨Z680,(R Z4706 u127 127),Z680,Z680⟩,⟨(R u29 Z1557 29),(R Z5453 u127 127),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u57 Z2509 57),Z6160,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3644,Z7275,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4030,(R (R Z7616 u52 52) u116 116),(R u65 Z71 65)⟩,⟨Z917,(R Z4930 u112 112),Z917,Z917⟩,⟨Z1815,(R Z5651 u127 127),Z1815,Z1815⟩,⟨(R Z2874 u117 117),Z6600,(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u7 Z337 7),Z4322,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1145 7),(R Z5197 u102 102),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2024,(R Z5745 u102 102),Z2024,Z2024⟩,⟨(R u126 Z3199 126),Z6875,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R Z545 u79 79),(R (R Z4540 u102 102) u117 117),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1355,(R Z5351 u127 127),Z1355,Z1355⟩,⟨(R (R u108 Z2293 108) u112 112),(R Z5868 u127 127),(R (R u108 Z2293 108) u112 112),(R (R u108 Z2293 108) u112 112)⟩,⟨Z3471,Z7059,Z3471,Z3471⟩⟩,⟨⟨(R u7 Z719 7),(R Z4744 u112 112),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1614,Z5482,Z1614,Z1614⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6240,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3754,Z7302,Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3824,(R (R Z7390 u52 52) u116 116),(R u1 Z7 1)⟩,⟨Z782,Z4833,Z782,Z782⟩,⟨(R u1 Z1668 1),(R Z5507 u127 127),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2655,Z6340,Z2655,Z2655⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4096 u112 112),(R (R Z7680 u52 52) u116 116),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1008 84),(R Z4980 u102 102),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u108 Z1862 108),Z5685,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u57 Z2939 57),(R (R Z6729 u52 52) u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4422,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1198,(R Z5243 u117 117),Z1198,Z1198⟩,⟨(R u57 Z2095 57),(R Z5803 u117 117),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3325,Z6927,Z3325,Z3325⟩⟩,⟨⟨(R u92 Z584 92),(R Z4624 u112 112),(R u92 Z584 92),(R u92 Z584 92)⟩,⟨(R u92 (R u84 Z1428 84) 92),(R Z5390 u112 112),(R u92 (R u84 Z1428 84) 92),(R u92 (R u84 Z1428 84) 92)⟩,⟨(R u62 (R u46 Z2368 46) 62),(R (R Z6024 u52 52) u116 116),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3546,Z7158,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3863,Z7462,(R u65 Z27 65)⟩,⟨(R u65 Z853 65),(R (R Z4858 u102 102) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1736 u42 42),(R Z5606 u102 102),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u126 Z2809 126),Z6424,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R Z295 u102 102),Z4248,(R (R Z7785 u52 52) u116 116),(R Z295 u102 102)⟩,⟨Z1077,(R Z5003 u102 102),Z1077,Z1077⟩,⟨(R u46 Z1926 46),Z5705,(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨Z3018,Z6786,Z3018,Z3018⟩⟩,⟨⟨Z443,(R Z4456 u117 117),Z443,Z443⟩,⟨Z1224,(R Z5285 u112 112),Z1224,Z1224⟩,⟨(R u108 (R u106 Z2177 106) 108),Z5829,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨Z3378,Z6973,Z3378,Z3378⟩⟩,⟨⟨(R (R Z651 u79 79) u93 93),(R Z4663 u112 112),(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨(R (R (R u29 Z1472 29) u30 30) u61 61),Z5435,(R (R (R u29 Z1472 29) u30 30) u61 61),(R (R (R u29 Z1472 29) u30 30) u61 61)⟩,⟨Z2438,Z6100,Z2438,Z2438⟩,⟨Z3594,(R (R Z7225 u52 52) u116 116),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3976,(R (R Z7520 u52 52) u116 116),(R u1 Z43 1)⟩,⟨Z899,Z4889,Z899,Z899⟩,⟨Z1782,(R (R Z5637 u112 112) u127 127),Z1782,Z1782⟩,⟨Z2839,Z6508,Z2839,Z2839⟩⟩,⟨⟨(R u71 Z319 71),(R Z4288 u112 112),(R (R Z7846 u52 52) u116 116),(R u71 Z319 71)⟩,⟨Z1124,(R Z5035 u127 127),Z1124,Z1124⟩,⟨(R u7 Z1996 7),(R (R Z5732 u102 102) u112 112),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z3060 121),Z6853,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z500,(R Z4511 u127 127),Z500,Z500⟩,⟨Z1288,Z5315,Z1288,Z1288⟩,⟨Z2232,(R (R Z5852 u112 112) u127 127),Z2232,Z2232⟩,⟨Z3428,(R (R Z7020 u52 52) u116 116),Z3428,Z3428⟩⟩,⟨⟨Z692,(R Z4716 u117 117),Z692,Z692⟩,⟨(R u29 Z1565 29),(R Z5458 u102 102),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u121 Z2535 121),Z6180,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3654,Z7280,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4042,(R (R Z7632 u52 52) u116 116),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z940 u20 20),(R Z4941 u102 102),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1819,(R (R Z5656 u102 102) u112 112),Z1819,Z1819⟩,⟨Z2878,Z6636,Z2878,Z2878⟩⟩,⟨⟨(R u7 Z341 7),Z4335,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1158 71),Z5206,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2038,(R (R (R Z5749 u102 102) u117 117) u127 127),Z2038,Z2038⟩,⟨(R u126 (R (R Z3210 u110 110) u122 122) 126),(R (R Z6883 u52 52) u116 116),(R u126 (R (R Z3210 u110 110) u122 122) 126),(R u126 (R (R Z3210 u110 110) u122 122) 126)⟩⟩,⟨⟨Z551,(R Z4547 u102 102),Z551,Z551⟩,⟨(R Z1365 u28 28),Z5357,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u46 Z2299 46),(R Z5872 u127 127),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3493,Z7070,Z3493,Z3493⟩⟩,⟨⟨(R u7 Z725 7),Z4771,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u92 Z1633 92),(R Z5487 u127 127),(R u92 Z1633 92),(R u92 Z1633 92)⟩,⟨(R (R Z2607 u116 116) u122 122),Z6260,(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,⟨Z3775,Z7334,Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3829,Z7427,(R u1 Z15 1)⟩,⟨(R (R Z807 u79 79) u112 112),(R Z4838 u102 102),(R (R Z807 u79 79) u112 112),(R (R Z807 u79 79) u112 112)⟩,⟨(R u65 Z1694 65),(R Z5591 u112 112),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2660 u116 116),Z6356,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4195,(R (R Z7716 u52 52) u116 116),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1023,Z4985,Z1023,Z1023⟩,⟨Z1885,(R (R Z5689 u112 112) u117 117),Z1885,Z1885⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6745,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u1 Z402 1),Z4434,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1206,Z5250,Z1206,Z1206⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z5811 u117 117),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨Z3335,Z6934,Z3335,Z3335⟩⟩,⟨⟨(R u92 Z589 92),(R Z4636 u117 117),(R u92 Z589 92),(R u92 Z589 92)⟩,⟨(R u92 (R u84 Z1434 84) 92),(R Z5400 u112 112),(R u92 (R u84 Z1434 84) 92),(R u92 (R u84 Z1434 84) 92)⟩,⟨Z2404,Z6040,Z2404,Z2404⟩,⟨Z3564,Z7176,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3875,Z7471,(R u65 Z31 65)⟩,⟨Z864,Z4871,Z864,Z864⟩,⟨(R u106 Z1752 106),(R Z5621 u117 117),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2825,(R (R Z6444 u52 52) u116 116),Z2825,Z2825⟩⟩,⟨⟨(R u7 Z302 7),Z4255,(R (R Z7801 u52 52) u116 116),(R u7 Z302 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5007 u102 102),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u46 Z1935 46),(R (R Z5718 u102 102) u112 112),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u57 Z3022 57),(R (R Z6791 u52 52) u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z472,(R Z4467 u127 127),Z472,Z472⟩,⟨Z1232,(R (R Z5294 u112 112) u117 117),Z1232,Z1232⟩,⟨Z2202,(R Z5836 u127 127),Z2202,Z2202⟩,⟨Z3385,(R (R Z6980 u52 52) u116 116),Z3385,Z3385⟩⟩,⟨⟨(R u46 Z656 46),(R Z4668 u112 112),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R u126 Z1544 126),(R Z5439 u117 117),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R (R (R Z2452 u79 79) u112 112) u127 127),Z6116,(R (R (R Z2452 u79 79) u112 112) u127 127),(R (R (R Z2452 u79 79) u112 112) u127 127)⟩,⟨Z3615,Z7258,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3998,Z7552,(R u65 Z63 65)⟩,⟨(R u84 Z904 84),(R Z4899 u117 117),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1791,(R Z5642 u127 127),Z1791,Z1791⟩,⟨Z2848,(R (R Z6528 u52 52) u116 116),Z2848,Z2848⟩⟩,⟨⟨(R u71 Z326 71),Z4294,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1128,(R Z5039 u112 112),Z1128,Z1128⟩,⟨(R u71 Z2012 71),(R (R Z5736 u102 102) u112 112),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z6863,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z514,(R Z4524 u102 102),Z514,Z514⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5325,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u108 (R u106 Z2271 106) 108),(R Z5857 u117 117),(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨Z3443,Z7035,Z3443,Z3443⟩⟩,⟨⟨(R Z702 u110 110),(R Z4729 u127 127),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1571,(R (R Z5463 u102 102) u127 127),Z1571,Z1571⟩,⟨(R u121 Z2548 121),Z6200,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3670,(R (R Z7285 u52 52) u116 116),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4060,Z7657,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z947 84),Z4950,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R (R Z1839 u44 44) u52 52),(R Z5660 u102 102),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z6656,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4343 u112 112),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1167 71),(R Z5211 u102 102),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2047,(R Z5789 u112 112),Z2047,Z2047⟩,⟨(R (R Z3234 u61 61) u64 64),Z6895,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R (R Z4552 u102 102) u127 127),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨(R u92 Z1372 92),(R Z5364 u102 102),(R u92 Z1372 92),(R u92 Z1372 92)⟩,⟨Z2334,Z5968,Z2334,Z2334⟩,⟨Z3503,Z7079,Z3503,Z3503⟩⟩,⟨⟨Z765,Z4778,Z765,Z765⟩,⟨(R u92 Z1639 92),(R Z5492 u112 112),(R u92 Z1639 92),(R u92 Z1639 92)⟩,⟨(R (R Z2612 u116 116) u122 122),Z6276,(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,⟨Z3782,(R (R Z7341 u52 52) u116 116),Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3837,Z7437,(R u65 Z19 65)⟩,⟨(R u1 Z814 1),(R Z4850 u102 102),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1701 65),(R Z5597 u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2664 u116 116),Z6384,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨Z268,Z4220,Z7769,Z268⟩,⟨(R u29 Z1041 29),Z4989,(R u29 Z1041 29),(R u29 Z1041 29)⟩,⟨Z1897,(R Z5697 u127 127),Z1897,Z1897⟩,⟨(R u121 Z2957 121),Z6758,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4440,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1210,(R (R Z5261 u102 102) u112 112),Z1210,Z1210⟩,⟨(R u121 Z2121 121),(R (R Z5819 u112 112) u117 117),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3351,Z6941,Z3351,Z3351⟩⟩,⟨⟨Z599,(R Z4647 u127 127),Z599,Z599⟩,⟨(R u92 (R u84 Z1440 84) 92),(R Z5407 u127 127),(R u92 (R u84 Z1440 84) 92),(R u92 (R u84 Z1440 84) 92)⟩,⟨Z2412,Z6056,Z2412,Z2412⟩,⟨Z3572,Z7195,Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z35,Z3883,(R (R Z7477 u52 52) u116 116),Z35⟩,⟨Z884,Z4881,Z884,Z884⟩,⟨(R Z1761 u102 102),(R Z5628 u117 117),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2829,Z6464,Z2829,Z2829⟩⟩,⟨⟨(R u7 Z306 7),(R Z4269 u102 102),(R (R Z7817 u52 52) u116 116),(R u7 Z306 7)⟩,⟨Z1105,(R (R Z5011 u102 102) u127 127),Z1105,Z1105⟩,⟨(R u7 Z1981 7),(R Z5723 u102 102),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3032 57),Z6815,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z483,Z4482,Z483,Z483⟩,⟨(R u57 (R u29 Z1248 29) 57),(R Z5302 u127 127),(R u57 (R u29 Z1248 29) 57),(R u57 (R u29 Z1248 29) 57)⟩,⟨(R Z2212 u44 44),(R (R Z5843 u112 112) u117 117),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3412,Z7002,Z3412,Z3412⟩⟩,⟨⟨Z663,(R Z4691 u127 127),Z663,Z663⟩,⟨Z1553,Z5445,Z1553,Z1553⟩,⟨Z2463,Z6136,Z2463,Z2463⟩,⟨Z3620,Z7265,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4014,Z7572,(R u65 Z67 65)⟩,⟨Z908,Z4924,Z908,Z908⟩,⟨Z1805,(R Z5646 u127 127),Z1805,Z1805⟩,⟨Z2857,Z6580,Z2857,Z2857⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R Z4310 u127 127),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R u7 Z1137 7),Z5048,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2019 71),(R Z5741 u102 102),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u108 (R u92 Z3116 92) 108),Z6869,(R u108 (R u92 Z3116 92) 108),(R u108 (R u92 Z3116 92) 108)⟩⟩,⟨⟨(R Z540 u79 79),(R Z4531 u102 102),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R u92 Z1326 92),Z5343,(R u92 Z1326 92),(R u92 Z1326 92)⟩,⟨(R u108 (R u106 Z2282 106) 108),(R Z5864 u117 117),(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,⟨Z3449,(R (R Z7051 u52 52) u116 116),Z3449,Z3449⟩⟩,⟨⟨(R u7 Z710 7),Z4735,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R (R Z1603 u79 79) u93 93) u127 127),(R Z5477 u117 117),(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6224,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3716,Z7295,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4074,Z7662,(R Z162 u20 20)⟩,⟨Z961,(R Z4955 u102 102),Z961,Z961⟩,⟨Z1845,(R Z5673 u112 112),Z1845,Z1845⟩,⟨Z2914,Z6680,Z2914,Z2914⟩⟩,⟨⟨(R u71 Z365 71),Z4350,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1174 71),(R Z5218 u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2054,(R Z5795 u127 127),Z2054,Z2054⟩,⟨(R u126 Z3305 126),Z6905,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u108 Z576 108),Z4603,(R u108 Z576 108),(R u108 Z576 108)⟩,⟨Z1384,(R Z5368 u102 102),Z1384,Z1384⟩,⟨(R Z2344 u110 110),Z5984,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3519,Z7112,Z3519,Z3519⟩⟩,⟨⟨Z771,Z4800,Z771,Z771⟩,⟨(R u92 Z1644 92),(R Z5498 u127 127),(R u92 Z1644 92),(R u92 Z1644 92)⟩,⟨Z2629,Z6296,Z2629,Z2629⟩,⟨Z3792,(R (R Z7368 u52 52) u116 116),Z3792,Z3792⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3809,Z7383,(R u1 Z4 1)⟩,⟨Z778,(R Z4812 u127 127),Z778,Z778⟩,⟨Z1659,(R Z5504 u117 117),Z1659,Z1659⟩,⟨(R Z2635 u52 52),Z6324,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨Z189,Z4092,Z7675,Z189⟩,⟨(R u92 (R u84 Z1001 84) 92),Z4964,(R u92 (R u84 Z1001 84) 92),(R u92 (R u84 Z1001 84) 92)⟩,⟨(R u108 Z1855 108),Z5682,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2928,(R (R Z6712 u52 52) u116 116),Z2928,Z2928⟩⟩,⟨⟨(R u71 Z370 71),(R Z4366 u127 127),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1191,Z5239,Z1191,Z1191⟩,⟨(R (R Z2080 u102 102) u112 112),(R Z5800 u112 112),(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,⟨Z3320,Z6921,Z3320,Z3320⟩⟩,⟨⟨(R u108 Z581 108),(R Z4619 u127 127),(R u108 Z581 108),(R u108 Z581 108)⟩,⟨(R u92 (R u84 Z1425 84) 92),(R Z5383 u112 112),(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,⟨(R u62 (R u46 Z2358 46) 62),Z6008,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3530,Z7153,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3860,Z7458,(R u65 Z24 65)⟩,⟨(R u65 Z847 65),(R (R Z4855 u102 102) u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1718,(R Z5603 u102 102),Z1718,Z1718⟩,⟨(R (R Z2741 u54 54) u61 61),Z6408,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z287,Z4229,Z7781,Z287⟩,⟨(R (R Z1074 u93 93) u117 117),Z4996,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R (R Z1922 u102 102) u117 117),(R Z5702 u117 117),(R (R Z1922 u102 102) u117 117),(R (R Z1922 u102 102) u117 117)⟩,⟨(R u121 Z2962 121),Z6773,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z436,Z4450,Z436,Z436⟩,⟨(R u84 Z1220 84),Z5279,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u108 (R u106 Z2164 106) 108),(R Z5824 u117 117),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨Z3372,Z6959,Z3372,Z3372⟩⟩,⟨⟨(R (R Z646 u79 79) u93 93),(R Z4655 u112 112),(R (R Z646 u79 79) u93 93),(R (R Z646 u79 79) u93 93)⟩,⟨(R (R (R u29 Z1469 29) u30 30) u61 61),Z5431,(R (R (R u29 Z1469 29) u30 30) u61 61),(R (R (R u29 Z1469 29) u30 30) u61 61)⟩,⟨Z2423,Z6084,Z2423,Z2423⟩,⟨Z3589,Z7209,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3967,(R (R Z7488 u52 52) u116 116),(R u1 Z40 1)⟩,⟨(R u84 Z894 84),(R Z4886 u112 112),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1771,(R (R Z5634 u112 112) u117 117),Z1771,Z1771⟩,⟨Z2836,(R (R Z6488 u52 52) u116 116),Z2836,Z2836⟩⟩,⟨⟨(R u7 Z316 7),(R Z4285 u112 112),(R (R Z7832 u52 52) u116 116),(R u7 Z316 7)⟩,⟨Z1119,Z5030,Z1119,Z1119⟩,⟨(R u7 Z1992 7),(R (R Z5728 u102 102) u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z3048 121),(R (R Z6837 u52 52) u116 116),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z493,(R Z4498 u117 117),Z493,Z493⟩,⟨(R u121 Z1276 121),(R (R Z5309 u117 117) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 Z2223 108),(R (R (R Z5849 u112 112) u117 117) u127 127),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3424,(R (R Z7014 u52 52) u116 116),Z3424,Z3424⟩⟩,⟨⟨Z683,(R Z4707 u127 127),Z683,Z683⟩,⟨Z1559,(R Z5455 u102 102),Z1559,Z1559⟩,⟨(R u57 Z2512 57),Z6168,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3645,(R (R Z7276 u52 52) u116 116),Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z88,(R Z4035 u117 117),(R (R Z7621 u52 52) u116 116),Z88⟩,⟨Z932,Z4932,Z932,Z932⟩,⟨Z1816,(R Z5652 u127 127),Z1816,Z1816⟩,⟨(R (R Z2875 u117 117) u127 127),Z6612,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4326 u102 102),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1146 7),(R Z5201 u112 112),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2030,(R (R Z5746 u102 102) u127 127),Z2030,Z2030⟩,⟨(R u126 Z3201 126),(R (R Z6876 u52 52) u116 116),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z546,(R Z4542 u102 102),Z546,Z546⟩,⟨Z1358,(R Z5352 u102 102),Z1358,Z1358⟩,⟨Z2295,(R Z5869 u117 117),Z2295,Z2295⟩,⟨Z3472,Z7062,Z3472,Z3472⟩⟩,⟨⟨(R u7 Z720 7),Z4746,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5483,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2592,Z6244,Z2592,Z2592⟩,⟨Z3756,(R (R Z7305 u52 52) u116 116),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3826,Z7405,(R u1 Z10 1)⟩,⟨Z798,(R Z4834 u117 117),Z798,Z798⟩,⟨(R u1 Z1672 1),(R Z5508 u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2656,(R (R Z6344 u52 52) u116 116),Z2656,Z2656⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4108 u117 117),(R (R Z7703 u52 52) u116 116),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u92 (R u84 Z1010 84) 92),Z4982,(R u92 (R u84 Z1010 84) 92),(R u92 (R u84 Z1010 84) 92)⟩,⟨(R Z1867 u116 116),(R Z5686 u127 127),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u57 Z2945 57),Z6741,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4426 u102 102),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1202,Z5245,Z1202,Z1202⟩,⟨(R u57 Z2097 57),(R Z5806 u127 127),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3326,Z6929,Z3326,Z3326⟩⟩,⟨⟨(R u92 Z586 92),Z4628,(R u92 Z586 92),(R u92 Z586 92)⟩,⟨(R u92 (R u84 Z1429 84) 92),(R Z5397 u112 112),(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,⟨(R u46 (R Z2370 u42 42) 46),Z6028,(R u46 (R Z2370 u42 42) 46),(R u46 (R Z2370 u42 42) 46)⟩,⟨Z3547,(R (R Z7161 u52 52) u116 116),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3864,Z7465,(R u65 Z28 65)⟩,⟨(R u65 Z854 65),Z4868,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u106 Z1740 106),(R (R Z5607 u102 102) u127 127),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R u126 Z2813 126),Z6428,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4251 u127 127),(R (R Z7789 u52 52) u116 116),(R Z296 u102 102)⟩,⟨Z1079,(R Z5004 u102 102),Z1079,Z1079⟩,⟨Z1928,(R Z5706 u127 127),Z1928,Z1928⟩,⟨(R u57 Z3019 57),Z6787,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z452,Z4459,Z452,Z452⟩,⟨(R u84 Z1226 84),Z5287,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),(R Z5831 u127 127),(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨Z3380,Z6975,Z3380,Z3380⟩⟩,⟨⟨Z652,(R Z4665 u112 112),Z652,Z652⟩,⟨(R u126 Z1539 126),(R Z5436 u112 112),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R (R Z2449 u79 79) u112 112),Z6104,(R (R Z2449 u79 79) u112 112),(R (R Z2449 u79 79) u112 112)⟩,⟨Z3596,Z7232,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3984,(R (R Z7537 u52 52) u116 116),(R u1 Z44 1)⟩,⟨(R u84 Z901 84),(R Z4893 u127 127),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1787,Z5638,Z1787,Z1787⟩,⟨Z2840,Z6512,Z2840,Z2840⟩⟩,⟨⟨(R u71 Z321 71),Z4289,(R (R Z7848 u52 52) u116 116),(R u71 Z321 71)⟩,⟨Z1125,(R Z5036 u112 112),Z1125,Z1125⟩,⟨(R u7 Z1997 7),(R (R Z5733 u102 102) u112 112),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z3069 u127 127),(R (R Z6854 u52 52) u116 116),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z503,(R Z4518 u102 102),Z503,Z503⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5316 u102 102),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2233,(R Z5853 u117 117),Z2233,Z2233⟩,⟨Z3433,Z7021,Z3433,Z3433⟩⟩,⟨⟨Z695,(R (R Z4719 u117 117) u127 127),Z695,Z695⟩,⟨(R u29 Z1566 29),(R (R Z5460 u102 102) u117 117),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u121 Z2541 121),Z6184,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3656,(R (R Z7281 u52 52) u116 116),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4046 u127 127),(R (R Z7641 u52 52) u116 116),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z942 u20 20),Z4944,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1822,(R Z5657 u102 102),Z1822,Z1822⟩,⟨Z2888,Z6644,Z2888,Z2888⟩⟩,⟨⟨(R u7 Z342 7),Z4339,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1161 71),(R Z5207 u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2041,(R Z5750 u102 102),Z2041,Z2041⟩,⟨Z3231,Z6885,Z3231,Z3231⟩⟩,⟨⟨Z557,(R Z4548 u102 102),Z557,Z557⟩,⟨(R u92 Z1368 92),Z5360,(R u92 Z1368 92),(R u92 Z1368 92)⟩,⟨(R u46 Z2304 46),Z5956,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3498,Z7073,Z3498,Z3498⟩⟩,⟨⟨Z758,Z4775,Z758,Z758⟩,⟨Z1634,(R Z5488 u112 112),Z1634,Z1634⟩,⟨(R (R Z2608 u116 116) u122 122),Z6264,(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,⟨Z3776,Z7337,Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3830,Z7428,(R u1 Z16 1)⟩,⟨(R (R Z808 u79 79) u112 112),(R Z4842 u112 112),(R (R Z808 u79 79) u112 112),(R (R Z808 u79 79) u112 112)⟩,⟨(R u65 Z1695 65),Z5593,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2661 u116 116),Z6360,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4196,(R (R Z7721 u52 52) u116 116),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u29 Z1025 29),Z4986,(R u29 Z1025 29),(R u29 Z1025 29)⟩,⟨Z1888,(R Z5690 u112 112),Z1888,Z1888⟩,⟨(R u121 Z2954 121),(R (R Z6746 u52 52) u116 116),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4435,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1207 u20 20),(R Z5251 u112 112),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z5816 u127 127),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨Z3337,Z6937,Z3337,Z3337⟩⟩,⟨⟨(R u108 Z590 108),Z4640,(R u108 Z590 108),(R u108 Z590 108)⟩,⟨(R u92 (R u84 Z1435 84) 92),(R Z5401 u112 112),(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,⟨Z2407,Z6044,Z2407,Z2407⟩,⟨Z3566,Z7182,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3880,(R (R Z7472 u52 52) u116 116),(R u65 Z32 65)⟩,⟨Z871,(R Z4872 u117 117),Z871,Z871⟩,⟨(R u106 Z1753 106),(R Z5624 u127 127),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2826,Z6448,Z2826,Z2826⟩⟩,⟨⟨(R u7 Z303 7),Z4256,(R (R Z7806 u52 52) u116 116),(R u7 Z303 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z5008 u102 102) u117 117),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1937,(R Z5720 u102 102),Z1937,Z1937⟩,⟨(R u57 Z3029 57),Z6800,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u106 Z473 106),(R Z4468 u127 127),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨Z1235,(R Z5295 u112 112),Z1235,Z1235⟩,⟨Z2204,(R Z5840 u112 112),Z2204,Z2204⟩,⟨Z3386,Z6981,Z3386,Z3386⟩⟩,⟨⟨Z657,(R (R Z4670 u112 112) u127 127),Z657,Z657⟩,⟨(R u126 Z1545 126),Z5441,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R (R Z2453 u79 79) u127 127),Z6120,(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,⟨Z3616,Z7259,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4002,(R (R Z7555 u52 52) u116 116),(R u65 Z64 65)⟩,⟨(R u84 Z905 84),(R (R Z4900 u117 117) u127 127),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1794,(R Z5643 u117 117),Z1794,Z1794⟩,⟨Z2849,Z6532,Z2849,Z2849⟩⟩,⟨⟨(R u71 Z328 71),(R Z4298 u117 117),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1129,(R Z5040 u112 112),Z1129,Z1129⟩,⟨(R u71 Z2013 71),(R (R (R Z5737 u102 102) u112 112) u127 127),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z6864,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z515,(R (R Z4525 u102 102) u112 112),Z515,Z515⟩,⟨(R u92 Z1316 92),(R Z5326 u127 127),(R u92 Z1316 92),(R u92 Z1316 92)⟩,⟨(R u108 (R u106 Z2272 106) 108),(R (R Z5859 u117 117) u127 127),(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨Z3445,(R (R Z7036 u52 52) u116 116),Z3445,Z3445⟩⟩,⟨⟨(R Z703 u110 110),(R Z4730 u127 127),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1584,(R Z5474 u112 112),Z1584,Z1584⟩,⟨(R Z2556 u117 117),Z6208,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3689,(R (R Z7290 u52 52) u116 116),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4062,(R (R Z7658 u52 52) u116 116),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z948 84),(R Z4951 u127 127),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z1840 u44 44),(R Z5661 u102 102),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨Z2907,Z6664,Z2907,Z2907⟩⟩,⟨⟨(R u71 Z362 71),(R Z4344 u112 112),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1169 71),Z5213,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2048,Z5790,Z2048,Z2048⟩,⟨(R (R Z3235 u61 61) u64 64),(R (R Z6899 u52 52) u116 116),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z573,Z4590,Z573,Z573⟩,⟨(R u92 Z1373 92),(R Z5365 u102 102),(R u92 Z1373 92),(R u92 Z1373 92)⟩,⟨Z2336,Z5972,Z2336,Z2336⟩,⟨Z3505,(R (R Z7080 u52 52) u116 116),Z3505,Z3505⟩⟩,⟨⟨Z768,(R Z4780 u117 117),Z768,Z768⟩,⟨Z1640,(R (R Z5493 u112 112) u127 127),Z1640,Z1640⟩,⟨Z2613,Z6284,Z2613,Z2613⟩,⟨Z3783,Z7342,Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3841,Z7441,(R u65 Z20 65)⟩,⟨(R u1 Z817 1),(R Z4851 u102 102),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1703 65),(R Z5599 u102 102),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2665,Z6392,Z2665,Z2665⟩⟩,⟨⟨Z269,Z4224,(R (R Z7774 u52 52) u116 116),Z269⟩,⟨Z1046,(R Z4990 u127 127),Z1046,Z1046⟩,⟨Z1908,(R Z5698 u117 117),Z1908,Z1908⟩,⟨(R u121 Z2958 121),Z6759,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4442 u112 112),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1212,(R Z5262 u102 102),Z1212,Z1212⟩,⟨(R u121 Z2123 121),(R Z5820 u112 112),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3352,Z6943,Z3352,Z3352⟩⟩,⟨⟨(R u29 Z609 29),(R Z4648 u127 127),(R u29 Z609 29),(R u29 Z609 29)⟩,⟨(R u92 Z1443 92),Z5409,(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨Z2413,Z6060,Z2413,Z2413⟩,⟨Z3574,Z7196,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3884,Z7478,(R u1 Z36 1)⟩,⟨(R Z885 u20 20),(R Z4882 u127 127),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1765,Z5629,Z1765,Z1765⟩,⟨Z2830,Z6468,Z2830,Z2830⟩⟩,⟨⟨(R u7 Z308 7),(R Z4271 u102 102),Z7818,(R u7 Z308 7)⟩,⟨Z1108,(R Z5022 u112 112),Z1108,Z1108⟩,⟨(R u7 Z1984 7),(R (R Z5724 u102 102) u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3033 57),(R (R Z6816 u52 52) u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u106 Z484 106),(R Z4485 u112 112),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R u57 (R u29 Z1254 29) 57),(R Z5303 u117 117),(R u57 (R u29 Z1254 29) 57),(R u57 (R u29 Z1254 29) 57)⟩,⟨(R Z2213 u44 44),(R Z5845 u112 112),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3413,Z7003,Z3413,Z3413⟩⟩,⟨⟨(R u46 Z665 46),(R Z4695 u117 117),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R u29 Z1554 29),(R Z5447 u112 112),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u46 Z2469 46),Z6144,(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3632,(R (R Z7270 u52 52) u116 116),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4022 u112 112),(R (R Z7603 u52 52) u116 116),(R u65 Z68 65)⟩,⟨Z909,Z4925,Z909,Z909⟩,⟨Z1808,(R Z5647 u117 117),Z1808,Z1808⟩,⟨Z2858,Z6584,Z2858,Z2858⟩⟩,⟨⟨Z334,(R Z4311 u127 127),Z334,Z334⟩,⟨(R u7 Z1139 7),(R Z5051 u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2021 71),(R (R Z5742 u102 102) u127 127),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6871,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R Z541 u79 79),(R Z4532 u102 102),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u92 Z1328 92),(R Z5345 u112 112),(R u92 Z1328 92),(R u92 Z1328 92)⟩,⟨(R u108 (R u106 Z2283 106) 108),(R (R Z5865 u117 117) u127 127),(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,⟨Z3454,Z7054,Z3454,Z3454⟩⟩,⟨⟨(R u7 Z713 7),Z4738,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1604 u79 79) u127 127),Z5479,(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R Z6228 u52 52) u116 116),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3718,Z7296,Z3718,Z3718⟩⟩⟩,⟨⟨⟨Z163,(R Z4077 u102 102),(R (R Z7665 u52 52) u116 116),Z163⟩,⟨Z969,(R Z4959 u112 112),Z969,Z969⟩,⟨(R u108 Z1846 108),Z5674,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2924,(R (R Z6684 u52 52) u116 116),Z2924,Z2924⟩⟩,⟨⟨(R u71 Z366 71),(R Z4356 u117 117),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1175 71),Z5220,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2055,(R Z5796 u112 112),Z2055,Z2055⟩,⟨(R (R Z3315 u112 112) u127 127),Z6911,(R (R Z3315 u112 112) u127 127),(R (R Z3315 u112 112) u127 127)⟩⟩,⟨⟨Z577,(R Z4607 u117 117),Z577,Z577⟩,⟨Z1393,(R (R Z5369 u102 102) u117 117),Z1393,Z1393⟩,⟨(R Z2345 u110 110),Z5988,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3521,(R (R Z7126 u52 52) u116 116),Z3521,Z3521⟩⟩,⟨⟨Z774,Z4801,Z774,Z774⟩,⟨(R u92 Z1649 92),(R Z5499 u117 117),(R u92 Z1649 92),(R u92 Z1649 92)⟩,⟨Z2631,Z6300,Z2631,Z2631⟩,⟨Z3801,Z7370,Z3801,Z3801⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3821,Z7385,(R u1 Z5 1)⟩,⟨Z779,Z4829,Z779,Z779⟩,⟨(R u1 Z1663 1),(R (R Z5505 u117 117) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2637 u52 52),Z6328,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4093 u112 112),(R (R Z7676 u52 52) u116 116),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u92 (R u84 Z1004 84) 92),(R Z4965 u127 127),(R u92 (R u84 Z1004 84) 92),(R u92 (R u84 Z1004 84) 92)⟩,⟨Z1857,(R Z5683 u117 117),Z1857,Z1857⟩,⟨(R Z2929 u116 116),Z6724,(R Z2929 u116 116),(R Z2929 u116 116)⟩⟩,⟨⟨Z386,(R Z4367 u127 127),Z386,Z386⟩,⟨Z1196,(R Z5240 u112 112),Z1196,Z1196⟩,⟨(R (R Z2082 u102 102) u112 112),(R (R Z5801 u112 112) u127 127),(R (R Z2082 u102 102) u112 112),(R (R Z2082 u102 102) u112 112)⟩,⟨Z3321,Z6923,Z3321,Z3321⟩⟩,⟨⟨(R u108 (R u92 Z582 92) 108),(R Z4621 u112 112),(R u108 (R u92 Z582 92) 108),(R u108 (R u92 Z582 92) 108)⟩,⟨(R u92 Z1426 92),Z5384,(R u92 Z1426 92),(R u92 Z1426 92)⟩,⟨(R u62 (R u46 Z2362 46) 62),Z6012,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3531,Z7155,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3861,(R (R Z7459 u52 52) u116 116),(R u65 Z25 65)⟩,⟨(R u65 Z849 65),(R Z4856 u102 102),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1724,(R (R Z5604 u102 102) u117 117),Z1724,Z1724⟩,⟨(R (R Z2743 u54 54) u61 61),Z6416,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z290,Z4236,Z7782,Z290⟩,⟨(R (R Z1075 u93 93) u117 117),Z4999,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R Z1923 u117 117),(R Z5703 u117 117),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u121 Z2963 121),(R (R Z6777 u52 52) u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z440,(R Z4454 u117 117),Z440,Z440⟩,⟨(R u84 Z1221 84),(R Z5281 u117 117),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u108 (R u106 Z2166 106) 108),(R Z5827 u127 127),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨Z3373,Z6962,Z3373,Z3373⟩⟩,⟨⟨(R (R Z649 u79 79) u93 93),(R (R Z4659 u112 112) u117 117),(R (R Z649 u79 79) u93 93),(R (R Z649 u79 79) u93 93)⟩,⟨(R (R (R u29 Z1470 29) u30 30) u61 61),(R Z5432 u102 102),(R (R (R u29 Z1470 29) u30 30) u61 61),(R (R (R u29 Z1470 29) u30 30) u61 61)⟩,⟨Z2425,Z6092,Z2425,Z2425⟩,⟨Z3591,(R (R Z7213 u52 52) u116 116),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3971 u127 127),Z7506,(R u1 Z41 1)⟩,⟨Z895,(R Z4887 u112 112),Z895,Z895⟩,⟨Z1773,(R Z5635 u112 112),Z1773,Z1773⟩,⟨Z2837,Z6492,Z2837,Z2837⟩⟩,⟨⟨(R u7 Z317 7),(R Z4286 u112 112),(R (R Z7835 u52 52) u116 116),(R u7 Z317 7)⟩,⟨Z1121,(R Z5032 u117 117),Z1121,Z1121⟩,⟨(R u7 Z1993 7),(R Z5730 u102 102),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3058 121),Z6849,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z497,Z4506,Z497,Z497⟩,⟨(R u121 Z1277 121),(R Z5311 u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 Z2224 108),(R Z5850 u112 112),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3425,Z7016,Z3425,Z3425⟩⟩,⟨⟨Z686,(R Z4709 u117 117),Z686,Z686⟩,⟨Z1560,(R Z5456 u102 102),Z1560,Z1560⟩,⟨(R u57 Z2518 57),Z6172,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3649,Z7277,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4036 u117 117),(R (R Z7625 u52 52) u116 116),(R u7 (R u1 Z89 1) 7)⟩,⟨Z935,Z4934,Z935,Z935⟩,⟨Z1817,(R Z5654 u102 102),Z1817,Z1817⟩,⟨(R Z2876 u127 127),Z6628,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4327 u102 102),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1148 7),Z5202,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2035,(R (R Z5747 u102 102) u117 117),Z2035,Z2035⟩,⟨(R u126 Z3203 126),(R (R Z6881 u52 52) u116 116),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z547,(R Z4543 u102 102),Z547,Z547⟩,⟨(R Z1363 u28 28),Z5355,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u46 Z2296 46),(R (R Z5870 u117 117) u127 127),(R u46 Z2296 46),(R u46 Z2296 46)⟩,⟨Z3488,Z7063,Z3488,Z3488⟩⟩,⟨⟨(R u7 Z722 7),(R Z4747 u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5484 u117 117),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2596,Z6248,Z2596,Z2596⟩,⟨Z3762,Z7314,Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3827,Z7420,(R u1 Z12 1)⟩,⟨(R Z805 u79 79),Z4836,(R Z805 u79 79),(R Z805 u79 79)⟩,⟨(R u65 Z1689 65),(R Z5587 u102 102),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2658,Z6348,Z2658,Z2658⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4114,(R (R Z7710 u52 52) u116 116),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u92 (R u84 Z1013 84) 92),Z4983,(R u92 (R u84 Z1013 84) 92),(R u92 (R u84 Z1013 84) 92)⟩,⟨Z1871,(R Z5687 u112 112),Z1871,Z1871⟩,⟨(R u57 Z2946 57),Z6742,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4427 u102 102),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1203 u20 20),(R Z5246 u127 127),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u57 Z2099 57),(R Z5807 u117 117),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3328,(R (R Z6930 u52 52) u116 116),Z3328,Z3328⟩⟩,⟨⟨(R u108 Z587 108),Z4630,(R u108 Z587 108),(R u108 Z587 108)⟩,⟨(R u92 Z1430 92),(R Z5398 u112 112),(R u92 Z1430 92),(R u92 Z1430 92)⟩,⟨Z2401,Z6032,Z2401,Z2401⟩,⟨Z3550,(R (R Z7165 u52 52) u116 116),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3866,(R (R Z7466 u52 52) u116 116),(R u65 Z29 65)⟩,⟨(R u65 Z856 65),(R Z4869 u112 112),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1741,(R Z5618 u112 112),Z1741,Z1741⟩,⟨(R u126 Z2816 126),Z6432,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R Z297 u102 102),(R Z4252 u127 127),(R (R Z7794 u52 52) u116 116),(R Z297 u102 102)⟩,⟨Z1082,(R (R Z5005 u102 102) u112 112),Z1082,Z1082⟩,⟨(R u46 Z1929 46),(R Z5707 u127 127),(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R u57 Z3020 57),Z6788,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z461,Z4462,Z461,Z461⟩,⟨(R u84 Z1227 84),Z5289,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2189,(R Z5832 u117 117),Z2189,Z2189⟩,⟨Z3382,Z6976,Z3382,Z3382⟩⟩,⟨⟨Z653,(R Z4666 u112 112),Z653,Z653⟩,⟨(R u126 Z1541 126),Z5437,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R (R Z2450 u79 79) u112 112) u127 127),Z6108,(R (R (R Z2450 u79 79) u112 112) u127 127),(R (R (R Z2450 u79 79) u112 112) u127 127)⟩,⟨Z3613,Z7235,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3986,Z7546,(R u1 Z45 1)⟩,⟨(R u84 Z902 84),(R Z4894 u117 117),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1788,(R Z5639 u117 117),Z1788,Z1788⟩,⟨Z2842,Z6516,Z2842,Z2842⟩⟩,⟨⟨(R u71 Z322 71),Z4291,(R (R Z7852 u52 52) u116 116),(R u71 Z322 71)⟩,⟨Z1126,(R Z5037 u112 112),Z1126,Z1126⟩,⟨(R u71 Z2007 71),(R (R (R Z5734 u102 102) u112 112) u117 117),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3071,Z6857,Z3071,Z3071⟩⟩,⟨⟨Z509,(R Z4519 u102 102),Z509,Z509⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5320 u112 112),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2241,Z5854,Z2241,Z2241⟩,⟨Z3437,(R (R Z7025 u52 52) u116 116),Z3437,Z3437⟩⟩,⟨⟨(R Z700 u110 110),Z4724,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u29 Z1568 29),(R Z5461 u102 102),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u121 Z2542 121),Z6188,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3658,Z7282,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4047 u127 127),Z7653,(R u71 (R u65 Z115 65) 71)⟩,⟨Z943,(R Z4945 u112 112),Z943,Z943⟩,⟨Z1825,(R Z5658 u102 102),Z1825,Z1825⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R Z6648 u52 52) u116 116),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z343 7),Z4340,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1163 71),Z5209,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2042,(R (R Z5751 u102 102) u127 127),Z2042,Z2042⟩,⟨(R (R Z3232 u61 61) u64 64),Z6889,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R (R Z4550 u102 102) u127 127),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R u92 Z1369 92),Z5361,(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨Z2308,Z5960,Z2308,Z2308⟩,⟨Z3500,Z7076,Z3500,Z3500⟩⟩,⟨⟨Z759,Z4776,Z759,Z759⟩,⟨(R u92 Z1637 92),(R (R Z5490 u112 112) u117 117),(R u92 Z1637 92),(R u92 Z1637 92)⟩,⟨(R (R Z2610 u116 116) u122 122),Z6268,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,⟨Z3778,Z7338,Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3833,Z7431,(R u1 Z17 1)⟩,⟨(R (R Z809 u79 79) u112 112),Z4846,(R (R Z809 u79 79) u112 112),(R (R Z809 u79 79) u112 112)⟩,⟨(R u65 Z1698 65),(R Z5594 u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2662 u116 116),Z6368,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨Z247,Z4204,(R (R Z7725 u52 52) u116 116),Z247⟩,⟨(R u29 Z1032 29),(R Z4987 u117 117),(R u29 Z1032 29),(R u29 Z1032 29)⟩,⟨Z1893,(R Z5691 u112 112),Z1893,Z1893⟩,⟨(R u121 Z2955 121),Z6752,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4437,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1208 u20 20),(R Z5257 u127 127),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z5817 u112 112),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3339,Z6939,Z3339,Z3339⟩⟩,⟨⟨(R u108 (R u92 Z591 92) 108),Z4644,(R u108 (R u92 Z591 92) 108),(R u108 (R u92 Z591 92) 108)⟩,⟨(R u92 (R u84 Z1437 84) 92),(R (R Z5402 u112 112) u127 127),(R u92 (R u84 Z1437 84) 92),(R u92 (R u84 Z1437 84) 92)⟩,⟨Z2409,Z6048,Z2409,Z2409⟩,⟨Z3568,Z7190,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3881,Z7474,(R u65 Z33 65)⟩,⟨Z873,(R Z4875 u127 127),Z873,Z873⟩,⟨Z1754,(R Z5625 u112 112),Z1754,Z1754⟩,⟨Z2827,Z6452,Z2827,Z2827⟩⟩,⟨⟨(R u7 Z304 7),Z4264,(R (R Z7810 u52 52) u116 116),(R u7 Z304 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5009 u102 102),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u46 Z1942 46),(R (R Z5721 u102 102) u117 117),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u57 Z3030 57),(R (R Z6804 u52 52) u116 116),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u106 Z476 106),(R Z4470 u102 102),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u57 Z1239 57),(R Z5296 u112 112),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2207,(R Z5841 u112 112),Z2207,Z2207⟩,⟨Z3388,Z6983,Z3388,Z3388⟩⟩,⟨⟨(R u46 Z659 46),(R (R Z4671 u112 112) u127 127),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨(R u126 Z1546 126),(R Z5442 u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u46 Z2456 46),Z6124,(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3617,Z7262,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4006 u102 102),(R (R Z7559 u52 52) u116 116),(R u65 Z65 65)⟩,⟨(R u84 Z906 84),(R Z4903 u127 127),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1797,Z5644,Z1797,Z1797⟩,⟨Z2850,Z6572,Z2850,Z2850⟩⟩,⟨⟨(R u71 Z329 71),(R Z4300 u117 117),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1132 7),(R (R Z5041 u112 112) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2016 71),(R (R Z5739 u102 102) u117 117),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),Z6866,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z519,(R (R Z4527 u102 102) u112 112),Z519,Z519⟩,⟨(R u92 Z1317 92),Z5340,(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨(R u108 Z2276 108),(R Z5861 u127 127),(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z3446,Z7047,Z3446,Z3446⟩⟩,⟨⟨(R Z704 u110 110),(R Z4732 u127 127),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R (R Z1600 u79 79) u93 93),Z5475,(R (R Z1600 u79 79) u93 93),(R (R Z1600 u79 79) u93 93)⟩,⟨Z2560,Z6212,Z2560,Z2560⟩,⟨Z3691,(R (R Z7292 u52 52) u116 116),Z3691,Z3691⟩⟩⟩,⟨⟨⟨Z141,Z4064,Z7659,Z141⟩,⟨(R u84 Z950 84),Z4953,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R (R Z1842 u44 44) u52 52),(R (R Z5662 u102 102) u127 127),(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨Z2908,(R (R Z6668 u52 52) u116 116),Z2908,Z2908⟩⟩,⟨⟨(R u71 Z363 71),Z4347,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1171 71),Z5214,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2052,Z5791,Z2052,Z2052⟩,⟨(R u126 Z3301 126),Z6901,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z574,(R Z4594 u112 112),Z574,Z574⟩,⟨(R u92 Z1374 92),(R (R Z5366 u102 102) u112 112),(R u92 Z1374 92),(R u92 Z1374 92)⟩,⟨Z2339,Z5976,Z2339,Z2339⟩,⟨Z3506,Z7089,Z3506,Z3506⟩⟩,⟨⟨Z769,(R Z4788 u102 102),Z769,Z769⟩,⟨Z1641,(R Z5495 u117 117),Z1641,Z1641⟩,⟨Z2625,(R (R Z6288 u52 52) u116 116),Z2625,Z2625⟩,⟨Z3787,Z7364,Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3854,(R (R Z7442 u52 52) u116 116),(R u65 Z21 65)⟩,⟨(R u1 Z823 1),(R (R Z4852 u102 102) u112 112),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1704 65),(R Z5600 u102 102),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2732,(R (R Z6396 u52 52) u116 116),Z2732,Z2732⟩⟩,⟨⟨Z270,(R Z4225 u112 112),Z7776,Z270⟩,⟨Z1050,(R Z4991 u102 102),Z1050,Z1050⟩,⟨(R Z1919 u102 102),Z5699,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u121 Z2959 121),Z6761,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4443 u112 112),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u84 Z1215 84),(R Z5266 u102 102),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u121 Z2125 121),(R Z5821 u112 112),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3353,(R (R Z6944 u52 52) u116 116),Z3353,Z3353⟩⟩,⟨⟨(R u29 Z615 29),(R Z4650 u112 112),(R u29 Z615 29),(R u29 Z615 29)⟩,⟨(R u29 Z1458 29),(R Z5411 u127 127),(R u29 Z1458 29),(R u29 Z1458 29)⟩,⟨Z2417,Z6068,Z2417,Z2417⟩,⟨Z3575,Z7197,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3886,Z7480,(R u1 Z37 1)⟩,⟨(R Z887 u20 20),(R Z4883 u112 112),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1767,(R Z5631 u127 127),Z1767,Z1767⟩,⟨Z2831,Z6472,Z2831,Z2831⟩⟩,⟨⟨(R u7 Z309 7),(R Z4272 u102 102),(R (R Z7821 u52 52) u116 116),(R u7 Z309 7)⟩,⟨Z1112,Z5024,Z1112,Z1112⟩,⟨(R u7 Z1986 7),(R (R Z5725 u102 102) u112 112),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3034 57),Z6823,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u106 Z485 106),(R Z4486 u112 112),(R u106 Z485 106),(R u106 Z485 106)⟩,⟨(R u121 Z1265 121),Z5304,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u108 Z2219 108),(R (R Z5846 u112 112) u127 127),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3415,(R (R Z7007 u52 52) u116 116),Z3415,Z3415⟩⟩,⟨⟨(R Z673 u30 30),Z4699,(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u29 Z1555 29),Z5448,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R Z2479 u44 44) u64 64),Z6148,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3633,Z7272,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4023 u112 112),Z7605,(R u65 Z69 65)⟩,⟨Z910,(R Z4926 u102 102),Z910,Z910⟩,⟨Z1813,(R Z5648 u117 117),Z1813,Z1813⟩,⟨(R (R Z2872 u117 117) u127 127),Z6592,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z335 7),Z4319,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1141 7),(R Z5056 u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2022 71),(R (R Z5743 u102 102) u117 117),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z3195 126),(R (R Z6872 u52 52) u116 116),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z543,(R Z4535 u102 102),Z543,Z543⟩,⟨(R Z1339 u122 122),Z5346,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R u108 (R u106 Z2284 106) 108),Z5866,(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨Z3469,Z7056,Z3469,Z3469⟩⟩,⟨⟨(R u7 Z714 7),(R Z4740 u102 102),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R (R Z1605 u79 79) u93 93) u127 127),(R Z5480 u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127)⟩,⟨(R (R Z2584 u52 52) u58 58),Z6232,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3742,Z7298,Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4079 u102 102),Z7667,(R Z164 u20 20)⟩,⟨(R u84 Z997 84),Z4960,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u108 Z1849 108),(R Z5679 u127 127),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R Z2925 u116 116),Z6688,(R Z2925 u116 116),(R Z2925 u116 116)⟩⟩,⟨⟨(R u71 Z367 71),Z4358,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1177,(R Z5221 u127 127),Z1177,Z1177⟩,⟨(R (R Z2077 u102 102) u112 112),(R Z5797 u112 112),(R (R Z2077 u102 102) u112 112),(R (R Z2077 u102 102) u112 112)⟩,⟨Z3317,Z6916,Z3317,Z3317⟩⟩,⟨⟨(R u92 Z578 92),Z4613,(R u92 Z578 92),(R u92 Z578 92)⟩,⟨(R u92 Z1421 92),(R Z5370 u102 102),(R u92 Z1421 92),(R u92 Z1421 92)⟩,⟨(R Z2346 u110 110),Z5996,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3522,Z7138,Z3522,Z3522⟩⟩,⟨⟨Z775,Z4804,Z775,Z775⟩,⟨(R u92 Z1650 92),Z5500,(R u92 Z1650 92),(R u92 Z1650 92)⟩,⟨Z2632,Z6304,Z2632,Z2632⟩,⟨Z3803,(R (R Z7375 u52 52) u116 116),Z3803,Z3803⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3823,(R (R Z7386 u52 52) u116 116),(R u1 Z6 1)⟩,⟨Z780,(R Z4831 u112 112),Z780,Z780⟩,⟨(R u1 Z1666 1),Z5506,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2651,Z6332,Z2651,Z2651⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4095 u112 112),Z7677,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u92 (R u84 Z1007 84) 92),Z4979,(R u92 (R u84 Z1007 84) 92),(R u92 (R u84 Z1007 84) 92)⟩,⟨(R u108 Z1859 108),Z5684,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R Z2930 u116 116),Z6725,(R Z2930 u116 116),(R Z2930 u116 116)⟩⟩,⟨⟨Z387,(R Z4368 u127 127),Z387,Z387⟩,⟨Z1197,Z5241,Z1197,Z1197⟩,⟨Z2083,Z5802,Z2083,Z2083⟩,⟨Z3322,Z6926,Z3322,Z3322⟩⟩,⟨⟨Z583,(R Z4623 u112 112),Z583,Z583⟩,⟨(R u92 Z1427 92),Z5385,(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨(R u62 (R u46 Z2364 46) 62),Z6020,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3545,(R (R Z7156 u52 52) u116 116),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3862,Z7461,(R u65 Z26 65)⟩,⟨(R u65 Z851 65),(R Z4857 u102 102),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1734 u42 42),(R Z5605 u102 102),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6420,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z294,(R Z4240 u117 117),Z7784,Z294⟩,⟨Z1076,(R Z5001 u127 127),Z1076,Z1076⟩,⟨Z1925,(R (R Z5704 u117 117) u127 127),Z1925,Z1925⟩,⟨(R (R u121 Z2964 121) u122 122),Z6781,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨Z441,(R Z4455 u117 117),Z441,Z441⟩,⟨Z1223,Z5283,Z1223,Z1223⟩,⟨(R u106 Z2171 106),(R Z5828 u117 117),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3375,Z6968,Z3375,Z3375⟩⟩,⟨⟨(R Z650 u93 93),(R (R Z4660 u112 112) u117 117),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R (R (R u29 Z1471 29) u30 30) u61 61),Z5434,(R (R (R u29 Z1471 29) u30 30) u61 61),(R (R (R u29 Z1471 29) u30 30) u61 61)⟩,⟨Z2427,(R (R Z6096 u52 52) u116 116),Z2427,Z2427⟩,⟨Z3593,Z7224,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3974,(R (R Z7510 u52 52) u116 116),(R u1 Z42 1)⟩,⟨Z897,(R (R Z4888 u112 112) u127 127),Z897,Z897⟩,⟨Z1779,(R Z5636 u112 112),Z1779,Z1779⟩,⟨Z2838,Z6500,Z2838,Z2838⟩⟩,⟨⟨(R u71 Z318 71),(R Z4287 u112 112),(R (R Z7842 u52 52) u116 116),(R u71 Z318 71)⟩,⟨Z1123,Z5034,Z1123,Z1123⟩,⟨(R u7 Z1995 7),(R (R Z5731 u102 102) u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z3059 121),Z6850,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z499,(R Z4510 u127 127),Z499,Z499⟩,⟨(R Z1282 u93 93),(R Z5312 u127 127),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u108 Z2225 108),(R (R Z5851 u112 112) u127 127),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3427,Z7019,Z3427,Z3427⟩⟩,⟨⟨Z689,(R Z4714 u117 117),Z689,Z689⟩,⟨Z1563,(R (R Z5457 u102 102) u112 112),Z1563,Z1563⟩,⟨(R u57 Z2524 57),Z6176,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3651,Z7278,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4038,(R (R Z7630 u52 52) u116 116),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z938 u20 20),Z4939,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1818,(R Z5655 u102 102),Z1818,Z1818⟩,⟨(R (R Z2877 u117 117) u127 127),Z6632,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z340 7),Z4334,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1149 7),Z5203,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2036,(R (R Z5748 u102 102) u117 117),Z2036,Z2036⟩,⟨(R u126 Z3208 126),Z6882,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z548,(R Z4546 u102 102),Z548,Z548⟩,⟨(R Z1364 u28 28),(R Z5356 u112 112),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u46 Z2297 46),(R (R Z5871 u117 117) u127 127),(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3491,(R (R Z7066 u52 52) u116 116),Z3491,Z3491⟩⟩,⟨⟨(R u7 Z723 7),Z4749,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5485,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2605,Z6252,Z2605,Z2605⟩,⟨Z3763,Z7320,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3828,Z7425,(R u1 Z13 1)⟩,⟨(R (R Z806 u79 79) u112 112),(R Z4837 u127 127),(R (R Z806 u79 79) u112 112),(R (R Z806 u79 79) u112 112)⟩,⟨(R u65 Z1692 65),Z5590,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2659,Z6352,Z2659,Z2659⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4116,Z7715,(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z4984 u112 112),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1879,(R Z5688 u112 112),Z1879,Z1879⟩,⟨(R u57 Z2947 57),Z6743,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4428 u102 102),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1205 u20 20),(R Z5247 u102 102),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u57 Z2100 57),(R Z5810 u127 127),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3333,Z6931,Z3333,Z3333⟩⟩,⟨⟨(R u108 (R u92 Z588 92) 108),(R Z4633 u117 117),(R u108 (R u92 Z588 92) 108),(R u108 (R u92 Z588 92) 108)⟩,⟨(R u92 (R u84 Z1431 84) 92),(R (R Z5399 u112 112) u117 117),(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,⟨Z2402,Z6036,Z2402,Z2402⟩,⟨Z3563,(R (R Z7170 u52 52) u116 116),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3868,Z7468,(R u65 Z30 65)⟩,⟨Z859,Z4870,Z859,Z859⟩,⟨(R u106 Z1746 106),Z5619,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R (R Z2821 u102 102) u117 117),Z6440,(R (R Z2821 u102 102) u117 117),(R (R Z2821 u102 102) u117 117)⟩⟩,⟨⟨(R Z298 u102 102),Z4254,(R (R Z7796 u52 52) u116 116),(R Z298 u102 102)⟩,⟨Z1088,(R Z5006 u102 102),Z1088,Z1088⟩,⟨Z1931,(R Z5717 u102 102),Z1931,Z1931⟩,⟨(R u57 Z3021 57),Z6790,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z462 u42 42),(R Z4466 u127 127),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1228,(R Z5292 u112 112),Z1228,Z1228⟩,⟨Z2200,(R (R Z5834 u117 117) u127 127),Z2200,Z2200⟩,⟨Z3384,Z6979,Z3384,Z3384⟩⟩,⟨⟨Z654,(R Z4667 u112 112),Z654,Z654⟩,⟨(R u126 Z1542 126),Z5438,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R (R Z2451 u79 79) u112 112) u127 127),Z6112,(R (R (R Z2451 u79 79) u112 112) u127 127),(R (R (R Z2451 u79 79) u112 112) u127 127)⟩,⟨Z3614,(R (R Z7246 u52 52) u116 116),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3990,Z7549,(R u65 Z62 65)⟩,⟨(R u84 Z903 84),(R Z4898 u117 117),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1790,Z5640,Z1790,Z1790⟩,⟨Z2843,Z6524,Z2843,Z2843⟩⟩,⟨⟨(R u71 Z325 71),Z4292,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1127,(R (R Z5038 u112 112) u117 117),Z1127,Z1127⟩,⟨(R u71 Z2010 71),(R (R Z5735 u102 102) u112 112),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R Z6861 u52 52) u116 116),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z512,(R Z4523 u102 102),Z512,Z512⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5323 u117 117),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u108 (R u106 Z2270 106) 108),(R Z5856 u127 127),(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,⟨Z3441,(R (R Z7029 u52 52) u116 116),Z3441,Z3441⟩⟩,⟨⟨(R Z701 u110 110),(R Z4727 u127 127),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R u29 Z1569 29),(R Z5462 u102 102),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u121 Z2547 121),Z6192,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3663,Z7284,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4059,Z7654,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z945 84),Z4947,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1831,(R (R Z5659 u102 102) u117 117),Z1831,Z1831⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6652,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4342 u112 112),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1165 71),Z5210,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2044,(R (R Z5752 u102 102) u127 127),Z2044,Z2044⟩,⟨(R (R Z3233 u61 61) u64 64),Z6892,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R (R Z4551 u102 102) u127 127),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨(R u92 Z1370 92),(R Z5362 u127 127),(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨Z2310,Z5964,Z2310,Z2310⟩,⟨Z3501,Z7077,Z3501,Z3501⟩⟩,⟨⟨Z764,(R Z4777 u112 112),Z764,Z764⟩,⟨(R u92 Z1638 92),(R Z5491 u112 112),(R u92 Z1638 92),(R u92 Z1638 92)⟩,⟨(R Z2611 u122 122),Z6272,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3780,Z7340,Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3835,Z7433,(R u1 Z18 1)⟩,⟨Z811,(R Z4848 u127 127),Z811,Z811⟩,⟨(R u65 Z1700 65),Z5596,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2663 u116 116),Z6380,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨Z267,(R Z4211 u102 102),(R (R Z7732 u52 52) u116 116),Z267⟩,⟨(R u29 Z1038 29),Z4988,(R u29 Z1038 29),(R u29 Z1038 29)⟩,⟨Z1895,(R (R Z5692 u112 112) u127 127),Z1895,Z1895⟩,⟨(R u121 Z2956 121),Z6757,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4439,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u84 Z1209 84),(R Z5260 u102 102),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z5818 u112 112),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3341,Z6940,Z3341,Z3341⟩⟩,⟨⟨(R u108 (R u92 Z592 92) 108),(R Z4646 u127 127),(R u108 (R u92 Z592 92) 108),(R u108 (R u92 Z592 92) 108)⟩,⟨(R u92 (R u84 Z1438 84) 92),Z5403,(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,⟨Z2411,Z6052,Z2411,Z2411⟩,⟨Z3570,Z7191,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3882,Z7476,(R u65 Z34 65)⟩,⟨Z882,(R Z4876 u112 112),Z882,Z882⟩,⟨(R u106 Z1758 106),Z5627,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2828,Z6460,Z2828,Z2828⟩⟩,⟨⟨(R u7 Z305 7),Z4266,(R (R Z7815 u52 52) u116 116),(R u7 Z305 7)⟩,⟨Z1103,(R Z5010 u102 102),Z1103,Z1103⟩,⟨Z1977,(R Z5722 u102 102),Z1977,Z1977⟩,⟨(R u57 Z3031 57),Z6811,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u106 Z479 106),Z4478,(R u106 Z479 106),(R u106 Z479 106)⟩,⟨(R u57 (R u29 Z1242 29) 57),(R (R Z5297 u112 112) u127 127),(R u57 (R u29 Z1242 29) 57),(R u57 (R u29 Z1242 29) 57)⟩,⟨(R Z2210 u44 44),(R (R Z5842 u112 112) u127 127),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3390,(R (R Z6990 u52 52) u116 116),Z3390,Z3390⟩⟩,⟨⟨(R u46 Z661 46),(R (R Z4672 u112 112) u127 127),(R u46 Z661 46),(R u46 Z661 46)⟩,⟨(R Z1547 u93 93),(R Z5443 u102 102),(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨(R u46 Z2458 46),Z6128,(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3619,(R (R Z7263 u52 52) u116 116),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4007 u102 102),(R (R Z7566 u52 52) u116 116),(R u65 Z66 65)⟩,⟨Z907,Z4922,Z907,Z907⟩,⟨Z1802,Z5645,Z1802,Z1802⟩,⟨Z2851,Z6576,Z2851,Z2851⟩⟩,⟨⟨(R u71 Z332 71),Z4306,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1135 7),Z5042,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2018 71),(R Z5740 u102 102),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u108 (R u92 Z3107 92) 108),(R (R Z6867 u52 52) u116 116),(R u108 (R u92 Z3107 92) 108),(R u108 (R u92 Z3107 92) 108)⟩⟩,⟨⟨Z535,(R (R Z4528 u102 102) u112 112),Z535,Z535⟩,⟨(R u92 Z1325 92),(R Z5341 u102 102),(R u92 Z1325 92),(R u92 Z1325 92)⟩,⟨(R u108 Z2278 108),(R Z5863 u117 117),(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨Z3447,Z7048,Z3447,Z3447⟩⟩,⟨⟨(R u7 Z707 7),Z4734,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),Z5476,(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨Z2570,Z6216,Z2570,Z2570⟩,⟨Z3696,Z7293,Z3696,Z3696⟩⟩⟩,⟨⟨⟨Z159,Z4072,Z7661,Z159⟩,⟨(R u84 Z952 84),Z4954,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R Z1844 u44 44) u52 52),Z5672,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨Z2912,Z6672,Z2912,Z2912⟩⟩,⟨⟨(R u71 Z364 71),Z4348,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1172 71),(R Z5215 u112 112),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2053,Z5793,Z2053,Z2053⟩,⟨(R u126 Z3303 126),Z6902,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u92 Z575 92),(R Z4595 u112 112),(R u92 Z575 92),(R u92 Z575 92)⟩,⟨(R u92 Z1375 92),(R Z5367 u102 102),(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨(R Z2342 u110 110),Z5980,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3517,Z7104,Z3517,Z3517⟩⟩,⟨⟨Z770,(R Z4792 u112 112),Z770,Z770⟩,⟨(R u92 Z1643 92),Z5497,(R u92 Z1643 92),(R u92 Z1643 92)⟩,⟨Z2626,Z6292,Z2626,Z2626⟩,⟨Z3789,Z7365,Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3858,Z7454,(R u65 Z22 65)⟩,⟨(R u65 Z843 65),(R Z4853 u102 102),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1706,(R (R Z5601 u102 102) u112 112),Z1706,Z1706⟩,⟨Z2735,Z6400,Z2735,Z2735⟩⟩,⟨⟨Z271,(R Z4227 u112 112),Z7779,Z271⟩,⟨(R Z1072 u117 117),Z4994,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R (R Z1920 u102 102) u117 117),Z5700,(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,⟨(R u121 Z2960 121),(R (R Z6762 u52 52) u116 116),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4444 u112 112),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1217,(R (R Z5267 u102 102) u127 127),Z1217,Z1217⟩,⟨(R u121 Z2126 121),(R (R Z5822 u112 112) u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3355,Z6953,Z3355,Z3355⟩⟩,⟨⟨Z621,(R Z4651 u112 112),Z621,Z621⟩,⟨(R u29 Z1461 29),(R (R Z5414 u117 117) u127 127),(R u29 Z1461 29),(R u29 Z1461 29)⟩,⟨Z2418,Z6076,Z2418,Z2418⟩,⟨Z3577,Z7199,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3931 u102 102),(R (R Z7481 u52 52) u116 116),(R u1 Z38 1)⟩,⟨(R u84 Z891 84),(R Z4884 u112 112),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1768,(R Z5632 u112 112),Z1768,Z1768⟩,⟨Z2833,Z6476,Z2833,Z2833⟩⟩,⟨⟨(R u7 Z311 7),Z4278,(R (R Z7825 u52 52) u116 116),(R u7 Z311 7)⟩,⟨Z1114,(R Z5025 u117 117),Z1114,Z1114⟩,⟨(R u7 Z1987 7),(R Z5726 u102 102),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z3046 121),(R (R Z6827 u52 52) u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u106 Z486 106),(R Z4487 u112 112),(R u106 Z486 106),(R u106 Z486 106)⟩,⟨(R u121 Z1270 121),(R Z5306 u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u108 Z2220 108),(R (R Z5847 u112 112) u117 117),(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3417,Z7008,Z3417,Z3417⟩⟩,⟨⟨Z679,Z4702,Z679,Z679⟩,⟨(R u29 Z1556 29),Z5451,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2507,Z6152,Z2507,Z2507⟩,⟨Z3642,Z7273,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4024 u112 112),Z7615,(R u65 Z70 65)⟩,⟨Z915,Z4928,Z915,Z915⟩,⟨Z1814,(R (R Z5649 u117 117) u127 127),Z1814,Z1814⟩,⟨(R (R Z2873 u117 117) u127 127),(R (R Z6596 u52 52) u116 116),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z336 7),Z4320,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1143 7),Z5196,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2023 71),(R Z5744 u102 102),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3197 126),Z6873,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R Z544 u79 79),(R (R Z4539 u102 102) u117 117),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1341,(R Z5348 u117 117),Z1341,Z1341⟩,⟨(R u108 Z2288 108),(R Z5867 u127 127),(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨Z3470,Z7057,Z3470,Z3470⟩⟩,⟨⟨(R u7 Z716 7),Z4742,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1606,(R Z5481 u112 112),Z1606,Z1606⟩,⟨(R (R Z2585 u54 54) u58 58),Z6236,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3752,Z7301,Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4086,(R (R Z7671 u52 52) u116 116),(R Z166 u20 20)⟩,⟨(R u92 (R u84 Z998 84) 92),(R Z4962 u117 117),(R u92 (R u84 Z998 84) 92),(R u92 (R u84 Z998 84) 92)⟩,⟨Z1851,(R Z5680 u112 112),Z1851,Z1851⟩,⟨(R Z2926 u116 116),(R (R Z6704 u52 52) u116 116),(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R u71 Z368 71),Z4361,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1182,Z5235,Z1182,Z1182⟩,⟨(R (R Z2078 u102 102) u112 112),(R (R Z5798 u112 112) u117 117),(R (R Z2078 u102 102) u112 112),(R (R Z2078 u102 102) u112 112)⟩,⟨Z3318,Z6917,Z3318,Z3318⟩⟩,⟨⟨(R u108 Z579 108),Z4614,(R u108 Z579 108),(R u108 Z579 108)⟩,⟨(R u92 (R u84 Z1422 84) 92),(R Z5371 u102 102),(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z6000,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3524,Z7139,Z3524,Z3524⟩⟩,⟨⟨Z776,(R Z4806 u112 112),Z776,Z776⟩,⟨(R u92 Z1651 92),(R Z5502 u127 127),(R u92 Z1651 92),(R u92 Z1651 92)⟩,⟨Z2633,Z6308,Z2633,Z2633⟩,⟨Z3805,Z7377,Z3805,Z3805⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34447 ok34447)
