import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s35788 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178833) (lf 999900282413105174) (lf 57349)) (node (lf 4362346521) (lf 1117009265149542484) (lf 4362346521) (lf 4362346521)) (node (lf 1613893) (lf 9150566944242804670516) (lf 1613893) (lf 1613893)) (node (lf 6778806307) (lf 1103489670777962516) (lf 6778806307) (lf 6778806307))) (node (node (lf 13490069641) (lf 3506559) (lf 7453223284083444187168) (lf 13490069641)) (node (lf 12416589991) (lf 810731500105793560) (lf 12416589991) (lf 12416589991)) (node (lf 936859236700815496) (lf 1117019159478976566) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1648378493358686254) (lf 2007144) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 5570207763) (lf 98965106720820) (lf 7010528451209908797478) (lf 5570207763)) (node (lf 11879702695) (lf 9150593950447406153752) (lf 11879702695) (lf 11879702695)) (node (lf 1728595) (lf 1144031961552699456) (lf 1728595) (lf 1728595)) (node (lf 136905708437688) (lf 8191291192222633558024) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 88520954929301) (lf 1035930178205564986) (lf 1071965575314260038) (lf 88520954929301)) (node (lf 1531963) (lf 9150566939844758159404) (lf 1531963) (lf 1531963)) (node (lf 999920078253801626) (lf 8486484176279750525014) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3293467) (lf 6125012668180596998164) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1597575) (lf 3490139) (lf 909809595080851478) (lf 1597575)) (node (lf 2886000675) (lf 1026940568519524363) (lf 2886000675) (lf 2886000675)) (node (lf 117111478853765) (lf 981886979388424246) (lf 117111478853765) (lf 117111478853765)) (node (lf 7047258181) (lf 1103503964831989786) (lf 7047258181) (lf 7047258181))) (node (node (lf 11611021453) (lf 837753102903230488) (lf 999900283084193824) (lf 11611021453)) (node (lf 10994520702001000833034) (lf 1035911484024471576) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 13624713357) (lf 8412616119798322495546) (lf 13624713357) (lf 13624713357)) (node (lf 15973613744) (lf 7231817306008113594376) (lf 15973613744) (lf 15973613744))) (node (node (lf 5704425491) (lf 1026919680415924276) (lf 7674755353052736733222) (lf 5704425491)) (node (lf 11879702701) (lf 9371756731943835041836) (lf 11879702701) (lf 11879702701)) (node (lf 14698569875) (lf 7896161336625625464904) (lf 14698569875) (lf 14698569875)) (node (lf 140204310388927) (lf 6125012663782550487052) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 3959676955) (lf 117657073008704) (lf 7674755366246876266558) (lf 3959676955)) (node (lf 855787295844155546) (lf 981883680853508148) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 69825498701903) (lf 9371954915616207143002) (lf 69825498701903) (lf 69825498701903)) (node (lf 3195179) (lf 91269397528596) (lf 3195179) (lf 3195179)))) (node (node (node (lf 4630814725) (lf 3506533) (lf 7010510430214329516058) (lf 4630814725)) (node (lf 55528894275619) (lf 1117015860944044043) (lf 55528894275619) (lf 55528894275619)) (node (lf 98530627489893313900199942) (lf 963880277192015926) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 56631493189671) (lf 1103503965637296166) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1695883) (lf 1026904284635267079) (lf 909815092638990368) (lf 1695883)) (node (lf 3020251173) (lf 1008889885857677336) (lf 3020251173) (lf 3020251173)) (node (lf 7449731147) (lf 9150566947541339553850) (lf 7449731147) (lf 7449731147)) (node (lf 1859795) (lf 7010510420318724866056) (lf 1859795) (lf 1859795))) (node (node (lf 954862087250813074) (lf 117656804573238) (lf 7674755355251759988778) (lf 954862087250813074)) (node (lf 12550824099) (lf 8043618180232095678508) (lf 12550824099) (lf 12550824099)) (node (lf 52232641372183) (lf 9371927884122838220872) (lf 52232641372183) (lf 52232641372183)) (node (lf 3449251) (lf 7305658327697637818380) (lf 3449251) (lf 3449251))) (node (node (lf 1812111373) (lf 136347495432203) (lf 999906876395864132) (lf 1812111373)) (node (lf 34638576148527) (lf 954862082686713908) (lf 34638576148527) (lf 34638576148527)) (node (lf 140202833862863) (lf 9372063008604333998182) (lf 140202833862863) (lf 140202833862863)) (node (lf 3408183) (lf 111060607123476) (lf 3408183) (lf 3408183)))) (node (node (node (lf 319495) (lf 3539315) (lf 7674728324857902694426) (lf 319495)) (node (lf 15369281669) (lf 1144050653854679160) (lf 15369281669) (lf 15369281669)) (node (lf 57729796874311) (lf 1026938369496236086) (lf 57729796874311) (lf 57729796874311)) (node (lf 57731273498697) (lf 16443179112) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 3288604689) (lf 954857684640038923) (lf 891813892295540772) (lf 3288604689)) (node (lf 846773498580123812) (lf 8412670144302153367576) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 53331750363153) (lf 1026930672914726976) (lf 53331750363153) (lf 53331750363153)) (node (lf 7986798679) (lf 7453340364479616499720) (lf 7986798679) (lf 7986798679))) (node (node (lf 118208171548823) (lf 139647305891894) (lf 122057602613296) (lf 118208171548823)) (node (lf 9002839869819446395028) (lf 8265042159511796252716) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1108007568553853078) (lf 9371909876321398472788) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3244303) (lf 7305793435686459179020) (lf 3244303) (lf 3244303))) (node (node (lf 6375596055) (lf 1035937874518523976) (lf 15972810856) (lf 6375596055)) (node (lf 1441187619047604256) (lf 7896161325630509187124) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 53332689952801) (lf 1103466580496564236) (lf 53332689952801) (lf 53332689952801)) (node (lf 3440961) (lf 720658410730946582) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 286731) (lf 3424597) (lf 8191210135125922136086) (lf 286731)) (node (lf 53330676293657) (lf 981902372551442443) (lf 53330676293657) (lf 53330676293657)) (node (lf 55531042021381) (lf 9150593965840568942644) (lf 55531042021381) (lf 55531042021381)) (node (lf 15369789635) (lf 1103472078725873686) (lf 15369789635) (lf 15369789635))) (node (node (lf 106507) (lf 123154362793995) (lf 7453232291282698944544) (lf 106507)) (node (lf 11879620745) (lf 8043591147639215128600) (lf 11879620745) (lf 11879620745)) (node (lf 1663051) (lf 954865381221597242) (lf 1663051) (lf 1663051)) (node (lf 1958095) (lf 76974940848136) (lf 1958095) (lf 1958095))) (node (node (lf 10134659219) (lf 900818886352863243) (lf 891813892429758502) (lf 10134659219)) (node (lf 12819226795) (lf 9371972893730832941080) (lf 12819226795) (lf 12819226795)) (node (lf 5839151171) (lf 1117012562409111616) (lf 5839151171) (lf 5839151171)) (node (lf 2007229) (lf 999873891047030792) (lf 2007229) (lf 2007229))) (node (node (lf 101715631349911) (lf 1116994971498381370) (lf 111063023288394) (lf 101715631349911)) (node (lf 1414164371814629402) (lf 9371954890327439704108) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 14832853205) (lf 8486511197877514797142) (lf 14832853205) (lf 14832853205)) (node (lf 3490077) (lf 84672327663636) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1335443) (lf 3277151) (lf 122055857782806) (lf 1335443)) (node (lf 11208532131) (lf 1117012562409111563) (lf 11208532131) (lf 11208532131)) (node (lf 15369543813) (lf 1116994970222805046) (lf 15369543813) (lf 15369543813)) (node (lf 13134550210374361710628) (lf 16442982432) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 139271) (lf 900803493189844999) (lf 104464342564896) (lf 139271)) (node (lf 102815948431523) (lf 7379535382582227583000) (lf 102815948431523) (lf 102815948431523)) (node (lf 120960239354052) (lf 8043735281518988918842) (lf 120960239354052) (lf 120960239354052)) (node (lf 974931) (lf 693629116385280008) (lf 974931) (lf 974931))) (node (node (lf 46732801155093) (lf 1116991671687872523) (lf 11140923430) (lf 46732801155093)) (node (lf 11879686289) (lf 954857684640120876) (lf 11879686289) (lf 11879686289)) (node (lf 1531270608053633044) (lf 9150539933640156676168) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 140204243140798) (lf 7453178237092054122508) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 85232590957989897410068490) (lf 123151745286151) (lf 8781560010671462629438) (lf 85232590957989897410068490)) (node (lf 12685107373) (lf 1116991671687888948) (lf 12685107373) (lf 12685107373)) (node (lf 69825364451407) (lf 9150621008329054142554) (lf 69825364451407) (lf 69825364451407)) (node (lf 3178801) (lf 96766955749396) (lf 3178801) (lf 3178801)))) (node (node (node (lf 11074084997) (lf 3457383) (lf 93468823470106) (lf 11074084997)) (node (lf 10773132750418740527108) (lf 1035953267681312868) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 118210990497987) (lf 1035937872303685686) (lf 118210990497987) (lf 118210990497987)) (node (lf 108203214782563847118798886) (lf 1103492970789290026) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1433759) (lf 1035911484024225803) (lf 10738270240) (lf 1433759)) (node (lf 3288702989) (lf 1143997876692058136) (lf 3288702989) (lf 3288702989)) (node (lf 14027448523) (lf 9150593969139103825978) (lf 14027448523) (lf 14027448523)) (node (lf 2040053) (lf 8781397851398063046664) (lf 2040053) (lf 2040053))) (node (node (lf 1237015) (lf 123151745204231) (lf 11409358890) (lf 1237015)) (node (lf 29140480991253) (lf 900814488306450476) (lf 29140480991253) (lf 29140480991253)) (node (lf 12618104422856248573974) (lf 9371954905720602493000) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3383707) (lf 7305676342096147333132) (lf 3383707) (lf 3383707))) (node (node (lf 156132798840844) (lf 139647305891904) (lf 13288407110) (lf 156132798840844)) (node (lf 96114251522628260181950494) (lf 1026919677798383668) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 122610245099679) (lf 1103472077786349576) (lf 122610245099679) (lf 122610245099679)) (node (lf 3359035) (lf 114359142055956) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1368199) (lf 3424633) (lf 108861986488346) (lf 1368199)) (node (lf 56628540137507) (lf 6862963498122637312024) (lf 56628540137507) (lf 56628540137507)) (node (lf 44535120437257) (lf 1008926169741606966) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040878283) (lf 134702925938750) (lf 16040878283) (lf 16040878283))) (node (node (lf 10805715085) (lf 1026915282369413164) (lf 104464611000356) (lf 10805715085)) (node (lf 846773498580074636) (lf 8043744270026546003992) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1712335) (lf 963886874261880896) (lf 1712335) (lf 1712335)) (node (lf 16712130791) (lf 107761266884616) (lf 16712130791) (lf 16712130791))) (node (node (lf 963853893275631750) (lf 900822189384204346) (lf 909831590682116158) (lf 963853893275631750)) (node (lf 34638307581975) (lf 9371846803936382615596) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232909840411) (lf 9371927890719907987540) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162391) (lf 108861046964236) (lf 3162391) (lf 3162391))) (node (node (lf 12819112095) (lf 1117002668079775816) (lf 12819112095) (lf 12819112095)) (node (lf 4765294659) (lf 8486457135990288580660) (lf 4765294659) (lf 4765294659)) (node (lf 1585320401457250336) (lf 1103475376589717516) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3195205) (lf 7010510428015306260502) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359063) (lf 882787997316579350) (lf 77978150488493595035746308)) (node (lf 88521290481808) (lf 1035945571099918422) (lf 88521290481808) (lf 88521290481808)) (node (lf 125907571876035) (lf 9371972909123995729972) (lf 125907571876035) (lf 125907571876035)) (node (lf 15504007331) (lf 1103490770423824406) (lf 15504007331) (lf 15504007331))) (node (node (lf 1155211) (lf 810731499300257799) (lf 93469226123296) (lf 1155211)) (node (lf 101166882275492) (lf 9150395792063801491480) (lf 101166882275492) (lf 101166882275492)) (node (lf 14698504387) (lf 1026922976333267002) (lf 14698504387) (lf 14698504387)) (node (lf 17114718383) (lf 666607518621007880) (lf 17114718383) (lf 17114718383))) (node (node (lf 10403111059) (lf 963869285364187188) (lf 1071957877524906022) (lf 10403111059)) (node (lf 16040583343) (lf 810742495222071340) (lf 16040583343) (lf 16040583343)) (node (lf 14430150867) (lf 1117015860944044096) (lf 14430150867) (lf 14430150867)) (node (lf 69826975227999) (lf 7305577262904345001996) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 101715094446217) (lf 1144016569262653498) (lf 1507432) (lf 101715094446217)) (node (lf 103916399648939) (lf 9150620983040286703660) (lf 103916399648939) (lf 103916399648939)) (node (lf 1810645) (lf 9150611998930776129622) (lf 1810645) (lf 1810645)) (node (lf 3195173) (lf 7305631310497920057364) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1089541) (lf 3408225) (lf 828750302701420570) (lf 1089541)) (node (lf 11476983971) (lf 1026943867054456839) (lf 11476983971) (lf 11476983971)) (node (lf 47833655337027) (lf 117653516058678) (lf 47833655337027) (lf 47833655337027)) (node (lf 1099004218327990436) (lf 1103478676735262756) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 81605370723245044590002182) (lf 954846692946640920) (lf 107762877497376) (lf 81605370723245044590002182)) (node (lf 12550791339) (lf 8412553050711841521688) (lf 12550791339) (lf 12550791339)) (node (lf 120960239304844) (lf 9371900854828492554298) (lf 120960239304844) (lf 120960239304844)) (node (lf 1666396739890462770) (lf 7453205256490795139080) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 117108257235091) (lf 1144013270727770164) (lf 7453277332776530870314) (lf 117108257235091)) (node (lf 3959857203) (lf 1026915279751790636) (lf 3959857203) (lf 3959857203)) (node (lf 1098999269653364932) (lf 8412679177889687191624) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3187075) (lf 7305631306099873546252) (lf 3187075) (lf 3187075))) (node (node (lf 120409073868947) (lf 125353386082368) (lf 12751536190) (lf 120409073868947)) (node (lf 35738356244535) (lf 7822257255745224917044) (lf 35738356244535) (lf 35738356244535)) (node (lf 105784551419033653416149022) (lf 9150612004428334268512) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3309873) (lf 7453340371076686266388) (lf 3309873) (lf 3309873)))) (node (node (node (lf 13221601413) (lf 3285391) (lf 909828290133966874) (lf 13221601413)) (node (lf 12148056227) (lf 1117018061242564708) (lf 12148056227) (lf 12148056227)) (node (lf 8486430125394151096454) (lf 981901273039798326) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 135805726941351) (lf 134701986414640) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1187857) (lf 1143997876691730443) (lf 828753601907441700) (lf 1187857)) (node (lf 97318390292621) (lf 8265042148516679974936) (lf 97318390292621) (lf 97318390292621)) (node (lf 13893198023) (lf 9371972912422530613306) (lf 13893198023) (lf 13893198023)) (node (lf 2023543) (lf 96766150443016) (lf 2023543) (lf 2023543))) (node (node (lf 47830836387863) (lf 126450682740743) (lf 104465416306736) (lf 47830836387863)) (node (lf 169328347742228) (lf 1008900880973955116) (lf 169328347742228) (lf 169328347742228)) (node (lf 135804653068487) (lf 9150620998433449492552) (lf 135804653068487) (lf 135804653068487)) (node (lf 3260681) (lf 7453277316283856453644) (lf 3260681) (lf 3260681))) (node (node (lf 2214846491) (lf 963880280480464968) (lf 114362765934666) (lf 2214846491)) (node (lf 139650796044462) (lf 7822320306140008218676) (lf 139650796044462) (lf 139650796044462)) (node (lf 140202699579551) (lf 1103489669972656136) (lf 140202699579551) (lf 140202699579551)) (node (lf 3522875) (lf 7010456384819777716246) (lf 3522875) (lf 3522875)))) (node (node (node (lf 40133852274697) (lf 3539321) (lf 909811794104107034) (lf 40133852274697)) (node (lf 10847144912192639614982) (lf 8043555118842196099096) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12101532530700077023240) (lf 1144034160575987766) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 15973761194) (lf 134703328591940) (lf 15973761194) (lf 15973761194))) (node (node (lf 11879456905) (lf 1116987274648551468) (lf 891802893152731172) (lf 11879456905)) (node (lf 4228259887) (lf 9150548914451132366872) (lf 4228259887) (lf 4228259887)) (node (lf 1712329) (lf 1035944469373550656) (lf 1712329) (lf 1712329)) (node (lf 16577781975) (lf 891787499989942280) (lf 16577781975) (lf 16577781975))) (node (node (lf 18143619768341) (lf 981886979388424203) (lf 891820490707484740) (lf 18143619768341)) (node (lf 11437512784544503578646) (lf 9150539918246993887276) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1558295504352788506) (lf 9371954912317672259668) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3293463) (lf 909804097522712588) (lf 3293463) (lf 3293463))) (node (node (lf 14966579355) (lf 1008922873824018516) (lf 14966579355) (lf 14966579355)) (node (lf 6644392003) (lf 8265105214304626065460) (lf 6644392003) (lf 6644392003)) (node (lf 123709890896033) (lf 1103490769752735756) (lf 123709890896033) (lf 123709890896033)) (node (lf 3227975) (lf 747680008495218710) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1335429) (lf 3539287) (lf 8781541974282720559126) (lf 1335429)) (node (lf 1008894837821472912) (lf 1117010364661170262) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 14295834821) (lf 102258876825654) (lf 14295834821) (lf 14295834821)) (node (lf 7047258211) (lf 1103469879971020826) (lf 7047258211) (lf 7047258211))) (node (node (lf 1155085) (lf 83571943850008) (lf 855785095008075808) (lf 1155085)) (node (lf 101166882259080) (lf 900803493190090776) (lf 101166882259080) (lf 101166882259080)) (node (lf 14698504387) (lf 7822320309438543102010) (lf 14698504387) (lf 14698504387)) (node (lf 17114718415) (lf 82472499068936) (lf 17114718415) (lf 17114718415))) (node (node (lf 7748434236364146507923) (lf 1008905279020367879) (lf 855775195645329446) (lf 7748434236364146507923)) (node (lf 11215908654132681342992) (lf 8043591158634331406380) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14698602707) (lf 1144039658134208576) (lf 14698602707) (lf 14698602707)) (node (lf 1720444884563640382) (lf 7305586270103599759372) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 828746454143238280) (lf 116553870213131) (lf 882809987549134910) (lf 828746454143238280)) (node (lf 105015911211163) (lf 98960341909556) (lf 105015911211163) (lf 105015911211163)) (node (lf 69825498701915) (lf 9372062999808240975958) (lf 69825498701915) (lf 69825498701915)) (node (lf 3227943) (lf 720657311219318804) (lf 3227943) (lf 3227943)))) (node (node (node (lf 4630585349) (lf 3539297) (lf 87971265249306) (lf 4630585349)) (node (lf 15235113123) (lf 1035951066443415563) (lf 15235113123) (lf 15235113123)) (node (lf 47834057990211) (lf 126450682822710) (lf 47834057990211) (lf 47834057990211)) (node (lf 61029942616135) (lf 134701181108260) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1433745) (lf 981868290979348504) (lf 108862389141536) (lf 1433745)) (node (lf 26941055131685) (lf 900803493190172696) (lf 26941055131685) (lf 26941055131685)) (node (lf 6376005711) (lf 9150548933142830039098) (lf 6376005711) (lf 6376005711)) (node (lf 2007219) (lf 720650714149552136) (lf 2007219) (lf 2007219))) (node (node (lf 117110136316053) (lf 9060220982) (lf 7453340383171314171946) (lf 117110136316053)) (node (lf 3691405347) (lf 837764092986343468) (lf 3691405347) (lf 3691405347)) (node (lf 1098999269653250196) (lf 8265123239698251857992) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3260675) (lf 7010501415318493364236) (lf 3260675) (lf 3260675))) (node (node (lf 981886983751221386) (lf 126450682822667) (lf 909834883848290372) (lf 981886983751221386)) (node (lf 35738356211759) (lf 8486340042399976734772) (lf 35738356211759) (lf 35738356211759)) (node (lf 140202833862875) (lf 9372063005305799114848) (lf 140202833862875) (lf 140202833862875)) (node (lf 3473717) (lf 7453376399873705295892) (lf 3473717) (lf 3473717)))) (node (node (node (lf 7231862348606289805445) (lf 3359091) (lf 104463939911706) (lf 7231862348606289805445)) (node (lf 11611185285) (lf 1117019160754192486) (lf 11611185285) (lf 11611185285)) (node (lf 1646665) (lf 1117009263874179126) (lf 1646665) (lf 1646665)) (node (lf 1071983720075411622) (lf 134703731900490) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 5435957261) (lf 94567328563244) (lf 7010528450110397169700) (lf 5435957261)) (node (lf 103915728511141) (lf 9371846792941266337816) (lf 103915728511141) (lf 103915728511141)) (node (lf 16040714439) (lf 954873077803057216) (lf 16040714439) (lf 16040714439)) (node (lf 8121147447) (lf 936849886690279432) (lf 8121147447) (lf 8121147447))) (node (node (lf 84023517438318590189256710) (lf 136348770959414) (lf 7674755358550294872112) (lf 84023517438318590189256710)) (node (lf 101716973625493) (lf 1144008871808335916) (lf 101716973625493) (lf 101716973625493)) (node (lf 1108007568553951430) (lf 8265105231896812109908) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3195149) (lf 12349177868) (lf 3195149) (lf 3195149))) (node (node (lf 2080595991) (lf 1008916276754251848) (lf 130855440597066) (lf 2080595991)) (node (lf 1144019321196232862) (lf 8412616116499787612212) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 9371954918371161129118) (lf 16442785800) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3309887) (lf 693636812966674454) (lf 3309887) (lf 3309887)))) (node (node (node (lf 9740205143287027277830) (lf 3359103) (lf 122056126218266) (lf 9740205143287027277830)) (node (lf 1035923583015338118) (lf 9150359763266782461976) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 114912455614601) (lf 1144037459110920246) (lf 114912455614601) (lf 114912455614601)) (node (lf 827437) (lf 1103512763877933126) (lf 827437) (lf 827437))) (node (node (lf 14027202705) (lf 98959670804491) (lf 909817291662245924) (lf 14027202705)) (node (lf 7449468971) (lf 9150566928849641881624) (lf 7449468971) (lf 7449468971)) (node (lf 15101206729) (lf 1008923970718318656) (lf 15101206729) (lf 15101206729)) (node (lf 206716307161192) (lf 8191264170624869285896) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1261025489527685140) (lf 1008908580441292858) (lf 909835988728627270) (lf 1261025489527685140)) (node (lf 16711622837) (lf 8486466138791496826924) (lf 16711622837) (lf 16711622837)) (node (lf 122610245066907) (lf 9150621005030519259220) (lf 122610245066907) (lf 122610245066907)) (node (lf 3490073) (lf 828744804740546580) (lf 3490073) (lf 3490073))) (node (node (lf 8191210140627843104918) (lf 1035944471588290644) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 15235326147) (lf 9371909858729212428340) (lf 15235326147) (lf 15235326147)) (node (lf 123709957996704) (lf 1103472078591655956) (lf 123709957996704) (lf 123709957996704)) (node (lf 3457353) (lf 96767089967126) (lf 3457353) (lf 3457353)))))) (node (node (node (node (node (lf 155653) (lf 3244369) (lf 7305766419586253045782) (lf 155653)) (node (lf 6509830169) (lf 1144030862645379156) (lf 6509830169) (lf 6509830169)) (node (lf 46734143692867) (lf 9371927873127721943092) (lf 46734143692867) (lf 46734143692867)) (node (lf 6913024067) (lf 1103492969312894996) (lf 6913024067) (lf 6913024067))) (node (node (lf 13490135177) (lf 3539327) (lf 90170691190816) (lf 13490135177)) (node (lf 11879637129) (lf 7379508360984463310872) (lf 11879637129) (lf 11879637129)) (node (lf 110514207752328) (lf 1144040757645852726) (lf 110514207752328) (lf 110514207752328)) (node (lf 1648386740299874350) (lf 134705073422430) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 1812127763) (lf 98960341893131) (lf 7453250308979743342630) (lf 1812127763)) (node (lf 12819243183) (lf 9371954879332323426328) (lf 12819243183) (lf 12819243183)) (node (lf 5839167571) (lf 1008926169741606976) (lf 5839167571) (lf 5839167571)) (node (lf 136905708437688) (lf 122054918258696) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 84122774184073) (lf 1116994970222804999) (lf 936859785516154954) (lf 84122774184073)) (node (lf 34638576115739) (lf 9371927868729675431980) (lf 34638576115739) (lf 34638576115739)) (node (lf 990912328639266970) (lf 9150566962934502342742) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3375389) (lf 7010456383720266088468) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1204363) (lf 3539291) (lf 8781559988681230073878) (lf 1204363)) (node (lf 3422871587) (lf 1026940571136852058) (lf 3422871587) (lf 3422871587)) (node (lf 125907571875973) (lf 1008908577555300406) (lf 125907571875973) (lf 125907571875973)) (node (lf 7047258149) (lf 1103472079396962336) (lf 7047258149) (lf 7047258149))) (node (node (lf 11610988677) (lf 83571943931928) (lf 101165808025632) (lf 11610988677)) (node (lf 10994520702000933650442) (lf 1116976278525100056) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 14832771269) (lf 9150485882748046737466) (lf 14832771269) (lf 14832771269)) (node (lf 15973613744) (lf 7453178234893030866952) (lf 15973613744) (lf 15973613744))) (node (node (lf 46732801122323) (lf 1035926877187244043) (lf 111061815083046) (lf 46732801122323)) (node (lf 11879702701) (lf 837764092583657516) (lf 11879702701) (lf 11879702701)) (node (lf 1744981) (lf 8043735289215570313288) (lf 1744981) (lf 1744981)) (node (lf 140203773386943) (lf 6272586616372495335436) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 6107160603) (lf 119855827861568) (lf 111063425695806) (lf 6107160603)) (node (lf 846779546229620890) (lf 1008905279020384308) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 69825498701855) (lf 8486529214475047567450) (lf 69825498701855) (lf 69825498701855)) (node (lf 3244331) (lf 7453250299084138692628) (lf 3244331) (lf 3244331)))) (node (node (node (lf 78582687194285503361908741) (lf 3359079) (lf 7453232287984164061210) (lf 78582687194285503361908741)) (node (lf 29140078338053) (lf 1117015862219309152) (lf 29140078338053) (lf 29140078338053)) (node (lf 98531217785703672605851654) (lf 981894675969933366) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 61029808136231) (lf 134701315325990) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1302663) (lf 1026904286984699928) (lf 8781559994178788212768) (lf 1302663)) (node (lf 3020251149) (lf 1026904284635594776) (lf 3020251149) (lf 3020251149)) (node (lf 6375989319) (lf 9371927876426256826426) (lf 6375989319) (lf 6375989319)) (node (lf 1859763) (lf 7305658325498614562824) (lf 1859763) (lf 1859763))) (node (node (lf 7822230218758660702340) (lf 117653515976715) (lf 111062083518506) (lf 7822230218758660702340)) (node (lf 12550824083) (lf 8264979109117012951084) (lf 12550824083) (lf 12550824083)) (node (lf 12618104422856248672326) (lf 8412724213885960978504) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3457285) (lf 7453232280287582666764) (lf 3457285) (lf 3457285))) (node (node (lf 2214764557) (lf 136348770959424) (lf 111063962566726) (lf 2214764557)) (node (lf 34638576148511) (lf 963869282075672628) (lf 34638576148511) (lf 34638576148511)) (node (lf 140202833862815) (lf 1103458883646619656) (lf 140202833862815) (lf 140202833862815)) (node (lf 3424567) (lf 8191264177221939052564) (lf 3424567) (lf 3424567)))) (node (node (node (lf 581639) (lf 3252619) (lf 107762474844186) (lf 581639)) (node (lf 125905692565637) (lf 1144050653250650123) (lf 125905692565637) (lf 125905692565637)) (node (lf 44535120453641) (lf 1035945568885194806) (lf 44535120453641) (lf 44535120453641)) (node (lf 66527500755017) (lf 1103496270666399806) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 5436088337) (lf 981879282806915083) (lf 909828290805055524) (lf 5436088337)) (node (lf 792728653582860428) (lf 8486457120597125791768) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1513254010252492816) (lf 1035937872303685696) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 7986798647) (lf 104462731952136) (lf 7986798647) (lf 7986798647))) (node (node (lf 118208171532435) (lf 102258876825611) (lf 11812012080) (lf 118208171532435)) (node (lf 9002857884217955877012) (lf 8412616112101741101100) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9076798001593970114710) (lf 8265123246295321624660) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3260687) (lf 7453367388276404027404) (lf 3260687) (lf 3260687))) (node (node (lf 6375858207) (lf 1035937872303685643) (lf 1071978764487688286) (lf 6375858207)) (node (lf 1441187619047604256) (lf 8043735278220454035508) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 193520556818512) (lf 1103469879031496716) (lf 193520556818512) (lf 193520556818512)) (node (lf 3506497) (lf 828752501456273430) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 286739) (lf 3473749) (lf 855766399552307222) (lf 286739)) (node (lf 87046201075363972919787536) (lf 1008923973335646294) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 11953940565910847266882) (lf 9371954894725486215220) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 15369789603) (lf 1103473178237517846) (lf 15369789603) (lf 15369789603))) (node (node (lf 221195) (lf 126452897726475) (lf 91270202834976) (lf 221195)) (node (lf 12416491657) (lf 8264952076524132401176) (lf 12416491657) (lf 12416491657)) (node (lf 12175256455500754599946) (lf 963872580610555962) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1958063) (lf 828743704423596040) (lf 1958063) (lf 1958063))) (node (node (lf 10403094675) (lf 954862086109429812) (lf 909828290939273254) (lf 10403094675)) (node (lf 16040452267) (lf 9371981900930087698456) (lf 16040452267) (lf 16040452267)) (node (lf 5839151123) (lf 1144034160575987776) (lf 5839151123) (lf 5839151123)) (node (lf 1810621) (lf 1071931485487693832) (lf 1810621) (lf 1810621))) (node (node (lf 101715094462601) (lf 1144016568389681159) (lf 13960151120) (lf 101715094462601)) (node (lf 1414164371814563866) (lf 8486529189186280128556) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1810651) (lf 9150593984532266614870) (lf 1810651) (lf 1810651)) (node (lf 3522845) (lf 6125039689778361270292) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1597587) (lf 3318163) (lf 10067181590) (lf 1597587)) (node (lf 11476967587) (lf 1117012563684425818) (lf 11476967587) (lf 11476967587)) (node (lf 125908377182341) (lf 1144016568389681206) (lf 125908377182341) (lf 125908377182341)) (node (lf 125909316706469) (lf 1103503965234642976) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 253969) (lf 900803497418096664) (lf 855771897110446112) (lf 253969)) (node (lf 11611234467) (lf 7822257240352062128152) (lf 11611234467) (lf 11611234467)) (node (lf 114362766885004) (lf 8265096210403906191418) (lf 114362766885004) (lf 114362766885004)) (node (lf 974899) (lf 828750301493461000) (lf 974899) (lf 974899))) (node (node (lf 5704687637) (lf 1116991672963498036) (lf 999890383721447462) (lf 5704687637)) (node (lf 1450129) (lf 963864884029079596) (lf 1450129) (lf 1450129)) (node (lf 186922681532436) (lf 9371900862525073948744) (lf 186922681532436) (lf 186922681532436)) (node (lf 140203706269886) (lf 84671790792716) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 102815008776339) (lf 123154362794048) (lf 114361960628286) (lf 102815008776339)) (node (lf 12685058221) (lf 1144013269854765108) (lf 12685058221) (lf 12685058221)) (node (lf 69825364451359) (lf 9371981937213971415130) (lf 69825364451359) (lf 69825364451359)) (node (lf 3211569) (lf 855785094202769428) (lf 3211569) (lf 3211569)))) (node (node (node (lf 13221568645) (lf 3309929) (lf 7453277323980437848090) (lf 13221568645)) (node (lf 10773348923200854310916) (lf 1035953265466703883) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 127007083520195) (lf 1117002666804314166) (lf 127007083520195) (lf 127007083520195)) (node (lf 108203214755541699262988326) (lf 1103486374122078256) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 1695903) (lf 1116976279532273688) (lf 130852622024736) (lf 1695903)) (node (lf 3020201997) (lf 7822320290746845429784) (lf 3020201997) (lf 3020201997)) (node (lf 14027448519) (lf 9371954898024021098554) (lf 14027448519) (lf 14027448519)) (node (lf 2007269) (lf 7010528434717234380808) (lf 2007269) (lf 2007269))) (node (node (lf 30238247673875) (lf 123151745204235) (lf 909828291610361904) (lf 30238247673875)) (node (lf 169328347856932) (lf 954857684640202796) (lf 169328347856932) (lf 169328347856932)) (node (lf 103367511432038389123694614) (lf 8486529204579442917448) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3178761) (lf 7453250294686092181516) (lf 3178761) (lf 3178761))) (node (node (lf 156132396138508) (lf 954873077803057159) (lf 130855172161606) (lf 156132396138508)) (node (lf 140200551866543) (lf 1035926877187342388) (lf 140200551866543) (lf 140200551866543)) (node (lf 140202699612367) (lf 1103473177297993736) (lf 140202699612367) (lf 140202699612367)) (node (lf 3391803) (lf 122055723565076) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1630343) (lf 3449251) (lf 7674755346455666966554) (lf 1630343)) (node (lf 56628540203047) (lf 774702703086764056) (lf 56628540203047) (lf 56628540203047)) (node (lf 57729259970569) (lf 1026940568519524406) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040878251) (lf 1103490773510832196) (lf 16040878251) (lf 16040878251))) (node (node (lf 11879456909) (lf 1035922479140667403) (lf 7453367401470543560740) (lf 11879456909)) (node (lf 1433647) (lf 8265105198911463276568) (lf 1433647) (lf 1433647)) (node (lf 14027448521) (lf 981901273039798336) (lf 14027448521) (lf 14027448521)) (node (lf 16712130775) (lf 8191237149027105013768) (lf 16712130775) (lf 16712130775))) (node (node (lf 963857191877664902) (lf 954865381221548043) (lf 12752191550) (lf 963857191877664902)) (node (lf 65424633159703) (lf 7896161321232462676012) (lf 65424633159703) (lf 65424633159703)) (node (lf 1558297154224275530) (lf 8412724220483030745172) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3211543) (lf 891789699013197836) (lf 3211543) (lf 3211543))) (node (node (lf 14966595743) (lf 1144024265575612488) (lf 14966595743) (lf 14966595743)) (node (lf 5033730115) (lf 9150539922645040398388) (lf 5033730115) (lf 5033730115)) (node (lf 193520556703776) (lf 1103478675124649996) (lf 193520556703776) (lf 193520556703776)) (node (lf 3227973) (lf 7305658333195195957270) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1106053) (lf 3408215) (lf 7453376400973216923670) (lf 1106053)) (node (lf 1008894837821472912) (lf 1035945568885194763) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 14295802051) (lf 9150620987438333214772) (lf 14295802051) (lf 14295802051)) (node (lf 1859779) (lf 16442900502) (lf 1859779) (lf 1859779))) (node (node (lf 1269899) (lf 810731504870522904) (lf 7010555469509138186272) (lf 1269899)) (node (lf 96768164659336) (lf 9371756720948718764056) (lf 96768164659336) (lf 96768164659336)) (node (lf 1663171) (lf 1035930175722225722) (lf 1663171) (lf 1663171)) (node (lf 17114718439) (lf 828744803935240200) (lf 17114718439) (lf 17114718439))) (node (node (lf 12013723795) (lf 963869282075574283) (lf 7305766428382346068006) (lf 12013723795)) (node (lf 1450033) (lf 7379508371979579588652) (lf 1450033) (lf 1450033)) (node (lf 14698586323) (lf 1144037459110920256) (lf 14698586323) (lf 14698586323)) (node (lf 69826975096895) (lf 7453151215494289850380) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 101715631349897) (lf 109960223064128) (lf 130854232637544) (lf 101715631349897)) (node (lf 103916399648923) (lf 9371981911925203976236) (lf 103916399648923) (lf 103916399648923)) (node (lf 1826911) (lf 9371972927815693402198) (lf 1826911) (lf 1826911)) (node (lf 3227941) (lf 7453205263087864905748) (lf 3227941) (lf 3227941)))) (node (node (node (lf 872488965) (lf 3440993) (lf 7010483408616565243930) (lf 872488965)) (node (lf 12013854883) (lf 1026943867054456843) (lf 12013854883) (lf 12013854883)) (node (lf 56629748359235) (lf 119852807749686) (lf 56629748359235) (lf 56629748359235)) (node (lf 134155788124324) (lf 1103486373316771876) (lf 134155788124324) (lf 134155788124324))) (node (node (lf 1187979) (lf 954846693215076376) (lf 882793494874718240) (lf 1187979)) (node (lf 12550758563) (lf 8486340027006813945880) (lf 12550758563) (lf 12550758563)) (node (lf 1695823) (lf 8265105217603160948794) (lf 1695823) (lf 1695823)) (node (lf 2023669) (lf 7674566185375712411656) (lf 2023669) (lf 2023669))) (node (node (lf 117110136283283) (lf 102263641554998) (lf 96768432144426) (lf 117110136283283)) (node (lf 3557187619) (lf 1035922479140749356) (lf 3557187619) (lf 3557187619)) (node (lf 1098999269653364884) (lf 8486466154184659615816) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3195139) (lf 7453205258689818394636) (lf 3195139) (lf 3195139))) (node (node (lf 837756402512576650) (lf 125351036977163) (lf 999903577860980798) (lf 837756402512576650)) (node (lf 35738356244527) (lf 7896044232040197341236) (lf 35738356244527) (lf 35738356244527)) (node (lf 105785658228184424664186910) (lf 9371972933313251541088) (lf 105785658228184424664186910) (lf 105785658228184424664186910)) (node (lf 3375413) (lf 104463537258516) (lf 3375413) (lf 3375413)))) (node (node (node (lf 11074183301) (lf 3309935) (lf 12349292570) (lf 11074183301)) (node (lf 15369281699) (lf 1144039658134208523) (lf 15369281699) (lf 15369281699)) (node (lf 8486466154191170060422) (lf 1008922871206674486) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 131407143297191) (lf 134702926594110) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1140957193) (lf 1143997877564981272) (lf 7010510435711887654948) (lf 1140957193)) (node (lf 103915460059301) (lf 8412616101106624823320) (lf 103915460059301) (lf 103915460059301)) (node (lf 14966972619) (lf 9150620990736868098106) (lf 14966972619) (lf 14966972619)) (node (lf 8523817079) (lf 855785093397463048) (lf 8523817079) (lf 8523817079))) (node (node (lf 47832447000599) (lf 126450682740747) (lf 107763951239216) (lf 47832447000599)) (node (lf 99517816152213) (lf 1026915279751872556) (lf 99517816152213) (lf 99517816152213)) (node (lf 122609976533143) (lf 9371981927318366765128) (lf 122609976533143) (lf 122609976533143)) (node (lf 3293449) (lf 96766418878476) (lf 3293449) (lf 3293449))) (node (node (lf 2214846487) (lf 963880280748900424) (lf 936859780147445834) (lf 2214846487)) (node (lf 139650796044446) (lf 7896107282434980642868) (lf 139650796044446) (lf 139650796044446)) (node (lf 9371954918371161194702) (lf 1103490769484300296) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3211583) (lf 7453178242589612261398) (lf 3211583) (lf 3211583)))) (node (node (node (lf 9739988966106397196292) (lf 3187075) (lf 8781559990880253329434) (lf 9739988966106397196292)) (node (lf 10847144912193109417990) (lf 8264916047727113371672) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 12101532530700077006856) (lf 1026943867054456886) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 15973564586) (lf 1103496271203270726) (lf 15973564586) (lf 15973564586))) (node (node (lf 14026940553) (lf 1116987274916986924) (lf 7674755351953225105444) (lf 14026940553)) (node (lf 7449485359) (lf 9371909843336049639448) (lf 7449485359) (lf 7449485359)) (node (lf 1843409) (lf 1117009263874179136) (lf 1843409) (lf 1843409)) (node (lf 1144050661371723990) (lf 8781541966586139164680) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 13745439023113) (lf 981886982677020730) (lf 909834889216999492) (lf 13745439023113)) (node (lf 11437512780695877238806) (lf 9371900847131911159852) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 12765570287405265141786) (lf 8486529211176512684116) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3326231) (lf 122055186694156) (lf 3326231) (lf 3326231))) (node (node (lf 12819095703) (lf 1008922871206674443) (lf 12819095703) (lf 12819095703)) (node (lf 13356277955) (lf 8412679166894570913844) (lf 13356277955) (lf 13356277955)) (node (lf 123709958095056) (lf 1103496267310956556) (lf 123709958095056) (lf 123709958095056)) (node (lf 3260743) (lf 7453250300183650320406) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1597573) (lf 3359067) (lf 7674755344256643710998) (lf 1597573)) (node (lf 123156108083344) (lf 1144031962157006934) (lf 123156108083344) (lf 123156108083344)) (node (lf 15369576645) (lf 900822184887795766) (lf 15369576645) (lf 15369576645)) (node (lf 57731139264581) (lf 1103473178505953306) (lf 57731139264581) (lf 57731139264581))) (node (node (lf 3020038157) (lf 83566507786251) (lf 891813892027105312) (lf 3020038157)) (node (lf 1400875) (lf 981868287690719256) (lf 1400875) (lf 1400875)) (node (lf 14027415749) (lf 7896107285733515526202) (lf 14027415749) (lf 14027415749)) (node (lf 16040730801) (lf 675614717875765256) (lf 16040730801) (lf 16040730801))) (node (node (lf 1220629) (lf 1008905279020367883) (lf 7453376409769309945894) (lf 1220629)) (node (lf 1369121227842879504) (lf 8264952087519248678956) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 14430134467) (lf 1117019159478976576) (lf 14430134467) (lf 14430134467)) (node (lf 1720444884563509310) (lf 7453160222693544607756) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 828750302635278472) (lf 116557561364544) (lf 7453376422963449479230) (lf 828750302635278472)) (node (lf 102816351084699) (lf 900818886352879668) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332690034719) (lf 8412724223781565628506) (lf 53332690034719) (lf 53332690034719)) (node (lf 3260711) (lf 7453223277486374420500) (lf 3260711) (lf 3260711)))) (node (node (node (lf 2483134469) (lf 3375461) (lf 720660609754202138) (lf 2483134469)) (node (lf 8338730055520019054755) (lf 1035951068926492768) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 56630151012419) (lf 136347495432246) (lf 56630151012419) (lf 56630151012419)) (node (lf 61029942616103) (lf 1103478676869480486) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1695889) (lf 1008889888475185176) (lf 891800694129475616) (lf 1695889)) (node (lf 26941055131661) (lf 954846689523925016) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449747535) (lf 9371909862027747311674) (lf 7449747535) (lf 7449747535)) (node (lf 2023651) (lf 7453223270889304653832) (lf 2023651) (lf 2023651))) (node (node (lf 117110136283269) (lf 4295409675) (lf 104465013653546) (lf 117110136283269)) (node (lf 12550840499) (lf 7379535393577343860780) (lf 12550840499) (lf 12550840499)) (node (lf 1761367) (lf 8412697192288196706376) (lf 1761367) (lf 1761367)) (node (lf 3293443) (lf 7453223273088327909388) (lf 3293443) (lf 3293443))) (node (node (lf 8043618172539877081226) (lf 126453166161984) (lf 114362363281476) (lf 8043618172539877081226)) (node (lf 35738356211743) (lf 9150422829054728552500) (lf 35738356211743) (lf 35738356211743)) (node (lf 123710025162959) (lf 9150621013826612281444) (lf 123710025162959) (lf 123710025162959)) (node (lf 3506485) (lf 108861583835156) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1105927) (lf 3391859) (lf 8191210137324945391642) (lf 1105927)) (node (lf 15369347237) (lf 1144040758250029158) (lf 15369347237) (lf 15369347237)) (node (lf 44535120453701) (lf 1144030862041055286) (lf 44535120453701) (lf 44535120453701)) (node (lf 1108012517094375590) (lf 134704134553680) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 2214731785) (lf 900814488306286599) (lf 7453250307880231714852) (lf 2214731785)) (node (lf 97318390243469) (lf 7896161310237346398232) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040845519) (lf 963880277192015936) (lf 16040845519) (lf 16040845519)) (node (lf 8523800679) (lf 12349145096) (lf 8523800679) (lf 8523800679))) (node (node (lf 84023517546408279848181766) (lf 139646432886791) (lf 111062486171696) (lf 84023517546408279848181766)) (node (lf 103915996881045) (lf 7822320301741961707564) (lf 103915996881045) (lf 103915996881045)) (node (lf 999917328870719638) (lf 8412679184486756958292) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3244301) (lf 7453340366678639755276) (lf 3244301) (lf 3244301))) (node (node (lf 4228112411) (lf 1008916277022687304) (lf 13959495760) (lf 4228112411)) (node (lf 35738356162593) (lf 8486403092794760036404) (lf 35738356162593) (lf 35738356162593)) (node (lf 9371954918370892693662) (lf 1103503963624030216) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3350935) (lf 828750302432985110) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10268778629) (lf 3383707) (lf 10335617050) (lf 10268778629)) (node (lf 11879637157) (lf 9371720692151699734552) (lf 11879637157) (lf 11879637157)) (node (lf 114912455598217) (lf 1035953265466703926) (lf 114912455598217) (lf 114912455598217)) (node (lf 1957999) (lf 16443375696) (lf 1957999) (lf 1957999))) (node (node (lf 1204243) (lf 98965375074356) (lf 8781559996377811468324) (lf 1204243)) (node (lf 4228243495) (lf 9371927857734559154200) (lf 4228243495) (lf 4228243495)) (node (lf 123709085524113) (lf 1026938369496236096) (lf 123709085524113) (lf 123709085524113)) (node (lf 25233924214) (lf 909801898499457032) (lf 25233924214) (lf 25233924214))) (node (node (lf 1261021641035644936) (lf 1026922976333217803) (lf 936857586492899398) (lf 1261021641035644936)) (node (lf 136901614280857) (lf 9150548925446248644652) (lf 136901614280857) (lf 136901614280857)) (node (lf 122610245001371) (lf 9371981933915436531796) (lf 122610245001371) (lf 122610245001371)) (node (lf 3522841) (lf 7453160227091591118868) (lf 3522841) (lf 3522841))) (node (node (lf 1318945) (lf 1035944469373550603) (lf 1318945) (lf 1318945)) (node (lf 13624729795) (lf 8265123228703135580212) (lf 13624729795) (lf 13624729795)) (node (lf 123709823778976) (lf 1103478675661520916) (lf 123709823778976) (lf 123709823778976)) (node (lf 3490121) (lf 855785094336987158) (lf 3490121) (lf 3490121)))))) (node (node (node (node (node (lf 286725) (lf 3375445) (lf 7453340372176197894166) (lf 286725)) (node (lf 4362346513) (lf 1144030862041055243) (lf 4362346513) (lf 4362346513)) (node (lf 55531042021443) (lf 8412724202890844700724) (lf 55531042021443) (lf 55531042021443)) (node (lf 15504023779) (lf 16442884116) (lf 15504023779) (lf 15504023779))) (node (node (lf 7379382255801213173892) (lf 83571943604235) (lf 828753601639006240) (lf 7379382255801213173892)) (node (lf 12416508041) (lf 7822230218754297856024) (lf 12416508041) (lf 12416508041)) (node (lf 114362699792520) (lf 1144050653250650166) (lf 114362699792520) (lf 114362699792520)) (node (lf 1958119) (lf 7010393326728413020168) (lf 1958119) (lf 1958119))) (node (node (lf 3422740499) (lf 98965375156276) (lf 7453277330577507614758) (lf 3422740499)) (node (lf 16040468655) (lf 8486529178191163850776) (lf 16040468655) (lf 16040468655)) (node (lf 6107603027) (lf 1026940568519524416) (lf 6107603027) (lf 6107603027)) (node (lf 16712106168) (lf 9127657480) (lf 16712106168) (lf 16712106168))) (node (node (lf 101715094462613) (lf 1116994971229945914) (lf 13557497930) (lf 101715094462613)) (node (lf 34638576050203) (lf 8486511174787770613804) (lf 34638576050203) (lf 34638576050203)) (node (lf 999919527894007962) (lf 9371927891819419615318) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3391773) (lf 7305604288900155785236) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1335435) (lf 3211615) (lf 114359276273686) (lf 1335435)) (node (lf 6644097059) (lf 1035947767908483083) (lf 6644097059) (lf 6644097059)) (node (lf 15369674949) (lf 1026922976333217846) (lf 15369674949) (lf 15369674949)) (node (lf 57731139018789) (lf 1103473178908606496) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 774698310208405636) (lf 83567178874891) (lf 7305766425083811184672) (lf 774698310208405636)) (node (lf 102816082665643) (lf 1143997876691976216) (lf 102816082665643) (lf 102816082665643)) (node (lf 14027366541) (lf 9371846811632964010042) (lf 14027366541) (lf 14027366541)) (node (lf 1704112) (lf 7674539163777948139528) (lf 1704112) (lf 1704112))) (node (node (lf 3556974613) (lf 1116991671687872519) (lf 8191264187117543702566) (lf 3556974613)) (node (lf 1450159) (lf 94562295398444) (lf 1450159) (lf 1450159)) (node (lf 186922681647172) (lf 8265096218100487585864) (lf 186922681647172) (lf 186922681647172)) (node (lf 140204243271902) (lf 7010456379322219577356) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 3959644179) (lf 119852807749643) (lf 8191264200311683235902) (lf 3959644179)) (node (lf 855786745484361882) (lf 1026919677798301748) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 52232909938767) (lf 9150612001129799385178) (lf 52232909938767) (lf 52232909938767)) (node (lf 3260715) (lf 93468420816916) (lf 3260715) (lf 3260715)))) (node (node (node (lf 9463472261) (lf 3408231) (lf 91269800181786) (lf 9463472261)) (node (lf 55528894341157) (lf 1144037459715145824) (lf 55528894341157) (lf 55528894341157)) (node (lf 98531217821735768226848774) (lf 1008916274136809526) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 65427854647335) (lf 1103512761730449446) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 1433735) (lf 1026904284635267083) (lf 936836690403262496) (lf 1433735)) (node (lf 26941055082509) (lf 1035911484024553496) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449731143) (lf 8412724206189379584058) (lf 7449731143) (lf 7449731143)) (node (lf 1728691) (lf 91268592222216) (lf 1728691) (lf 1728691))) (node (node (lf 954862087049461892) (lf 119852807667723) (lf 909820590197129258) (lf 954862087049461892)) (node (lf 837768498751226002) (lf 9150422824656682041388) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 12618104422856248672278) (lf 8486511190180933402696) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3514795) (lf 91268860657676) (lf 3514795) (lf 3514795))) (node (node (lf 1279039888104259596) (lf 139647037456448) (lf 114362497499206) (lf 1279039888104259596)) (node (lf 69823216705591) (lf 981883680853590068) (lf 69823216705591) (lf 69823216705591)) (node (lf 122610245099727) (lf 1103464381204840456) (lf 122610245099727) (lf 122610245099727)) (node (lf 3473719) (lf 909808495569223700) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1122439) (lf 3375481) (lf 882790196339834906) (lf 1122439)) (node (lf 8412526040113556504708) (lf 1144050654123114616) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729259986953) (lf 1117010363385823286) (lf 57729259986953) (lf 57729259986953)) (node (lf 66527500738633) (lf 16443228222) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 5436219409) (lf 1008900880973791243) (lf 12349374500) (lf 5436219409)) (node (lf 846773498580123788) (lf 9150539907251877609496) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 1513262256791076880) (lf 1117002666804314176) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 7986667575) (lf 855758702970912776) (lf 7986667575) (lf 7986667575))) (node (node (lf 711652314142883974) (lf 102263910039610) (lf 999895881279586352) (lf 711652314142883974)) (node (lf 9002857885867424645268) (lf 8486403088396713525292) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1794139) (lf 8412697198885266473044) (lf 1794139) (lf 1794139)) (node (lf 3293455) (lf 107761535320076) (lf 3293455) (lf 3293455))) (node (node (lf 10805829787) (lf 1035937874786959432) (lf 10805829787) (lf 10805829787)) (node (lf 175926222913568) (lf 8265096207105371308084) (lf 175926222913568) (lf 175926222913568)) (node (lf 193520556818464) (lf 1103472078054785036) (lf 193520556818464) (lf 193520556818464)) (node (lf 3522881) (lf 7453223278585886048278) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 548883) (lf 3490133) (lf 7305793441184017317910) (lf 548883)) (node (lf 123705863954585) (lf 1008923970718318603) (lf 123705863954585) (lf 123705863954585)) (node (lf 11953940565910847266820) (lf 8486529193584326639668) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 1892579) (lf 1103478675795738646) (lf 1892579) (lf 1892579))) (node (node (lf 352267) (lf 136348502523915) (lf 747685506053357600) (lf 352267)) (node (lf 12416589961) (lf 8412526029114077249560) (lf 12416589961) (lf 12416589961)) (node (lf 14698537163) (lf 981886979388473402) (lf 14698537163) (lf 14698537163)) (node (lf 17114718439) (lf 7453151213295266594824) (lf 17114718439) (lf 17114718439))) (node (node (lf 12013707411) (lf 954862082686615563) (lf 12349390886) (lf 12013707411)) (node (lf 12819226791) (lf 9372062965723380514840) (lf 12819226791) (lf 12819226791)) (node (lf 6107586627) (lf 1026943867054456896) (lf 6107586627) (lf 6107586627)) (node (lf 16376365244) (lf 6124985642184786214924) (lf 16376365244) (lf 16376365244))) (node (node (lf 88520954912905) (lf 1144016568994218042) (lf 114361558171728) (lf 88520954912905)) (node (lf 1414162721943142426) (lf 9150611975841031946284) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15101305045) (lf 9371954913417183887446) (lf 15101305045) (lf 15101305045)) (node (lf 3244321) (lf 828750302298767380) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1597603) (lf 3342687) (lf 6125039693076896153626) (lf 1597603)) (node (lf 12013838499) (lf 1144034161180262490) (lf 12013838499) (lf 12013838499)) (node (lf 8412670170696942895236) (lf 109955995140150) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 134155788370116) (lf 1103473179177041956) (lf 134155788370116) (lf 134155788370116))) (node (node (lf 385041) (lf 900803493189845003) (lf 7305793446681575456800) (lf 385041)) (node (lf 12550774955) (lf 7896044216647034552344) (lf 12550774955) (lf 12550774955)) (node (lf 120960239353996) (lf 8412670162993851039802) (lf 120960239353996) (lf 120960239353996)) (node (lf 811059) (lf 7231844327605877866504) (lf 811059) (lf 811059))) (node (node (lf 46732801122309) (lf 1144013270459334708) (lf 8781650069469870669862) (lf 46732801122309)) (node (lf 1466419) (lf 981879282806997036) (lf 1466419) (lf 1466419)) (node (lf 117112149942421) (lf 8043744296414825070664) (lf 117112149942421) (lf 117112149942421)) (node (lf 1148553160883421374) (lf 6125039685380314759180) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 120407194820755) (lf 123151745286155) (lf 936853183077679166) (lf 120407194820755)) (node (lf 103916332548268) (lf 837768491032854580) (lf 103916332548268) (lf 103916332548268)) (node (lf 69825364418639) (lf 9372063002007264231514) (lf 69825364418639) (lf 69825364418639)) (node (lf 3244337) (lf 909828289731313684) (lf 3244337) (lf 3244337)))) (node (node (node (lf 10000375941) (lf 3342697) (lf 96767358402586) (lf 10000375941)) (node (lf 10773348927598900822020) (lf 1035953267949748324) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 127008023060679) (lf 1144024264971190326) (lf 127008023060679) (lf 127008023060679)) (node (lf 131407143526599) (lf 1103489672657010736) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1695919) (lf 1116976279800709144) (lf 999887085186564128) (lf 1695919)) (node (lf 97318390292645) (lf 7896107267041817853976) (lf 97318390292645) (lf 97318390292645)) (node (lf 14966989007) (lf 8486529196882861523002) (lf 14966989007) (lf 14966989007)) (node (lf 2007253) (lf 7453250292487068925960) (lf 2007253) (lf 2007253))) (node (node (lf 47830433718291) (lf 125351036895243) (lf 12349472816) (lf 47830433718291)) (node (lf 169328347856916) (lf 963864884029161516) (lf 169328347856916) (lf 169328347856916)) (node (lf 122609976631495) (lf 9150611991234194735176) (lf 122609976631495) (lf 122609976631495)) (node (lf 3211529) (lf 93467883945996) (lf 3211529) (lf 3211529))) (node (node (lf 156132798791692) (lf 954873081225707592) (lf 999907975907491910) (lf 156132798791692)) (node (lf 140200551866527) (lf 1116991671687970868) (lf 140200551866527) (lf 140200551866527)) (node (lf 140202699612319) (lf 134702523547656) (lf 140202699612319) (lf 140202699612319)) (node (lf 3440955) (lf 9932963860) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1122313) (lf 3473785) (lf 111061009776666) (lf 1122313)) (node (lf 10846928735012479320070) (lf 7379472332187444281368) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 57729796874249) (lf 1035947767908483126) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040681643) (lf 1103496271069052996) (lf 16040681643) (lf 16040681643))) (node (node (lf 14026940557) (lf 1035922481624170540) (lf 7453376408669798318116) (lf 14026940557)) (node (lf 3288719403) (lf 8412679151501408124952) (lf 3288719403) (lf 3288719403)) (node (lf 15101206735) (lf 1008922871206674496) (lf 15101206735) (lf 15101206735)) (node (lf 17114783975) (lf 7453376393276635529224) (lf 17114783975) (lf 17114783975))) (node (node (lf 963857191810515078) (lf 963872583899070522) (lf 999903583229689918) (lf 963857191810515078)) (node (lf 11437260579116744491030) (lf 8043735273822407524396) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1558297154224275482) (lf 8486511196778003169364) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3227927) (lf 7674755338759085572108) (lf 3227927) (lf 3227927))) (node (node (lf 10671579287) (lf 963886877550231636) (lf 10671579287) (lf 10671579287)) (node (lf 5033746499) (lf 9371900851529957670964) (lf 5033746499) (lf 5033746499)) (node (lf 123710025212113) (lf 134702523580428) (lf 123710025212113) (lf 123710025212113)) (node (lf 3162439) (lf 7453232285785140805654) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1138821) (lf 3424599) (lf 108861718052886) (lf 1138821)) (node (lf 123156108132504) (lf 1117010364392734806) (lf 123156108132504) (lf 123156108132504)) (node (lf 15369543875) (lf 9371981916323250487348) (lf 15369543875) (lf 15369543875)) (node (lf 1859747) (lf 1103503964563554326) (lf 1859747) (lf 1859747))) (node (node (lf 1400971) (lf 810731499300257803) (lf 7453277327278972731424) (lf 1400971)) (node (lf 101166211170440) (lf 837753097467379736) (lf 101166211170440) (lf 101166211170440)) (node (lf 1794251) (lf 1116994970222854202) (lf 1794251) (lf 1794251)) (node (lf 16040911055) (lf 7305586267904576503816) (lf 16040911055) (lf 16040911055))) (node (node (lf 12013756563) (lf 981883680853491723) (lf 7453340380972290916390) (lf 12013756563)) (node (lf 35737416622125) (lf 7822230229749414133804) (lf 35737416622125) (lf 35737416622125)) (node (lf 14295916739) (lf 1035953265466703936) (lf 14295916739) (lf 14295916739)) (node (lf 69826438225983) (lf 81373255860236) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 6789122479188201341064) (lf 109960491499584) (lf 7453367415764194721854) (lf 6789122479188201341064)) (node (lf 103916399583387) (lf 9372062976718496792620) (lf 103916399583387) (lf 103916399583387)) (node (lf 53332690034775) (lf 9150621006130030886998) (lf 53332690034775) (lf 53332690034775)) (node (lf 3162407) (lf 87970862596116) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1409359877) (lf 3490145) (lf 7305631313796454940698) (lf 1409359877)) (node (lf 15235080355) (lf 1026943869671735392) (lf 15235080355) (lf 15235080355)) (node (lf 56630151028807) (lf 123151745286198) (lf 56630151028807) (lf 56630151028807)) (node (lf 1892455) (lf 16443015204) (lf 1892455) (lf 1892455))) (node (node (lf 1187975) (lf 963853892201398296) (lf 7453376406470775062560) (lf 1187975)) (node (lf 6862972516324592599178) (lf 9150422813661565763608) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5436465227) (lf 8412679170193105797178) (lf 5436465227) (lf 5436465227)) (node (lf 2007267) (lf 87970057289736) (lf 2007267) (lf 2007267))) (node (node (lf 99516071190661) (lf 102258474139659) (lf 855785095679164458) (lf 99516071190661)) (node (lf 3557187603) (lf 1116987273641377836) (lf 3557187603) (lf 3557187603)) (node (lf 1098995421161226388) (lf 9150548940839411433544) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3227907) (lf 87970325725196) (lf 3227907) (lf 3227907))) (node (node (lf 981871590588432522) (lf 125353654517824) (lf 108864805060676) (lf 981871590588432522)) (node (lf 35738356244511) (lf 8043618184630142189620) (lf 35738356244511) (lf 35738356244511)) (node (lf 105785658228184424395685918) (lf 9150621011627589025888) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3391797) (lf 855765300040679444) (lf 3391797) (lf 3391797)))) (node (node (node (lf 13221666949) (lf 3342703) (lf 7305766421785276301338) (lf 13221666949)) (node (lf 125905692565667) (lf 1117019160485757030) (lf 125905692565667) (lf 125905692565667)) (node (lf 8486466157489772093574) (lf 1026937269984591926) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1108016365720846534) (lf 134703329247300) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 2214731789) (lf 810742494416699403) (lf 7453232293481722200100) (lf 2214731789)) (node (lf 95119232770189) (lf 8486403077401597247512) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040714443) (lf 9371981919621785370682) (lf 16040714443) (lf 16040714443)) (node (lf 8121147495) (lf 891813890416492552) (lf 8121147495) (lf 8121147495))) (node (node (lf 47832447049751) (lf 126453166161974) (lf 7453376415266868084784) (lf 47832447049751)) (node (lf 103916265447589) (lf 1035922479140831276) (lf 103916265447589) (lf 103916265447589)) (node (lf 135804653068439) (lf 9372062992111659581512) (lf 135804653068439) (lf 135804653068439)) (node (lf 3326217) (lf 855785093665898508) (lf 3326217) (lf 3326217))) (node (node (lf 4228128799) (lf 981894678989979720) (lf 122059347443786) (lf 4228128799)) (node (lf 1144019321196232862) (lf 8043681235024925491252) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 8265145767599913156766) (lf 1103492968507588616) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3244351) (lf 84672461881366) (lf 3244351) (lf 3244351)))) (node (node (node (lf 9740205138888510980100) (lf 3219847) (lf 114359544709146) (lf 9740205138888510980100)) (node (lf 88859811120685952352403462) (lf 8412490000317058220056) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 114912455614661) (lf 1035951066443415606) (lf 114912455614661) (lf 114912455614661)) (node (lf 15168258218) (lf 16443293766) (lf 15168258218) (lf 15168258218))) (node (node (lf 11879587985) (lf 1144008871808172039) (lf 111061680865316) (lf 11879587985)) (node (lf 3154468903) (lf 8265123213309972791320) (lf 3154468903) (lf 3154468903)) (node (lf 15101206673) (lf 1144030862041055296) (lf 15101206673) (lf 15101206673)) (node (lf 2039929) (lf 7674755336560062316552) (lf 2039929) (lf 2039929))) (node (node (lf 18143619768329) (lf 1008908577555300359) (lf 13154844740) (lf 18143619768329)) (node (lf 11437512784544503480342) (lf 8265105209906579554348) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 122610379350219) (lf 9150611997831264501844) (lf 122610379350219) (lf 122610379350219)) (node (lf 3408153) (lf 9396092940) (lf 3408153) (lf 3408153))) (node (node (lf 14966579351) (lf 1026937269984591883) (lf 14966579351) (lf 14966579351)) (node (lf 13624713411) (lf 8486466143189543338036) (lf 13624713411) (lf 13624713411)) (node (lf 123709958095008) (lf 16442818572) (lf 123709958095008) (lf 123709958095008)) (node (lf 3293511) (lf 93468555034646) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1204359) (lf 3391835) (lf 111060741341206) (lf 1204359)) (node (lf 2617548835) (lf 1144031961552699403) (lf 2617548835) (lf 2617548835)) (node (lf 13490495621) (lf 954865381221548086) (lf 13490495621) (lf 13490495621)) (node (lf 6778806341) (lf 1103486372645683226) (lf 6778806341) (lf 6778806341))) (node (node (lf 9887652990688889487364) (lf 83572212285464) (lf 909828290536620064) (lf 9887652990688889487364)) (node (lf 90067113590792198824411146) (lf 1008889885857595416) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14832771275) (lf 8043681238323460374586) (lf 14832771275) (lf 14832771275)) (node (lf 1949904) (lf 6125012661583527231496) (lf 1949904) (lf 1949904))) (node (node (lf 1677893651) (lf 1008905281906409524) (lf 108862791794726) (lf 1677893651)) (node (lf 11215908654132681342992) (lf 8412526040109193527340) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14430134419) (lf 1144040757645852736) (lf 14430134419) (lf 14430134419)) (node (lf 1720444884026638398) (lf 82472767504396) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 828750302635262088) (lf 117656804573248) (lf 108864402407486) (lf 828750302635262088)) (node (lf 855787295844221098) (lf 954862082686631988) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 53332690001999) (lf 8486511200076538052698) (lf 53332690001999) (lf 53332690001999)) (node (lf 3309863) (lf 90169885884436) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4630618117) (lf 3391845) (lf 7453223280784909303834) (lf 4630618117)) (node (lf 1351717) (lf 1117015860944044039) (lf 1351717) (lf 1351717)) (node (lf 56630687883331) (lf 139646432968758) (lf 56630687883331) (lf 56630687883331)) (node (lf 57731273252903) (lf 1103490771497566246) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1302667) (lf 1008889885857349643) (lf 7674755349754201849888) (lf 1302667)) (node (lf 3288703019) (lf 963853888912883736) (lf 3288703019) (lf 3288703019)) (node (lf 5302214727) (lf 8265123232001670463546) (lf 5302214727) (lf 5302214727)) (node (lf 2023635) (lf 90169080578056) (lf 2023635) (lf 2023635))) (node (node (lf 810731505810817156) (lf 9328656438) (lf 7453367404769078444074) (lf 810731505810817156)) (node (lf 12148170915) (lf 7822257251347178405932) (lf 12148170915) (lf 12148170915)) (node (lf 52232641470487) (lf 8486484168583169130568) (lf 52232641470487) (lf 52232641470487)) (node (lf 3318163) (lf 90169349013516) (lf 3318163) (lf 3318163))) (node (node (lf 2214813717) (lf 136347495432199) (lf 8191291225207982391364) (lf 2214813717)) (node (lf 69823350956087) (lf 9371783757939645825076) (lf 69823350956087) (lf 69823350956087)) (node (lf 140202833862871) (lf 9371981942711529554020) (lf 140202833862871) (lf 140202833862871)) (node (lf 3522869) (lf 891794097059708948) (lf 3522869) (lf 3522869)))) (node (node (node (lf 73735) (lf 3424627) (lf 855768598575562778) (lf 73735)) (node (lf 12148056197) (lf 1144040757645852683) (lf 12148056197) (lf 12148056197)) (node (lf 57729259987013) (lf 981902372551442486) (lf 57729259987013) (lf 57729259987013)) (node (lf 1108016365720617126) (lf 2007224) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 3288473609) (lf 900814492534374444) (lf 7010555471708161441828) (lf 3288473609)) (node (lf 103915728511117) (lf 8043735262827291246616) (lf 103915728511117) (lf 103915728511117)) (node (lf 1712209) (lf 981894675969933376) (lf 1712209) (lf 1712209)) (node (lf 8523800663) (lf 999900281473581064) (lf 8523800663) (lf 8523800663))) (node (node (lf 84023517546408279781031942) (lf 139647037456438) (lf 8191264192615101841456) (lf 84023517546408279781031942)) (node (lf 9002857885867424759972) (lf 7896107278036934131756) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1108007568553951382) (lf 8486466160781729382484) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3162383) (lf 104463000387596) (lf 3162383) (lf 3162383))) (node (node (lf 6375596059) (lf 1026930675263766600) (lf 999913473465630800) (lf 6375596059)) (node (lf 175926223028272) (lf 9150485879449511854132) (lf 175926223028272) (lf 175926223028272)) (node (lf 9371950412022486253726) (lf 134699302060040) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3375425) (lf 7453205264187376533526) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13490004101) (lf 3408255) (lf 130852219371546) (lf 13490004101)) (node (lf 12416508069) (lf 810731499434704920) (lf 12416508069) (lf 12416508069)) (node (lf 114362699792580) (lf 1117018059967332406) (lf 114362699792580) (lf 114362699792580)) (node (lf 69826438291535) (lf 134704133898320) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1543675923) (lf 837768490630152203) (lf 122056797306916) (lf 1543675923)) (node (lf 7449468967) (lf 8412724187497681911832) (lf 7449468967) (lf 7449468967)) (node (lf 14027399313) (lf 1035945568885194816) (lf 14027399313) (lf 14027399313)) (node (lf 25233924200) (lf 8781559980984648679432) (lf 25233924200) (lf 25233924200))) (node (node (lf 1261025489527685128) (lf 1026922978950807610) (lf 13289062470) (lf 1261025489527685128)) (node (lf 16711622809) (lf 9371909854331165917228) (lf 16711622809) (lf 16711622809)) (node (lf 999920078253867210) (lf 9372062998708729348180) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3244315) (lf 82473304375316) (lf 3244315) (lf 3244315))) (node (node (lf 2214846489) (lf 1117009264881107028) (lf 2214846489) (lf 2214846489)) (node (lf 14161600707) (lf 8412697181293080428596) (lf 14161600707) (lf 14161600707)) (node (lf 1859683) (lf 134702523645972) (lf 1859683) (lf 1859683)) (node (lf 3195211) (lf 909828289865531414) (lf 3195211) (lf 3195211)))))) (node (node (node (node (node (lf 286727) (lf 3391829) (lf 104463671476246) (lf 286727)) (node (lf 6510092321) (lf 981902375571374166) (lf 6510092321) (lf 6510092321)) (node (lf 55531042054213) (lf 8486511179185817124916) (lf 55531042054213) (lf 55531042054213)) (node (lf 1876195) (lf 134700107366420) (lf 1876195) (lf 1876195))) (node (node (lf 1138699) (lf 117656804573195) (lf 7305658338692754096160) (lf 1138699)) (node (lf 12416589989) (lf 7896017195049270280216) (lf 12416589989) (lf 12416589989)) (node (lf 114362699776136) (lf 900822184887844922) (lf 114362699776136) (lf 114362699776136)) (node (lf 2089199) (lf 7453115184498247565320) (lf 2089199) (lf 2089199))) (node (node (lf 5570224147) (lf 900818890580885556) (lf 855785095410728998) (lf 5570224147)) (node (lf 11745452199) (lf 9150611964845915668504) (lf 11745452199) (lf 11745452199)) (node (lf 6107619411) (lf 1035947767908483136) (lf 6107619411) (lf 6107619411)) (node (lf 2007261) (lf 130851011411976) (lf 2007261) (lf 2007261))) (node (node (lf 88520954929289) (lf 1116994970222805003) (lf 999910180299456586) (lf 88520954929289)) (node (lf 1414164371814629418) (lf 9150593961442522431532) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 15101305051) (lf 8412724221582542372950) (lf 15101305051) (lf 15101305051)) (node (lf 3440925) (lf 7453178241490100633620) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1597579) (lf 3244383) (lf 936831192845123606) (lf 1597579)) (node (lf 3422904355) (lf 1117012563415990362) (lf 3422904355) (lf 3422904355)) (node (lf 14295801989) (lf 1035930175722176566) (lf 14295801989) (lf 14295801989)) (node (lf 6778560549) (lf 1103486373048336416) (lf 6778560549) (lf 6778560549))) (node (node (lf 139275) (lf 83572212367384) (lf 7453340377673756033056) (lf 139275)) (node (lf 11745468587) (lf 837753097870065688) (lf 11745468587) (lf 11745468587)) (node (lf 14832771213) (lf 7896161328929044070458) (lf 14832771213) (lf 14832771213)) (node (lf 974947) (lf 84671522357256) (lf 974947) (lf 974947))) (node (node (lf 5704458261) (lf 1116991672695062580) (lf 122056931524646) (lf 5704458261)) (node (lf 1450157) (lf 900814488306368556) (lf 1450157) (lf 1450157)) (node (lf 186922681647124) (lf 8412670170690432434248) (lf 186922681647124) (lf 186922681647124)) (node (lf 140204243271870) (lf 7305604284502109274124) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 6107389979) (lf 119856096297024) (lf 909831585313407038) (lf 6107389979)) (node (lf 12685107381) (lf 1035926877187260468) (lf 12685107381) (lf 12685107381)) (node (lf 69825364451415) (lf 9371972930014716657754) (lf 69825364451415) (lf 69825364451415)) (node (lf 3309867) (lf 7453277320681902964756) (lf 3309867) (lf 3309867)))) (node (node (node (lf 10000343173) (lf 3424615) (lf 7453250302382673575962) (lf 10000343173)) (node (lf 55528894275589) (lf 1144037459110920203) (lf 55528894275589) (lf 55528894275589)) (node (lf 98531217821735768159698950) (lf 1026930672914726966) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 108203214782563847118798918) (lf 1103478677137915946) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1695879) (lf 1035911486239457304) (lf 122056528871456) (lf 1695879)) (node (lf 3288703013) (lf 1116976278525181976) (lf 3288703013) (lf 3288703013)) (node (lf 7449862223) (lf 8486511182484352008250) (lf 7449862223) (lf 7449862223)) (node (lf 1108019663920054450) (lf 747672311913824264) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 954862087250813060) (lf 119856096297014) (lf 122057199960106) (lf 954862087250813060)) (node (lf 1482805) (lf 9371783753541599313964) (lf 1482805) (lf 1482805)) (node (lf 12618104419007622332438) (lf 9150593976835685220424) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3547567) (lf 7010528436916257636364) (lf 3547567) (lf 3547567))) (node (node (lf 156132798840852) (lf 139646432968715) (lf 122059079008326) (lf 156132798840852)) (node (lf 96111964126363120197550110) (lf 1008905279020466228) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 140202699612375) (lf 1103466580228128776) (lf 140202699612375) (lf 140202699612375)) (node (lf 3522871) (lf 8781559987581718446100) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1237127) (lf 3408249) (lf 7453376403172240179226) (lf 1237127)) (node (lf 1368103) (lf 774702702415675416) (lf 1368103) (lf 1368103)) (node (lf 57729796874309) (lf 1144031961552699446) (lf 57729796874309) (lf 57729796874309)) (node (lf 1621361843598295112) (lf 1103503967247908926) (lf 1621361843598295112) (lf 1621361843598295112))) (node (node (lf 9731940489) (lf 1026915279751708679) (lf 7453340379872779288612) (lf 9731940489)) (node (lf 846771849111306380) (lf 9371900836136794882072) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 15101206735) (lf 1144024264971190336) (lf 15101206735) (lf 15101206735)) (node (lf 17114800375) (lf 7453367386077380771848) (lf 17114800375) (lf 17114800375))) (node (node (lf 7895918115861830975622) (lf 900822189115768890) (lf 891817192172601406) (lf 7895918115861830975622)) (node (lf 30239992635415) (lf 9150485875051465343020) (lf 30239992635415) (lf 30239992635415)) (node (lf 52232909905947) (lf 9150566961834990714964) (lf 52232909905947) (lf 52232909905947)) (node (lf 3326223) (lf 7453376395475658784780) (lf 3326223) (lf 3326223))) (node (node (lf 10805829783) (lf 1117002667811340360) (lf 10805829783) (lf 10805829783)) (node (lf 1597507) (lf 8412670159695316156468) (lf 1597507) (lf 1597507)) (node (lf 1585320401457250336) (lf 1103473177566429196) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3547567) (lf 90170020102166) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 548899) (lf 3539285) (lf 107762206408726) (lf 548899)) (node (lf 123705863905425) (lf 1026938369496236043) (lf 123705863905425) (lf 123705863905425)) (node (lf 117111478853827) (lf 9150611980239078457396) (lf 117111478853827) (lf 117111478853827)) (node (lf 15504007363) (lf 1103489670912180246) (lf 15504007363) (lf 15504007363))) (node (node (lf 614411) (lf 774702701744422923) (lf 7453250305681208459296) (lf 614411)) (node (lf 828759099600830600) (lf 8486313005409049673752) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1695947) (lf 1008908577555349562) (lf 1695947) (lf 1695947)) (node (lf 17114718415) (lf 81372987424776) (lf 17114718415) (lf 17114718415))) (node (node (lf 14161191059) (lf 954862086377865268) (lf 101166210678822) (lf 14161191059)) (node (lf 16040452263) (lf 810742494550982700) (lf 16040452263) (lf 16040452263)) (node (lf 6107586579) (lf 1035951066443415616) (lf 6107586579) (lf 6107586579)) (node (lf 2089087) (lf 7010429357724455305228) (lf 2089087) (lf 2089087))) (node (node (lf 101715631349909) (lf 1144016568389681163) (lf 14899675230) (lf 101715631349909)) (node (lf 105016045559979) (lf 9371972904725949218860) (lf 105016045559979) (lf 105016045559979)) (node (lf 1843421) (lf 8486529212276024311894) (lf 1843421) (lf 1843421)) (node (lf 3277089) (lf 7010483405318030360596) (lf 3277089) (lf 3277089)))) (node (node (node (lf 7158066364012550996100) (lf 3375457) (lf 6272613645666841002010) (lf 7158066364012550996100)) (node (lf 15235063971) (lf 1144034160575987723) (lf 15235063971) (lf 15235063971)) (node (lf 1630279) (lf 116553870213174) (lf 1630279) (lf 1630279)) (node (lf 134155788370084) (lf 1103475378200330276) (lf 134155788370084) (lf 134155788370084))) (node (node (lf 647185) (lf 900803497686532120) (lf 7453367399271520305184) (lf 647185)) (node (lf 11745452195) (lf 8264979098121896673304) (lf 11745452195) (lf 11745452195)) (node (lf 120959836651660) (lf 9150539925943575281722) (lf 120959836651660) (lf 120959836651660)) (node (lf 679987) (lf 7305631303900850290696) (lf 679987) (lf 679987))) (node (node (lf 99516071190675) (lf 1144013269854748683) (lf 7010555475006696325162) (lf 99516071190675)) (node (lf 3691421747) (lf 1008900880973873196) (lf 3691421747) (lf 3691421747)) (node (lf 121510330671253) (lf 8265105225299742343240) (lf 121510330671253) (lf 121510330671253)) (node (lf 3162371) (lf 7010483400919983849484) (lf 3162371) (lf 3162371))) (node (node (lf 120409073901723) (lf 125351036977159) (lf 122058542137406) (lf 120409073901723)) (node (lf 1564735) (lf 7379535397975390371892) (lf 1564735) (lf 1564735)) (node (lf 69825364418591) (lf 8486529217773582450784) (lf 69825364418591) (lf 69825364418591)) (node (lf 3260721) (lf 12349243412) (lf 3260721) (lf 3260721)))) (node (node (node (lf 11074117765) (lf 3244399) (lf 855785094605422618) (lf 11074117765)) (node (lf 11611185315) (lf 1117018060974129252) (lf 11611185315) (lf 11611185315)) (node (lf 7896134315035445444742) (lf 963886874261880886) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 135805726941383) (lf 16443113520) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 7600842271574581133446) (lf 1143997877296545816) (lf 1071944679627227168) (lf 7600842271574581133446)) (node (lf 103915728511147) (lf 8043681219631762702360) (lf 103915728511147) (lf 103915728511147)) (node (lf 16040730831) (lf 9150611983537613340730) (lf 16040730831) (lf 16040730831)) (node (lf 2007221) (lf 93467615510536) (lf 2007221) (lf 2007221))) (node (node (lf 30238650343447) (lf 125353654517814) (lf 7453340386469849055280) (lf 30238650343447)) (node (lf 1387137825643986964) (lf 981879282807078956) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 118211661586583) (lf 9371972920119112007752) (lf 118211661586583) (lf 118211661586583)) (node (lf 3227913) (lf 7010555458514021908492) (lf 3227913) (lf 3227913))) (node (node (lf 1302559) (lf 954873077803057163) (lf 8781650087062056714310) (lf 1302559)) (node (lf 105015844126878) (lf 1144013269854847028) (lf 105015844126878) (lf 105015844126878)) (node (lf 140202699579599) (lf 1103486371437723656) (lf 140202699579599) (lf 140202699579599)) (node (lf 3506491) (lf 130851816718356) (lf 3506491) (lf 3506491)))) (node (node (node (lf 40133852209157) (lf 3506553) (lf 8191264180520473935898) (lf 40133852209157)) (node (lf 10847144907794593103878) (lf 7895981166252251250712) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12101532530700077023300) (lf 1117012562409111606) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 15973761226) (lf 16443277380) (lf 15973761226) (lf 15973761226))) (node (node (lf 10805715081) (lf 1116987273641295879) (lf 108862657576996) (lf 10805715081)) (node (lf 3288719399) (lf 8486466127796380549144) (lf 3288719399) (lf 3288719399)) (node (lf 15101206729) (lf 1026937269984591936) (lf 15101206729) (lf 15101206729)) (node (lf 17114783959) (lf 108860778528776) (lf 17114783959) (lf 17114783959))) (node (node (lf 1253401) (lf 963872580610506763) (lf 104465953521726) (lf 1253401)) (node (lf 11437512784544503578662) (lf 8265096202707324796972) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1558297154224209946) (lf 9150593983432754987092) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3277079) (lf 111060070252556) (lf 3277079) (lf 3277079))) (node (node (lf 12819095707) (lf 981901273039798283) (lf 12819095707) (lf 12819095707)) (node (lf 5570617411) (lf 8043744285419708792884) (lf 5570617411) (lf 5570617411)) (node (lf 123710025113761) (lf 1103489670241091596) (lf 123710025113761) (lf 123710025113761)) (node (lf 3211591) (lf 91269531746326) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1204357) (lf 3490135) (lf 891795196571336726) (lf 1204357)) (node (lf 123156108132496) (lf 1117010363385823243) (lf 123156108132496) (lf 123156108132496)) (node (lf 125908377182403) (lf 9372062981116543303732) (lf 125908377182403) (lf 125908377182403)) (node (lf 1876069) (lf 134700241584150) (lf 1876069) (lf 1876069))) (node (node (lf 1663115) (lf 810731505138958360) (lf 96767761055776) (lf 1663115)) (node (lf 101166882275464) (lf 83567179120664) (lf 101166882275464) (lf 101166882275464)) (node (lf 14698537163) (lf 1144016568389730362) (lf 14698537163) (lf 14698537163)) (node (lf 16040911023) (lf 7453160220494521352200) (lf 16040911023) (lf 16040911023))) (node (node (lf 14161240211) (lf 981883684142137396) (lf 104464745218086) (lf 14161240211)) (node (lf 35737416605713) (lf 7896017206044386557996) (lf 35737416605713) (lf 35737416605713)) (node (lf 14295916691) (lf 1117018059967332416) (lf 14295916691) (lf 14295916691)) (node (lf 1720444884563640414) (lf 5903633720499123699724) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 720660063086346376) (lf 116557292929088) (lf 107764890763326) (lf 720660063086346376)) (node (lf 105015911276715) (lf 837768490630168628) (lf 105015911276715) (lf 105015911276715)) (node (lf 53332690034767) (lf 9371981935014948159574) (lf 53332690034767) (lf 53332690034767)) (node (lf 3211559) (lf 8191075026037589147668) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2483101701) (lf 3514795) (lf 7453205266386399789082) (lf 2483101701)) (node (lf 12013887651) (lf 1035951068658057312) (lf 12013887651) (lf 12013887651)) (node (lf 56630687899719) (lf 125351036977206) (lf 56630687899719) (lf 56630687899719)) (node (lf 61029942616163) (lf 1103503965503078436) (lf 61029942616163) (lf 61029942616163))) (node (node (lf 1302673) (lf 981868287690473483) (lf 7674737335355692335136) (lf 1302673)) (node (lf 1417261) (lf 9371783742546483036184) (lf 1417261) (lf 1417261)) (node (lf 5436465223) (lf 8486466146488078221370) (lf 5436465223) (lf 5436465223)) (node (lf 2007251) (lf 8191075019440519381000) (lf 2007251) (lf 2007251))) (node (node (lf 117108257235077) (lf 102263909990454) (lf 909828291207708714) (lf 117108257235077)) (node (lf 3959873587) (lf 1144008871808253996) (lf 3959873587) (lf 3959873587)) (node (lf 9003002017000365523092) (lf 9371909869724328706120) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3252619) (lf 8191075021639542636556) (lf 3252619) (lf 3252619))) (node (node (lf 981886983952621706) (lf 126452897726528) (lf 7674755369545411149892) (lf 981886983952621706)) (node (lf 69823350956091) (lf 8264979113515059462196) (lf 69823350956091) (lf 69823350956091)) (node (lf 123710025195735) (lf 9371981940512506298464) (lf 123710025195735) (lf 123710025195735)) (node (lf 3424565) (lf 107762072190996) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13221798021) (lf 3482023) (lf 7453340374375221149722) (lf 13221798021)) (node (lf 12148121765) (lf 1117019159478976523) (lf 12148121765) (lf 12148121765)) (node (lf 8486466157489704943750) (lf 1035944469373550646) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1108016365720846502) (lf 134703463465030) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 3288473613) (lf 94561624227851) (lf 747687705076613156) (lf 3288473613)) (node (lf 103915460059277) (lf 9150485864056349065240) (lf 103915460059277) (lf 103915460059277)) (node (lf 14966972615) (lf 9372062984415078187066) (lf 14966972615) (lf 14966972615)) (node (lf 8121147479) (lf 909828288926007304) (lf 8121147479) (lf 8121147479))) (node (node (lf 84022336846697872777953286) (lf 136348502523958) (lf 108863462883376) (lf 84022336846697872777953286)) (node (lf 103916265447573) (lf 1116987273641459756) (lf 103916265447573) (lf 103916265447573)) (node (lf 135804116066455) (lf 8043744303011894837332) (lf 135804116066455) (lf 135804116066455)) (node (lf 3178765) (lf 909828289194442764) (lf 3178765) (lf 3178765))) (node (node (lf 6375612447) (lf 981894679258415176) (lf 13556842570) (lf 6375612447)) (node (lf 139650795946142) (lf 8265042163909842763828) (lf 139650795946142) (lf 139650795946142)) (node (lf 9371954918371161194654) (lf 1103496267042521096) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 3277119) (lf 8191048005539336503318) (lf 3277119) (lf 3277119)))) (node (node (node (lf 9740205143286557491204) (lf 3416479) (lf 936833391868379162) (lf 9740205143286557491204)) (node (lf 15503515811) (lf 8486276976612030644248) (lf 15503515811) (lf 15503515811)) (node (lf 110514274869385) (lf 1117015860944044086) (lf 110514274869385) (lf 110514274869385)) (node (lf 130857051963562) (lf 134703462809670) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 14027071633) (lf 1144008871808172043) (lf 8191264186018032074788) (lf 14027071633)) (node (lf 4228243499) (lf 8412697165899917639704) (lf 4228243499) (lf 4228243499)) (node (lf 1712273) (lf 981902372551442496) (lf 1712273) (lf 1712273)) (node (lf 206716307161192) (lf 111059801817096) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 18143619751945) (lf 1008908577555300363) (lf 107764488405060) (lf 18143619751945)) (node (lf 12416622745) (lf 8412679162496524402732) (lf 12416622745) (lf 12416622745)) (node (lf 122610379350171) (lf 9371972926716181774420) (lf 122610379350171) (lf 122610379350171)) (node (lf 3424537) (lf 130851279847436) (lf 3424537) (lf 3424537))) (node (node (lf 14966841503) (lf 1026937272601968724) (lf 14966841503) (lf 14966841503)) (node (lf 14161584323) (lf 9150548929844295155764) (lf 14161584323) (lf 14161584323)) (node (lf 1013431976714698912) (lf 134699570495500) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3342663) (lf 7453277321781414592534) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1335431) (lf 3440987) (lf 8191264178321450680342) (lf 1335431)) (node (lf 2885984291) (lf 1008926169741606923) (lf 2885984291) (lf 2885984291)) (node (lf 125908377215173) (lf 963872580610506806) (lf 125908377215173) (lf 125908377215173)) (node (lf 6778806309) (lf 1103492969715548186) (lf 6778806309) (lf 6778806309))) (node (node (lf 9731940485) (lf 837753102634795032) (lf 12349341728) (lf 9731940485)) (node (lf 10994466657705893576714) (lf 1026904284635512856) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 14027415693) (lf 8265042167208377647162) (lf 14027415693) (lf 14027415693)) (node (lf 1949872) (lf 7010456377123196321800) (lf 1949872) (lf 1949872))) (node (node (lf 3556941843) (lf 1026919677798285323) (lf 8191246172719034187814) (lf 3556941843)) (node (lf 1369129474381430800) (lf 9150395803058917769260) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 14698569923) (lf 1144050653250650176) (lf 14698569923) (lf 14698569923)) (node (lf 140204310388959) (lf 5903651734897633214476) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 1269787) (lf 117653516058635) (lf 891817186803892286) (lf 1269787)) (node (lf 855787295844221082) (lf 963869282075590708) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 69825498701911) (lf 9150593986731289870426) (lf 69825498701911) (lf 69825498701911)) (node (lf 3162411) (lf 7453232284685629177876) (lf 3162411) (lf 3162411)))) (node (node (node (lf 2483200005) (lf 3457381) (lf 90170288537626) (lf 2483200005)) (node (lf 29140078338083) (lf 1117015861950873696) (lf 29140078338083) (lf 29140078338083)) (node (lf 56630687948871) (lf 954873077803057206) (lf 56630687948871) (lf 56630687948871)) (node (lf 61029808365607) (lf 16443031590) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 1433739) (lf 1008889888743620632) (lf 111061412429856) (lf 1433739)) (node (lf 24741897609229) (lf 981868287690801176) (lf 24741897609229) (lf 24741897609229)) (node (lf 6375989323) (lf 8412697184591615311930) (lf 6375989323) (lf 6375989323)) (node (lf 2023603) (lf 6272640657369000624136) (lf 2023603) (lf 2023603))) (node (node (lf 954846693886673028) (lf 109960223064118) (lf 7453376411968333201450) (lf 954846693886673028)) (node (lf 12148170899) (lf 7896044227642150830124) (lf 12148170899) (lf 12148170899)) (node (lf 47834326425623) (lf 9150566955237920948296) (lf 47834326425623) (lf 47834326425623)) (node (lf 3326211) (lf 7010510422517748121612) (lf 3326211) (lf 3326211))) (node (node (lf 2214813709) (lf 136348502523968) (lf 13154189380) (lf 2214813709)) (node (lf 69823350956079) (lf 900818886352961588) (lf 69823350956079) (lf 69823350956079)) (node (lf 123710025162911) (lf 9372063007504822370404) (lf 123710025162911) (lf 123710025162911)) (node (lf 3359031) (lf 7674755343157132083220) (lf 3359031) (lf 3359031)))) (node (node (node (lf 188423) (lf 3506547) (lf 7453367395972985421850) (lf 188423)) (node (lf 15369412773) (lf 1144040758518464614) (lf 15369412773) (lf 15369412773)) (node (lf 40136939708425) (lf 1008923970718318646) (lf 40136939708425) (lf 40136939708425)) (node (lf 66527500755045) (lf 134705074077790) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 5435957257) (lf 900814492802809900) (lf 96768029491236) (lf 5435957257)) (node (lf 103915460010125) (lf 8265096191712208519192) (lf 103915460010125) (lf 103915460010125)) (node (lf 53331750412361) (lf 1008916274136809536) (lf 53331750412361) (lf 53331750412361)) (node (lf 8523800631) (lf 101164197412872) (lf 8523800631) (lf 8523800631))) (node (node (lf 118207768879251) (lf 139646432886795) (lf 909823888732012592) (lf 118207768879251)) (node (lf 9002857885867424759956) (lf 8043681230626878980140) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1108003719927611542) (lf 9150548947436481200212) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3211535) (lf 855760901994168332) (lf 3211535) (lf 3211535))) (node (node (lf 4228112407) (lf 1026930675532202056) (lf 14899019870) (lf 4228112407)) (node (lf 175926223028256) (lf 9371846808334429126708) (lf 175926223028256) (lf 175926223028256)) (node (lf 1843297) (lf 1103512759717183496) (lf 1843297) (lf 1843297)) (node (lf 3408193) (lf 87970996813846) (lf 3408193) (lf 3408193)))) (node (node (node (lf 10268844169) (lf 3441023) (lf 7010501426313609642016) (lf 10268844169)) (node (lf 11208532105) (lf 6862999526919656341528) (lf 11208532105) (lf 11208532105)) (node (lf 936859236700815496) (lf 1144039658134208566) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 69826438291503) (lf 16443490398) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1812111379) (lf 837768496066019380) (lf 11006705700) (lf 1812111379)) (node (lf 11879702699) (lf 8486511163792654336024) (lf 11879702699) (lf 11879702699)) (node (lf 15101206673) (lf 1117010363385823296) (lf 15101206673) (lf 15101206673)) (node (lf 16712122612) (lf 114358336749576) (lf 16712122612) (lf 16712122612))) (node (node (lf 1261025489527668744) (lf 1035930175722176523) (lf 108864000032838) (lf 1261025489527668744)) (node (lf 136351858458776) (lf 8265123224305089069100) (lf 136351858458776) (lf 136351858458776)) (node (lf 999920078253867162) (lf 8412697199984778100822) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3277083) (lf 675621314945531924) (lf 3277083) (lf 3277083))) (node (node (lf 4362346527) (lf 1117009263874179083) (lf 4362346527) (lf 4362346527)) (node (lf 15235342531) (lf 8486484157588052852788) (lf 15235342531) (lf 15235342531)) (node (lf 6913040483) (lf 1103486372243030036) (lf 6913040483) (lf 6913040483)) (node (lf 3342667) (lf 12349259798) (lf 3342667) (lf 3342667)))))))
set_option maxRecDepth 524288 in
private def p35788 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4e3e27986a4a71b0da4002538b806602729c4d31b0f454e1e07586a4a70b13dc06747678ece02c29c1c05d02ea05629c0c75d01614dfe15b831aa5974b2c137537d831e04fa9b6d36d0161216e43b885b0d614dc602e9370a6f70e141e35379a6361eb29bbc3f3089d4dd606d937380ba01e29b8c03700e54dbe0ba80db05de0012977c0dd25a70f6c18f400580ba4bbc415879d04da002c00292d2a5df01743a9877125dd4db63b187d790a21f5a96bc01101624b5c39947a790561e9a3f5c8630fd54dae08493268fef1f6c3fb47578eae02c29b4c75f01614d9e182869ca6cb4d4c1f25363a6361d6a9b0c10302ad0a761c2829ca6bf141c2ca856ca6bb16546d9535b811a0a729acc3b707b94d5e43e87cb90ee1f2a9aac8510f494b5604880eb05b64b529a9c8690fc14d46415873aa69f141495d47458e8a2032920d2410bc94d3636986f8a69721f440ec87710394a1697287a28f934a143e4486990d621a23b2c76501614d2640b88371101201e43b8806a68f05c41a6534586620d32919c79f24660c629a1c22126034c04964534181d2084299fc389267b0f74949d2930f914cee954834aa67313cc35153378dba167c38d533586620d2a999c337078a0e22998c0e925c121e643d887925594cbe19883890f9221ec43286f8a65b133c067532b86260a5a994c0e725ed4b0e05b80bd25854c9e03381f302c94c960c980ef04214c5e1989316a6470a7c990c0b125ae1e8298fc8730f3d1ec605887b125914c764318798a637218c3a7530b80c24c2a98cc05f01624b8c0ae531786961c0c1c4484f90f61f2239bc7990e6e213c3405315857a0a7a989d2a90df14c4615c930f853e4c363d092eb063548ae023922aa61700d403952aba5561be2984c0e10e611d6643a8758a60f47d441d530585e61cc2981c08d00c208849799301853e1e5c97fc8750f411ec63d88798a5fb018497952fb812203b405247578eba21cc3ab52f981ae0b1418d52f78122011405247618ec202c23f8c8630fe11e563ca92f2a5eb1e7441587f48e7b1cf418d52f3844209ba978c3ed0a82111a398c0b10eba1cc43d4831aa5df01cc0018156a5db1d64975c8750f554ba604b84c9019d4b9e97180b0a5cb218c3b652e38eda1ec643187608e7b1cf43d852e181224b0a3b4c8730ed14b7e02f803701b605d4962c07301624b143a552dd90a21dfa967d2cf0f294b6e0ec8156a5b321cc3ca47ed90e61fb296bc8750ebd4b5602780a48f3704240b2476f8ede21443cd52d382ae01cc968c769259f21cc3a552cd8e7a1e72965c79d01621cf43b241b7812606da964c22104d94b1e18c80b10f524b16439875ca587013405252c1a3ee1bda95fc4dd095106ee04981baa3f7135c2ee43d38da647ea1e8c3d301920f4295ec68d0e4d49c636684190f8f164429847478e8e1f1a381d2710f9108d63668702846708cc11a86c6a577149c95cc80d0df61d163a2886ea54b4a24941d2a510f1206e10185e48e934a0c3a487c910364ade1c486af0ad94ad636a86630ded4ace0d381c6a563203419887450f760d32957c11b032d4ab6369871aa4af495c3e452ab869a4aa643387b590ee1ed2953c8670df51d0643487410fc20f72408c811254b1d2443286faa5470c4c1ee52a18e622004271529f8a06149a94ec6e1086e150a94dc0cd0bb54a6608d834c8e031b2438052978d5e0d3294ac6d30df54896912802ea5271d243ee52918bca140c419928f9012149a946c8350e8a1f8c1ef528b8a0a15b2944c6df0e354a1e10483dea50b1d24941c7dd07bd4a061ef837124ff1f743dfc87b0f7d49f6364837d0e0549ee364833b06f60d7a93cc80710ee20c293bc20707bd49d6283856c8f6f1edc1ef87410fc149ce43c927190f61eca937c32f069949b6366833b02720d7a935c58b0e1949a621b91caa4cf054c1b8485d90ba1ac2932c4f70d45498e3c3880990d62022930c81b10f61e0a92fc6e70e4d1de63a28778a4bb208441b87cea4b7201492cc87b1035495e43d8864a4ab1b2437f52538e821f0c1b852518ada1ac440f886b10b9493e43d8810a49b1e1c925c86b0f6d492618482b4a48f164421284a8a48b162c24a84a8a487178c920c86910d620ca316c6cb0c5948fe36f83bd06dd48f62818524a47708b411583a285a708ac16982b4a4730604084813ca46f3bfc2308eeea46b0c6c3ca923390e61ea2918c3a9074548be26b81f50aa61752916c06b08a21bc4227522b80ca03bc0c68084a45321443b75227874e0cec1ae5225845a08bc363522380d6134422752218dce1bac2e9521f86b204f290ec06b0dfe1ba43758456a43703bc0f381870421486634e86a5060a485e26d80cea42b163c25652138d761b042ae52119b721bbc6c5520f821204fa906c58f0961482e05a821b8186085a10ac21b016e0852904cb5707523252382c6c90e09158636486e70e05156e2b086bd0ab517c62f8870c8bdb17b438652078d9e097c31952058aba156c37885d7899601ac23a83f308a1174e2eb80cb0ba5480e0f585ef099a1762900c06501e611ec042423184620ad241ec877107947fe35b91fd8b1e1c328fdc6f923f31c648fbc86523eb21ec43c51f38dae1bea8f8c117036947be36c86faa3db145428b802ea3d70cdc1d88386a3d308c41838278a3cf16548f2c5070ad5) (ReplayFast.packedGroup 6 0xa842a7904b22961f1c84a81bd1f4e06140de8fa70212019c40081648f8f079c0c493408a9f153c8a147958c2600ba2a7c26f05421e542a7910b22423a8c81b87c71f0e06148285121844202341788067070a448415187a110ea1eac8988185224a4272898cf93224b0af418e510ba08642240de8f9f030a442a2a7c0672246153c75190370f8e3e1c084816520a20424400c04d027a4b0c1ac835705c11f1e06e82f102ee4b4c985454f8442018404682f100ce0e1415187a110ea1d7c3d59121100204240b281690a9e03743e383db217d1f1e178831e8a9f07d4084804d03b60bc46ea8eb11df203849d580b11dea130c776854f027e12943e3512185e20234110838505461e8443a875f0f46218c3cc874f0e6a076c03080ff037a3ac406e803501624bcc0088075096618d41f3843308b2114485a480185e20234110838505461e8443a87ab1d1a4bbc7c94795811a0bc413782a1100208843ca816f0312060488d88630f460a8c1c29050a2371d3c76b8fad220b03749854f518442018404687a30f42218c43a87350e9e1e643af801100ea4bcc058843308b218d4259845120cd200615087950312442a3cac1e7268109be150826f209644143ca8f5110023fb40df90949fdb019c0f3818702c9200608481c11f4d1e5689882fb011608841c282a30f4221d43af87a310c61e640ed921b212a452c02280e700c2019c0c5808525e6457c31e915508f2456407180b1097245740fa855302d509be15087951002411c90d908f04de11de0df8f4a84df423c1ed904703b60bc489b818b051609bc084804501ce4bdc09e83ab05c109be022806703160a2c86d821d228a039c042908f01c2411c0458fa301fe00fc9d4806106324b1c3d688630e6a1e4c3cc8011049609bc21d8625227e11dc89e46ff8dd61bfa400c2f1011a088490d88011fda3ca481b82bb22070a7c3d088750f560c727f6cfed1eae43560df909ca04304247fbcff7037e06f47894ff79e6607047c94fed84423fb415d82b905163cea7f6c18b05e202341c282a30f4221d43d587a310c61e4c18e8f3303823fb40238f92863b0bc418e4fed9e6607047c98109027a0d1c1ac908100760922400cfed20a2088404682f1051640f415c8801053d3fb6110808d05e20e1415180e704424bdc15b88010f4221d43d582f1213a0c76070831c90031e8443a87ab0f46218c3cc804501ce0184178806703160214137880101ca038485e90c108f218f485a480185e20c6a3e9c2bb05723cea3cad1032086486c84483db01c20e14178910b011a0a2c86a821f057248cc151476da5d61e82150c795054244548a7913922d2415c3b690a70116200407087d290030ae414590e68fa70884177930e8edb022c3b68f5b05de022c11082bb053e1e8443a87ab20411db607782ef00ca01148b4828b03261db48738085234e039415c91a1260611e431e919a8edb0884177828b2622439a150c2a1209644148988ff70116076c1c2810300c20bec110836905461dfc3d187a110c621d43b687d30f3e05749bd83c902de08042d3909522ba03bc0f5821085430bc440082a11fda3fcc7a583692236436c1459136a237035c030821d058a48d41364fed85e202341108fed1fa63c6c1c282a30f4221d43d582bb2043035c18d4fed86d20884046806105e23fb479482bb26013fb61b48221011a0184178838527850a86178910320863fb47a1808d03b60e1402f80d705760a843d088750ebe02c40df81c121123e7c077818d245608440f591252756130c890847922352006891914305e220047e983690442023403092c90f32218c3d1829f057240f4145905090030884046806105e20e1415187a30f42218c43a87990f56200407280e1273e0884030804501ce0bc40328ffd20363f740c98085204211e4137863d2025200617880e726fe4bda3cfc1db00c20da49b0431d87b60c723cad3432345115e3a588730f3e4c5203cc06100f2115c3a5863510e61e5203cc07300f200e422c937723291d769d584b90bc21d7443984e5900213923bfc08b0efd4d0e9a19122a5a71d3c43187ad25a516962d2931902ba16a43b887d9079116962d385a526da0f229a1d34327720da480e53b985f601849e28ea32096411c7e980dd011a08840ef936f2592001481b879902e6218c7c387a326620adc14f5343a77e4d0c891836927723f4a9a1d3bf26864efc9e29122a78f01ac22b53c585f601840459143070a08849e1c2a30f46218c3cc92c8a78307ac2ee47d5a5ca1f529dfd115229e415c89c8ee11eb60bbc045822101ba0aec9875343a086412c794904700c20bec04482bb26851dfe0d4877f05454ef62ec85db277714642c153558d0e1caa3bfd3550efd4ee604582fb06d23fdc74b8ff31e3603741c2822105764c3415147d990561f629dbd10b276b0da47fe47ff8fb61ffa9a8c4f109511e7600893510f394ece07e817102ad4ec60f380cea6434c841515201809648029d7c06104dd4eb626686a2a757039425c80b08ec71d8c05853a9856e4bda9d3c0f90996033a9d2c0f92747133406747578eae02729d0c4f90d494e7e1b492c8a73b1fb43a552a181624a843ae539b864a033a9ccc18904214e5e10885f48ffb0bd496447ef8fde21d43fe5395812a0bfc06753938652033a971c0b125c605629c8c4dd0d49)) (q (ReplayFast.packedGroup 6 0x9bc7e25303a5be4c0a9bbc0b1015e442c81b536fa2b6450c836806d24454db60148264a2bb03848ae5223a246488c05751f181c24bca776c4b3097212dc25d8ef91dda3bf40fb806b23e14d8625c91d08d0712ec3b2882b0d054d0e96f829ea65f12cc7df84b909763f0c7e381f723e13e9e7d383cea4473bdc145922321e94cb615e829ea64b19d4303861504c9488e0709222a62b0fcc9e35311831e0842987c07300663d5a986c221263e4c2e1518381079d4c0e06e915ca60318d49e38f669ee30884176829f0f464c6c7b840afa24602bc97bc0dd057a4572979c2ed014a0adc43d52f186b2013c89e814705be4b262c8870ca58f1364923c3f308a13dc68828fc09edb037417682b922611cee36786c906fd110e39f87b2815f448c39d80af08851f4e15d80d722b1110e0b7844301ca035c7438f6d24023d8c7ab822105da0a2c3e98f3b053e01043d18793049618947b8444384424b1c9648e86815f1cec0b7912305da4bc475880e7008a021422c9247015e039485e920108f242bc86090b507d218f422192fca5e31cec05880e903d24bbe0b78210a5d70f441e786ef1f4f0c443924e59a3ae18f48e144e58fce139239dc0b10e76035c72c8f331d0e035c7d38f569cb31cec72c90bea5bf0adc0524e599cb23bda96dc5f1042d48ce2f78216a2bf132c9e34e59816203948af828b2466460c2538e58a5a71bbc392515f9f4e0a4239dd1230442457c39d92c91e654b2e08481648e77088403082ed011a4b1c74382bb10a20a7c31a87a30f4e4b947cf879b1d2e076408181590eca14ec21f84b31dda4f1c1f383f30e7600f477352c7a58e0a2c1108f5725930aec8ac52c7844249ee3e99158a4db043c938515fa246457c9238eb0a49313c43525247a4464204145909ca447088417682b910f5457e891915f244548ce02780e9244f0b7c052522381d2457415b82b91d76013c05251e98e460c441eb515fa3d2457a72cce590e19044e014811306be099290ec7fd0ede3ee28f8c311019d47a615b9328a2bf448c8aec22122b30bb443d5155902e1d0a8a7c3f3085944f60268147027a029401480ed248e0992898c21f006e0a7c9c48072a24b1f941ef43f787f20fdc363512183ba1f9a88dc07325a23ee2885c1e90421440e37785bd0e4942561b790898f7e1eca825c2ed0572087c43dd30d053d21de3c987a290eb20d42f1427384e6110e97a84428ebb03943ae45a583c616923abc0890ead21ce03092ca90d71b64997486383a64b7a14ec08d0539218625f92f090bf1b2490e485d83a64eca42cc06b274d215e0e9938290ab074c9b7485381124e2a428c2f5260501d602e807480e70174039407780ba01da136c06104d90276044809c853f023414f41a9811606a2221c063088511060318440888f018c223444580c61112138c06104e109d6030827484e70184139415d80be05720acc05f02b1056e02f815a82af017c0ab448b811e122a151c08d05451bfe36486fe908f21ac42e483790d6211a40ac86b10291f0e43587c28eef21ac3bb478590ee1e1239ac8630e691e4e43187928fcf21cc9c0472f90e61cba3f2c7e70fc91f463f387d08f7b1f9c3de478b8fce1e2a3bdc7e70ef520d641b8834904320dc4104817906e205a406c83710191fee41b87fa8f1320dc3c4404390ae010a424c85710911fe642b87f8907f215c41f473f90f61cfa421c87b10851f6e3ed8854909b1f6c426482d8fb620b2415c82b10a5212e415884a90532144414478f90a21e3a399c8750e651fa643a87e88f2321d43c846b190c21ac23a1c85f0d611cfe42c86b080871d0c02140118e7e004239dc73b00211ce639c80108e6b1cd400847338e660042397c72f0021410e1c281db05ee0f1a3fec0610ff93ee6081805f25b53e9e0f49324846b1bac11a4f51874e49ea7a1c3a724d93c4e04a924885a70254169462f8d9618ba1b0c6cf06c10d8e367836284f301a413c42b5812a0ad2118c095046114ce366853288a301ac228416580ce05920b5c06702d505b6033816c810b019404240a5812202920b4c06702d1059e03381668c671b2c31946318d9618c229cc6cd0a7114d636685348a631b3429845378d9a14da1afc6cf06bd0d96367836486bb1b3c1ae4801812647c20dac093036906ce04981b28373024c0dc445380d6114a22ac06b08a9113e035844e8f5706149b547a18dd249523ccc6cf244d153e1fd922288af01a48f442a186224cb2058c0b1234509be070822101160bbc0bb8457261502c6150826f0a9e02c48ad474f80ce079c0c4816481630bc4058874f20863ca4823903701120aec11091028e9f1d3c8a1808b05e20e1411082a30f4221d43d5875f01ba3dbc15d831a8ebf3ac40df8e868e9f42240df8f428163450c3cd81e705e2019c04680b11f0e410c7518f29006a018411080dd05760a7c3d187a110c621d43a787990f564414964831902de04741dd816500563d42058c08d0f36079c1788067070a200411082a30f46218c058816502de062488d40b185e202341c2822105461e8443a875f0f46218c3cc874f0e6a01840ed802b01f63e7c06e80b125e612cc31a8f13038200d40088075087611642288f669e2718d42598f130066004403a843b08b211447dc4f9f9d1a070474348019e8607047cf479b83ce019c0c0879a8a9f) (q (ReplayFast.packedGroup 6 0x3efc9b883c3081b4b5487143c3a6e207a4075809106063a8c9b984b3019e01ac14390ed08ca43e2002c181224602bc0029057081a1fa476b83c30e953b5e9788f289d7717bc10c47e9830200140579123081a3ca417a8221086a0a7c15f903d050e41421e1c2f504424b6498f87fd07860a8a206c0eb05ea088496a903d22624dc415b874d014a1e443f4804d00a23e1c82f9071006e1894235824d0256103221cc6ef0b7a1ca2002c181224602bc00280eb01ea3aec21c8f5a9d774c0c17a8221070a10d41514eb1830a04f2746cf3b037e42023afc1e7273101e60fa8164800b060489182f5044202bc00281db0ebe3d6c01980788ebf076c98182f504421d7c9988fb1006a01e6039874b263e06841514005815e448c0c0800505ea088403c843505460e147ad81c11f621e6c21cc1bf214d10d617a808d00c21e8c97f931b263a4da4039937325fa12cc01c803308b210d431a8f63248e3d9a03cc0af22460604002843905ea1d7c03c90a7037a4b847d8443ba4fe0f7203cc09100ce0bd4110808d00c2079c9988fb101fe00d4039874b25b21f9c39792fd09660f9c21d80cf23360c1403c91a90aa6131c8d2443985ea08840468061070a0a8c3d192ff25aa4c6c98e936926e201cc9b992fd096600e422c84350c6a43ac92390ec800b0bd41108005200a0e1415187a326364dc40398fe500663a32002c2f5265a00141b49169020610e474bc28721cd10e617a800506d208840468061006e4dc43a5876925b21f9c397815925fa12cc1f3853b087218d49e3919a9d1b4b5478d475f856e0b6c89890e68303448c05781810ebe3b82743c6990e49375626384b920e61a6c835475f9baa03c407580f50ebd37567fb8dd51d2e3b5c0f987ab1d1a06f49cc8eb09bab3b5c6ea8e871d7606fc7584ebb83d24c447cf4dd59baa02440ec82f50442023403092f725aa0adc75d829f25fe4da47768ef5094a3b9c02088770c463bea6eac1d9060607a475181e90122375418184b31dda033c77a801325b60b740524ff79fee45cc14690d4a30f181c3165173851a07a40e08211031a3eb2810c1f306060f3a7fec6870ce51cde39b92fc9fef488c8c44ea385ea088404680610eca1e9c9854181815e060407880eb01ea1d7c7514181815e0604770cee11d453be6030885d0ee24b343fe4ee1851a41420c0d123015e3be40c0809905ea08840df8ff71d62429c023838505461e8c97287930f3e3f748108183051204f4840834700760afc124418181320bd41108ffd1dc23e7c1c282a30f464b943cf8e9703ce06041084ffda30e0bd4110838505461e8c98e921b051a3bf69db87fc9df302bc89182f50442023403092f51ffa4c0c8b98ee11d0e0e1404882a30f464bfc97293690f3e12cc74b8067019e07d477c84b9098e3bd434d8efca2e745cc8c4c28d1ead45ce98182f5044202340309329056e0a7c97f936922e6461e1469168a2e7019404884b3019e088417a9329056e0a7c3d1931d25aa461c25282f5051a438c8c491730c4a010443b5187a68607d414691870972460a9a1c7fd051a4ed27fed2f522460bd4110808d00c23ff47708e87070a076c04882a30f464bfc97293690f3e12cc74b806727613ff689182f5044202bc7fe8f5b070a0a8c3d192e50f3e486c78d4ffd85ea088499482b7053e1e8c972921b051a45a43cf8ffca65b076c0ec9004a607076c0e890a6a6031e8c972879ea5ef4ca40528eb1009a06f474652f5815e0c1433952f381a64bc60198072a5bf07dc1e7527b860607dc9d2487b83ee21ea43bc21f053e21dc1255223864e4ca290bc13f028e04341ae51f18c1a19d28a5c51124e102c634480ce815f02c4057914aa3b304240b642a183e6019c150485185ea214497e82b7259a02943a9803100ed02be05880af226d43de1fb842c90f70c4490b47d38c0e19d223bd2f5088902be05880af20a109be8ec84c723a902be891826f015d02c68ad80b122461f4c23b80e1208e08841778f29057621ea23bd0f725ee11da8aec331070d44f60ba822100c201cc3a5876925b21f9c397885725fa12cc1f3853b087e4c0287bc47721ee3bda87dc5910a6543de11080e1051649ea3e9d123016243dc8238f2904421f4a87bc0af228502c6058915aa1e7132c2274f9b86961ed43ef83dc9ee31dbc13a4f6d82b21a0e91487388163450c05880ed1ee109be15e915c81633dc4074912326de02c47cd826f1d4641ac3418f870f563f4c0ba91f120e11a0e11082ed02ee44143a5931f265909be7b880e91f36448c058922304de05bc8e891f123ad09be13787ab0d061d760ba901c8d0709bc7b6915d21e60adc0e880d1016e02e403082ed011a1d7489e90f707ae1c3c391868321f543ce8ae82b71eda43cc89ec359227909be137937f26f647c606880b701720bb423693731f7f4c343a54f9b815e40da7b8d2f1224608849b78f7101c23e6c75193431f0e01349794f9ba5e23dc40b79123244647c4026804f1f3509be1378fbe9ee305bc891936f015e3a8c81b8f6d031e40f47b8804f25bd4bc6891936f01624ddc9818e1f1d464d0c7c387ab1fa605d47b692f120794d0e11082ed02ee44147b6874b207a4c7c0279342a6074ddc89180b124464c0c00b804d009e4c9c7cd817702ea3dea8f8c22123e14dfe0bb8fc09f373db40de8f9aa6f7) (ReplayFast.packedGroup 6 0x20643c34dd58dce295c4a9808b011226e48f788670f0a216243bc08b0112216610381c890a34d7c40f881990d21bea3fec4cd09fe033a3fac5050ae1002603087f50fe24b343b08009275d1f5e04880e9019d1f1e38584a88f63162c2c147a58f6207643d247b18f623f440f0905a8f63077c0ed81e31fad1eae07b92328f4b07740ed90088f2b4e7403a475f83d603dc9d1473d8c1a19ba01ec03d0ead1cbe04985c10b72033c2e2c01d036911de2e285190af910f60f68111036510362bc880085b7077c1b48156854714642c385b70af909be08581e5036502be0d981b7022e15f2055c73d0ee100168a18005015e02ac23b80db01be034c85f91d1230a09bc7b7933105ba1cba137c7fd0f8e3dba055d06d05b611dc002840d087a02bc002912308ee0b6c3af91a305464c0c110806101561a6c137475f85b6001423b840d0f6207d43af477f8c2a1e52151c2a3081a10f63af87ab23090a8e20693030f620a8c0fa843d23451d76320885a887b088403080ab23a212e48ea42a3881a1ec4981822100c20c4c21e81f90156164c3ae82a28c9b193432786c68547088417a838505461e943eb87a325ca42f47ee84b702060da43bf815d20860f2436e85070a860f943f288188f6305bc965875f8eba42fa21ed0a702ea4012206cfc102ee42fa16dd123000a05bc05782db0ebe07a40f381eb20ae3f4c8378dd505ea018404681df06d21ec216dc0af01ea00140b7910b015e001489182db10a2073c0f381eb2346088403080ab081a407c263869b2045103611082f5070a0a8c3d1931d08790b6e0578005224611dc16d80f502de442c07a816f10b24bbc0e781e703d610348b4485985ea0884030808d0ebe073c0f381eb081a46848d284b90eca1e9c14f82b726623d6c14382bf21cd103617a822100c20e1405582a30f464c7421e840c90a303d497742db81ea05bc88582da8ffb1ff47e042db81ea05bc10881cf03ce07ac16d87fd82e6407216dc2f5044201840468fb11ef60b6c7e1475f81ea084221ec3690ff910ce0648210881b4d8480f42db870a040c1b485a50efd09262de85f2815b0ffc1fe86c68157023417b83852641029e2c784a8800b02bc891800501a202b40538e49208e02ac76680db01be034c84791411e96092499882dd05b64b6c86d81e903ce087489c81811fe50926823824921b60a1c89b42499f4600d4048821d04920c0c0f48859227e45141e1c4650c7a01dc96793ae8493087489c81811fe61d7c89b418186d21e7c3b7826c815702bc0c080a7800a02ac05680d1224602bc110847701b6037c06980a71c3e40dc8358f2904923e1c99882b705ba17c414f92db042a1e8c0f481e7031e4c7477e90568493024401a8249060607a442c930d20ce1d2c03b846520e1092682b82491fa61d7c828424986d203f43fe876f02ad029e002847701a63dbc002847701be036c05380ab015a034489180af081a09241e190bd213a1eac1438fdd2102040c01b843c87870f0c8c24249881a001423b80df01b6448c11080ad01a202bc21990a7070a0a8c3d192e50f261e7c7ee8109213a061402692d5014a04f484082b7068e00dc124443384424cc415b82dd053e1e8c972931d0ffa1e6c219872f276e45a2397c18f042a1cec2f84433a3421e7c80d440d800a11dc89180af081a037c06d80a7015602b406884331f2642f401a80ff087b0c0c860872f00ee10f43a58fdd03e64c32397c46b094a42ba21ec22100c201dc428874b0c6a1da4397930d02b20f9c065853b087a4f1c85a443381be02b404891d1060607a442c81e9060608841e7838105461e8c98e8e5925f91036002847701be036c8918221014e02b4030840d214e3e4c85e838501fe00d415187a326364c7439a83e700ee4bf422c84330c6a3bb485a440d800a11dc06f80a7015a034489180af1dc210347d680ff006a45a41108061070a0a8c3d1931b263a1cd403b92fd07ce116421986351dda45e2206c0d10ebe034405680df1dc2029c20680ff006a3be48028e970442029c05580ad00c2469c43b801b00a2465423580770e961da496c872f02b24bf41f4853b0c6a457c8cd4877815a034405282b7094a21dc31291949df30884030838505461e8c98d92e5263a1cd403b879f25fa0f9c22c84330c6a404c776c4cb08a110367d8840d1ef53b8611091a1070a0a8c3d192e50f3e406c3af91829d1b0da477c447788ee02ba259c5110a6111de77b828d230910d62e08e86881b0da490e43c383d24c42002c005228509c623b827083030a3489b4005a24602bc0c080050786414418182f5050e40f49b8840d0e96073c986440d86060bd4046806126e21d2c3f3930d1baa07dc83743c3881a10d41e181cf06060bd4770440d886a0f0c20681cf06060bd47df9370886b0f0c0e7830305ea4c343a5937109650f0e1e1822105ea10d414f8e8d05863d5a770d30d0e964c3a746c22105ea10d4151838120421fa4143822105ea10d414f8e8d05ea023401b82bf1e363ccc081913c8fd30c0c0f483ce87870f0c3f44ed781d64b82751c06703e6033a3f4c7e90e964b6417a92fd04424c7c14f82b705460e04030808d0fce03ac0488303079e0f4406192c31d463b5c0de90c09daf18ec0de868721853a8e7e2932f0c761a6c7e347e9a6e21034259c28721e90f0e18182f503d2)))) (q (q (ReplayFast.packedGroup 6 0x3c92787c1bd037e3c3a988c1c11e694c3e4b280bd017e0f3c011816d126e0ef44c8843912f2081c9818165030a0624049903901223cd40e08f94a61b008c05e837d02c925ce2cc8972a607259449b8023017a05b405f83cf2062259449b80bd004605b405f83cf01660244049879b042e10e44c883bd209e3d540e08faaa0630244818930b07624c0a985cf55037e4262981c3bd132210e44bc92f7840e427a818c0932062413c10383b1077a25e421c8990a5eb1bbc39452f19f5e414c0e08f5885971ed41658350846f08dc11c86c6a5df479c973c59525c7207441885e4a5c302341768764a5b7040c89f52d58b16222a967c08f097e1f9a952c2fb03c61d82947c13506c9491e36d8718a46703d4911c1e9019d487607a81eb019d47fe8ba84692315475626c8454859b0bfc16691d184560ad2024c049010946a633c8b9090f321e443251a78cc6478489486432391469628d855107fe1b1a8cac067232946868b980cf01260e8a8cdcf9323dd1ffe9a5856c80231ffc008519580d6156a80cc4d90e490dd680b90190c763faa1b6c36d0d560dd28c4c469201d460e0298142a2f3194c13c5173812a0c24067516981ba01ca8afc3eb228b1ccc3a651418fbe0f7a89fc05f25c544e62de83d08edb0bb418c876d26b5436e0f6811102d9420626b845493c713444f1503783a64b9c0ad4f5783de0e6418483ce9e67178c4188833100e21a4295852708ba1aa437b4f1ba4961f82701c3c5254937561bd835e94bb47d438b4a57908620ea4fdc50313f528e62cf93371427179441a888093f74cdc29389b9901221fa4bfc25706b923ae2c6870c91931634298488b8a3215fa0a3c10b036505060a3801702810d5644587890112022c0e481fb10420d5478d8a391eae4352445c8eb13f6220444588c91471254e3038923883618b2464ce0314ae375452e86ff142626e499b488b8f9e380c52b8dd514ba022c044888b10461e2c0e5811b0256049c49188c91ea225fc999895291170d5444580871eae396686d90d494971e1441848eb8f9e23ac51c85911e6523ae1aa858d206e292c33c88eb1cb247fc9384f33a06e3ccc525503786aa107c2988fad8d8218b2799c6791e653d8e2899270944b0c241eb49e387f611421aacfad0236278c6ea8a5d0116023c0448f6314720d5481b89fb0b12289481188230f16072a799c8eb1e6644e27b1c9e31ec60d561aa91389ec7163481b89fa86ab42044f1870b227e1af429889fb1ec60d54475513f9c06495452b50819f5a046c7018a570d9244fc475914113f614bc3868e5907520eac3e6897f2102248a799cf331cb1450689f88eb1ec6278a89fc9e3228244fc4fd5141884a451289ec25b1d993eb64f18fad13f645047b1cf632279451633c8a4aa283278c7d689fb11d644fe1aa913da06e44e67018a57226f1b243865131847a3b32839d2550d7618ba1aace0314ae19e4525860724aa1c14316862f0dd6100411e83551426254c91e8923101e0cbc3de834a9ec7022c0448e5907563d8a81bc08b011e40dc3fa9072a06f40dc839c58b144940de40f88091c06295c28285250802101c525862d0d7649527d6c591201228946ea8a5d0a6614447d68a1310421b742d388810e3626e66ea8a5d1372254a809c5990bc940262c485130a65380e6ea8a5d1c06219c94a4e03903a375452e808b011e380c7ab858b206e28e2701c7cb2012292c33c88eb1cb22074809808f2262289424a907313f61c343678e030256248a839d00914961f2c33c88eb1cb241ca898c08b011e1fd483989faa1870cec1d145738b4e15ca833c503100e1492804d00910ce20748618a391eae1b2c386900910ce1f2c40e90c314723d5c43291f50f0a375452e86d30116023c0448e5911d607240fd84f30bee164c38b856f0cf6289424a9066a217144c29b50f9876e0e2a861d0c321d710048c350c3811e4024433881d0116404c87589fb0fea289443291f5100e375452e85250a02162c3698607092a15f4861866ea1db19ec38b50eb9baa2974045808f1f5a408c512858921cf109429b50e38a2214d286dd3a109f203d42f981eb2431435627c85faa18719ec2c98716a17b0cbc85ac3bd06e142be2c690a78a2214ca84ec4250c61423e3e69081a4964d12839c6cd0e1941c61569230a0df164c2bf506b90121f32833c6791496417e303866e93730ef44dc505b875e0e7a82bc58b092a15f2828c8310bc5411e3039043883e18b281ec60b005d40de51290238b3215ba7d6c08b011e14042898faca043020c243501f8a0a4a3c40f501b8d5e0e32809c11b0116022480488670f0a072a804cdd5252a2972802c30907a93fde4188833100e21a429386a90df53fce10485ea9fcb3f5c1a64fdd8c1618240174fd78d561bea7e9c4dd0bc53f4626e85ea9f8f1b2c3864e59811602341d483ab1cb137563438dd514723f16279869c9f870c8c9c94fbf83f617d27d8c3a90e193eb62b88a249f471a1c3924f9f8d22033a7c9d35307bd3e1e43491ee9ef713cc2f94f638f9e248c3c48f5b8256072a7abc08b011e161c2c68a250fea27ea6eac9b910ee1e243f182071baa3d2e1d783de9bab375479dc6870e4d3cce3e78f1b8f1221dc4dc4efd909e1e0a77cc2ad0ce13b86410856e9d9b181c3174e97855a0e7272cc97f12463926198838c9c3f) (q (ReplayFast.packedGroup 6 0x475c25e808f00d244a48ef80672056016c0ba9449086e190c81b91e123621c8ca195449a8922952a2ac65d28a711947e654518f6a0d42245c3ed097a031c061863527e2176c2ec853b0aca122c223465d80d63eea32cc65d0d761962a27c591214d5136035944ba2fa11948c85449a4861bf281ad449206a0704798544983863c9e0de8f26a88f1abc3558542a88b05d47be50e78a22164487354438da61c5aa1fc4950cdd50eea1f846d2876510281bc36905f640daa20c06b239150fea1d943d80ca01ac777543b88c61184a1cc0651e094fc637693f08fdf490437e448b8fde122aa1bc3b7255950d61f6848aa5b7076496d45c581861712a19c0c501860f5a527c6ef284923c64788927048a293aa18c7b506954e8e9d186fca85f05c42f2542d8f6e4d120a5c14f02964b5aa15c1290a5550a6035806708c640540ba90b8a3c70df43824f9b865e3e6a783c06b00ca3c1c3218eeea39f478c8e79254a687031c061806b00ce176c9a185d8a84f01a403380651d8a3fbc0ba908aa84b01ac03385110abd473e06380c30dd6473a8f1c069224e019c8149423018a030c05a91e30432431c0ba889906d246bca1083d6a3c70df48f1542380ca3c0aa10c6e724a9478e8f1918ea68714642af51e3818e030c3809343239f1b9c2ed4e9382e23a4a7bcd1cf02ea05dc7bc51cf9f1a05cc7ed512d82ea4282109c0c3016a084a88fd1cf2256447c31c912ca39f478c8e6863b239d478e31e864323c5507e52e882ea83b1c6ca0dc875110150661de9289282f0f74a0ac7e51105504e3da834ca82308f41898292a81f2764455820913254fc603580690d1a1972485c90b27e150361be8560a2ab1b848aa929ca817140c94e85e32813493c417540782524a7a004c2ef001150161778872a50307640ed9280a80749fc1ef540187520e7a9ffc21d05fa4eba022c04501ce02129fec01b0042009c01691ed0a694fee26c84508cef183433b45798af206ea9fcc1d9020605729fbc05f03c21d92246c0e9014911de2c5848d08ed1cde3218736885710ac0298630a7eb08249dccf930df94dee857937b0f364ee29f6d3ed0f9d4fce9f9812502562b829f9ca8d024e2f9a9f8c8b10256224a485c127024a242a9f7caa10cbe2a7a928c337034e49429f6c8210ad94fae2b69261a4c207229f4c68d27cf1bb439253e58daa1bda986c6a90d564c329f1c5190afa278c2b153e183d245ca9efc495095d4f76302862ca7b70cfc0998362a7b300bc8f6853302620842211c5990ad510462088423005d4f5e1de83dea3e3025c04a91f0a7ab034c0198756a7a7095c1b253d18b26179a9e7d24f0a894f3604b80950d7619d29e5c127253d4f169e288f2a7930ebc95ec6ed25794f1604b80950fa64f0e33c8a50a77f0fb496b536f8b1e4dba9dcc5110b7a1bbc2ae53b7a3ea1c629dac743101a14929d9c80d0e854ec633d8718a7571a1434f53a9812e02543e953a784be18ba9d1c8670f6a4d129cfc34d273b1ef443886faa7333fdc2f25393865e04941a6538b865e04949c0c34d26ff1ef49b9c87123dd3d3e15f82b91e9d437643387b526693ce679c82bb21b94dbe04b809109e612b24b0c5050a4d243e04b80930b122582459c90f112e04ac459490f824e049448752678dca499a997c7bb101a4a7a986c52726170d34818c7bd101d2726048809505c92586289858291ff024404a82e691b305241b842a392c20a8c47f8023017a05940b680bf079e40c44e49343066e025c04988d90fa20e240d38a2b0a321ec246cc093110623645159253834e413a4a3c3ab128d236604b80930a3223642c28a650b264a22818c023017a05940b68959268627260c481852061258615188ff004602f40b2816d12c2269e1be934292c325641d889c2854723fc151874f127b269c4b083b71279269e1d883c51391236604b80930a32171c2c243d987b21d3e04b80951ff90a8e3a788ff0546236449e494784ae0b9a46cc70b012202549b788d905ca0b9c189823d07ba1f7c3da933504ae23ea151c0bd017e0f3c47f802302ca05b405980970122251c4d382a3042e40c40c2930b0126413a818c09101263e0e7978f82934f40c44d349478db20cdc0a493808e9f02f4011816d26e623fc0a4932f0e9e251c19b9253075e4e22929d25327164c349bf538b812202541c28f4d03823e92929c09124a64d867d981c11eb93cbe7878f8f03823cba929c09320b1269e47f89470db20cdc0a480bf017a02441e789a707624d841b88f0f07121f2c3e05033a4a621fa7c1cf8320651d3e011932f0122024c9c5874f25e14c36011874f26194e0e9c18370a7174cbc47f81a726ff0244049937f1f114e2636c83710df64e0e3a38870a703069c1c492530f994dfe81c81c31e554cbe05e802302ca06143cd932ea6f716f42fa536f812e025433c936ea0631e6c01180bd02ca06140b689472062269a9bbc5990ad94dce04b809327754dbe3e9894ea6c31b6419b83b125014d2e3a28526a6871bac3805303908e21fa47fc8ff26054cbe0488093265b414c990cf59263f06fc84f530f8d0e1a8a986c09101264bc2792c79b25e123fe47f930d131123fe98f88ff126e0cbc05e8149017e024404986d9079e259498783710f821f0c3da87e1069a0f7c0de8f24a63f008c05e837702c93e0e7c18f258386) (ReplayFast.packedGroup 6 0x3d06032944d1db53cce0f0854102b1085e163824a803f007c10b943c9e4f0bbca324f19850e18ba10bc06b018602d4a1d84f3042d20462358e6a803f007c03590b88e67077ca20401f803e27c21f8c58b09590b4e36b88110a85007e00f81d3287a0024033806b202e11ac80684a503863c6200fc009018601ac00e801f05a60fc4386858b036a40d21f8c06b038637c2169c06b094e39d4386401f9e6650f4004806b003e11ac0e18f6a803f3ccc004806b00d2007c0e18f40803f3ccca1e800900d6070c00f8f6109360fc200fc06b003e0e54793401f818a01a4032801f056a0b4c167829287e305dc06d803500d6019c02d80730e961d343b492d903863c647b38f4901fa215c42e82f50e664bf41b392cf0a120fc48aa4f33816a004c91380b5002640dc19380a48e67023411087329e0f465450a4ec58d8214da4dbc36910a90276162809c90c316c43f8c82d0ee5041617780dd08ca016c001876102de01bc3f88105088e002c13493188917087413642258e8a1bf2010c80f0f7a0d42004c2250042002403580651db645f4251845f22e90896004858f00420024251822500d601947478fbb08be3eda112c00900421c1c385926b0b8a129c2c884a309ba122c2c9919500ce019400e801328924da40a2837b044a21842a08e9908be403a430ca0b13da28544ce8ff70a5f081c2f5422580d642e47b481bf20d10086004848b0b2601ac00e801321fe08940109449147e50f48e290b908d250a42f091b5117614bc4db4021803a004c2fc858d26f900264f880090916008476288609da3130c02d81e10a82221c001c0dd05de1f9c89f874b000601ca762c06900ce019402d801d00263b1423294631f9a458c894902b0936129406e82ef03c2475c7ba92cf00660a4c3a5835900e605bc09e4ec580d601a4033805b003a004c7dd9157202a4474a3080dd03c20bbc24d84a523863da404784bf259e00cc398874b058a01cc877816f243d2186a2680098042122c035806900ce019402d8ed11dde3a6476284c303c23c1422e863d1dd2126c2528ef71d12218406b8008804301940108e8f00425152112c06b044a3ccc7dd4021891600844f8806b1e0e512c2c9919500d601a40338287280a1a6c32c918b08ca44a481591e10a82190c508518b80d601a40339461093643bc85c9015223a472c8e184c705fa5162783c06b00ca1a6c777806900d619642c9919500ce019474c8ec51e0e150450850ff80d64e748be8463231528fe32e872280431164035870d004228fca318e7493e31c8c32e94668e4701ac03292371e091976231846523b5122e32e848b13e2509423184650b1e1c8c8ed845908be163ca34846500d61c34a3790ff2895452600e8013075604f287fc06900ce0a1c87f90c9225240ac01b80db02ea01cc3a592d90d36478432193fe8e4727c4a1284630cba122ca368723231650142fd4737844221ca391c65d091627c4a12946d28de17d423280c5018601a403390c9225240ac8b180db02ea074c177938d236250cc1e78723071e47848a484c50e6d51be2f79405231d51b622c845f0e1a51a60108e6ea84b1974245946900d645f473a9424a8d3122c4f89469018601ac03480670bde45f480a911d2172036c0ba81d3239251b48ab82ef271a46748f4869ea8db01ac14390ef006e01ac034911d00e61d2c96c869b239618ec9ff546b853647aaa34c06b238d519e035943aa8cb077c9c649f1891619744f8939d00ca3764a12c58f284950e643c934ca84b17ec3869405831e0074009835702794e760328edaa06f01a4a024a5d858a1cc251fc0651bb127c6279848a91e31b64989926e8043008400986cd0d9610b2322d39d2689122e81b88f1091627c423184650c8a515c51b464580d2191489449f1891623c48e78a3f00ca27c451b86631e0927c606380c3284a508c9f885da8c8b473c51f84370c8a190c50586f7149e219452e8a44891740dc032946509163ba422e8f04891723c48e78a3f13e20194a328f03206e01ac200848b246e50e2245c06509363bdc03480651d8a3c14245863d146d519647891cf147e40dc22f846513e250e6a1c86fca8c7119422f91bea8c346d423591c8a06f23c48e78a3f00d6472481b8663146d517e43394538f6a49baa1dd1c508da4722a1cc867100e14aa32ec65d28a60892799c4631f9108960328e8e84470894111873e94931bdc39f886491e3177c478806b00ca3bbc478943b239e01a40328eff1e063b14a1c845d0c7a3ba424d8ef7091629547998a49084a27e2a1cc8f128715176302862e9493198c3328a48a8b71b0435d855ea80b01941495369803a004c09f47fb8ff621ba0a5c207137d0416177805b26d21d94a028733259a19143208105020e09b439f814b10ca1bdc4655459811e218aa20c2fb271923c6a1d88f12882515c81b54258de25092a2bc45f237e476c8ef849b0916475aa20c465206f031c061806b238e4fc42ed86f1268523c6a2a944d287601ac81b944111e2512485c48f181b611ac8e7806b00ce40548da91c502ea12947b4803300e61d343ac8853040e23c44658663118d23c600e801311e226de1bb814491e30adc0358013003e109409c826521de23c433189b6a06f117c23291bf08ca5154a269037219251260c78212a06f473c232943b23b612947ba80d30936))) (q (ReplayFast.packedGroup 6 0x47ba99dc32f26761beaa92c32b019d548e9859406aa4313cc2fb551f901e1dec0bf551d82a6546e407877b02f14e6e195939aaa33081c1008a8aaa2f13c434e55158dce1c92a89c2451655544626e867b0d39543e33d86a2aa1b0c4c350550b848a5426197834aaa0f517432c827b0d41541611e945caa070c4c9c844d589aa033aa80c12b293d53ee19794faa9ff0c4c17053e58cbe4f92a4fd30d293d52661de9498a9fb1e2c3f28207075248c41ce819f075e21641f0809906260b92a7dc23d069553e61039364a9ef132426a86a2a9eb026417454f3a52e14a2948c59f252153c63788654a24b44944415227a44e1ca2a77cc51077a35a2a76c6d30db636eaa75c39d03de06d2a74c32f2675539e05182e4a9cb3d6c77e92c0a9c7498c94f54e18f36156aa6fc6ef0d8d53769a2834d065e3092a6dc20704022bf2a6cc207218d535e16786a2a8a3514437d52a9a5521bf2a63c591298d53562d3856aa9a7032c1eb54d18b3e35faa67c20725c5533610094bea9971f34369881884df09bc2fa54c98762466aa63c4250a61531600489e6a98700244c954c1840e52fe1de919aa01b40341f25051903a4142a5ec02b0036050a0ddc029037552ee197834ea973146c0175365a6ca1beaa5bc32705d152d636f83bd0e3152ce279948ca9631c0c8ae4f7b8b1e3deaa57c3b7269a495c8ae54ada4ba1fd2a55d34525524d32a54c32f088649baa53c6c10d761562a52d2730e31528e0de83dea94307b408881b4a93f1bec9bec8670f6a201c9be549da3ce496c94f549ba6761bf270fce1f284952663db926ea92f081c0e6549582560d42a49c6eb0ab152463748654a91f16642cf8d56a91b0c9c3515451a8a2219aa41c12b2905522e292854308b6178a877c02f0686147628e86c68cbb197487754878a0a521c3fa5489804214a2a43d25b0a4952162d38d88a907081ca40d26f28ff3c6c1f2547d8b325062a3dc3e526a61be2a33c50328cd47fe8ff8edaa8f349644175477840e4bba9a7c127269d4aee28192baa34f469c0cd487990f21beaa3ac6e1108d51ce1db8ccea8e320542a1546f880e48f2a36c7df24ed51a627785f2a8cf04ac95dc6d72575517ea2f91eea8cb203c3de926ea8c70cbc0959380a8c3081c8cd42638852098c318545983ca033aa2bc327249151563318daea89b18f4524544b8f9647aaa24c3b7262d241e0048906a87b096c317543b84062b0aa19c12b2853008429549cd80122732a12c207038d50160418196a7ff1b9c39453df864e1a929cec4b90e614e369ab8718a6fb4a5c29353618da61b645d54f4f9c52178473f4e038dbe380a089c10902253ce67a78f38a54b0184952472f83e21cba0c0c2fb0301027601d809ca6b7518ca3053278b164f7a919c303246515ce2838572853b0bdc14e4a3783e228da2d2c1f10b4945e61879178a6230ef494451e983ee47a23d5c1eb0f55217602f885c90a7034c42951c58676471208bc1f1022d10360f8840c84630c1c118404f809e099297ed2c112f54b3e14686a0a583022c0468e48a507136c91bc30b019d489e35f839ca43f1d148f951fb8116023c28085130ae2287a8f0c6dd0e2d476635e9254a38b0e9c1ce51c38212005c015944f085946d619d83a7073d469e0b591d90339462e2e3888aa2d3201c2935157a6c24162391c723262240e287fc58d0a6543ce37086d70dba370232ec65d246d43be32e8f04a01f2f640958d268cbb1974a1d45798a9a47ea08bc1170af13dae3b7815a9ecf087417d826c9e83144c2bf414783e2051a06cc0d909761d5a308c611005d292636992c10e2d28fe1f990f2946f134c2bd85d89417044499349f18c26124c33749ab806a45a245dc1f307ad08a61148278913f0ab4170488980a2029200fc5ff0cbe2922004c067003e002444484652055222603380651d311d6e3ad87930495221e28285248b8b3d9c43745b5a5061c5a2d2c57b0369086e0e980e1227d04169ad87a725c1002600f8a3f0436007c232845f237e007c0828009043605cc032811b00ce16940cb85b51112116422f946908ca12942f690c900ca046c033819702e61c8c2e29009110e227c1d3890a910f030c00e838103651c8e0e181bd1e5516d62c98541232a22d22d2c105003e086c00481730bde46542d288b50a8222222d2c009020a17bc8ca81fb0bbe007c10d817308ca03f47a0805b1112078426185411e661c8c443899d0ee620b437e85b10b6a21c43f283df07ca0ef41df83b701ba1692444c01f08ca477a391c5410e450416004821b02e6007c7a081051112164c2a091950e4622d2444c105043600240b9811b00ce01948e788cb2416065a082c01f1ed6282c03280090236019c10d81731176065c0fd89f128c6126c44486f508ca118c03580692252475c25e83ed28ae28dc21b91a70daa1a6c37b916310e204143f289ab03be0f7a505c5930a8246545054f6b93e2007c10d800908ca118c37e886f106a518c2528f75038617aa7b3c8350bd51c8e1be8a1484370194004821b1d6a007c3918f0508ba3ba425281c31d11086e00f8a3f016a002400f8f671ed6086a806c8350fc53dae07e80c300ca00742ef85ef1e06078426185411e661dcc41685b10aca06d475381c10ad23a2424f8ef69ecf0194004816f02e23ad47b0c0c3016a08427a4c0671ffd) (q (ReplayFast.packedGroup 6 0x59cab43c1f7073d2c8e1de83b716455a161db8388ad0713342ed568187622eaab3fc6592c32153ab3ed3bd0b010bfe17f83050ce159ee303945d0d0a0b34338567985fe0ad2872d0e51eb20b148a6416783da059ab3bc33b06bd59d60f6811102c959ce1fa802ea88b59bc7ca94451d1d59c607e8158acdf59bc74c81771fbd59be0b881731d695636ac68c688f6f1edc1a555fb816e57eab0ac7cb10b6159c1c450f3a1e65852b36d04d07b640e2b35c4d708a121568648f0522c640ac42a9128a17b1b7c85e566999ae0ec46425667876e0f7ab32cf1b2669598e303905f0cea08acb2956619866166461a565f88ba3bbaafaceed27f61a82aa6d5f52a9a359a844d509211242f29c1c6d327064a52b22d62f2c8959761db8c1aacb733242cf8cb8acb3594c82f565799e60edc6575655817202dc1ea4ed588c211b476a56538cea1a2c15a5651910e2dfab27c33d067e00bab26c1f50335592e0658450ac932e245c1859516f947e636991f8ac8f1c5c38e86db19a60edc68d45b58da616d2001c0610005591664a83c51875523e2cf8d829ab3523c6ac5357876e1c6c9ab838a948b29145168595143546ce28385a7253945968b291b307b64332b20c7192c821c5ab21c59314915906a5a83b718461664610563f8e3a491c6d485991b6958f6658933517d94e361db938d0715307e1db83bd183d58ee8b5914d07b6427ab1cc3b7070d58de1d88ab69f573b4c7d58177213135666ac85a71ac52ba65748af50b4e2baab1acafb2c67165457946f38de61b1ab18cc89078a30bab17c3bd076e30a2b16cc5b196247ac67a562b876e0e1c9ab871cac5334242cc8d10ac4f1f0c43f5625821a043c36355ff8da657fab11c1e907a952c699a83b729615886198832f1845568637c934d2b41587e39086c6ac3b135c242561ba3ea52d21a4c3490a515866378865680f3157c03c8558ac2f336c61681531571585636d8d94ac2702e405b83d6ac2308f4147560f87e6114ab06c4f90909582e18183d6aa4b187caa147fda7d24af4a9283cb0ff954969f4868d257a170435083cb2a495826af4835cac0f0ef41ee56058a0a140c67b560390fe52d2b00c6dd26921c5aaffc6dd0dbe3192afed4150e3144961de912529691ffe36e85a70a0e1ffc38b55fb81761772afcc3cb0d221c9a5b5c50516d557de33c8b1eabeb14142838d5eabe719e45c055f189ea139c06746118d821454ac2460f8de21b1c3078610a6a310649a855ef882614daaf6c6dd02a64c449a4d3490a8957ae403951090f31b4c43c53cfa79e2192221c245065e110aaf4c25104ba00baaf3c32f0dbe211aadac68d27d21a7c93d869c820b0bb4082530581ca4c12aa1c6d92a854afe2ca9051257e56d2af2c68d2a2d578e19584fd0d4157869278864abbf40c429455b7ab6e1eca9d9d3b30a5157763b188290b61576e36e85070b4e1ffc38d44438dca110ca8455d9865e04a41a64a1394261c6aaebc6a90ad9575693c8886a83f507c2f255d3a6225746939950895d316642cf8ae8ab131664ac455cf880e221aae6c77b1071572e94395c99e360d32ae3c7b50ee957160a986e50a0e16549af95770a89570e26985d4ab6b56d494555c18b2a1792985c129261556fe05d85daa3f347e437d48518dae214295fc401257d56f63768726aa2320c443e9510ab77097c31855b98b321b4c40c881f10fe4ddc956819f075e46d2adbd2590ad956d640f95b39012221aa88c6dd0b3e5442512c3a3144a0e7aad8c6db1a65548e0949522862b0c5c18a8762ab5f1134a7855ad8ada56ae2c98728ab5308241f25243a4861bea9bbc50526ed569e1308632ab4b0cbc36c836eab471e6c90255a18daa3052acfcd9f0a0a35ba455c0091155567603280670335566eac8839cab331b4c36c86d5190541469af859520a151c6a388832ab2f565c601859517f1565e2cf859917dd56561cf83a1012a5642ac9c093012a0e82a6fc51129bd56461a08343005d563e36c86d7186156362838c5eab171b4c9cf5297a52e15b294cc5010d5e4a62ac4c59f19ed505ea0b8718a3c3169c8f055878b4e510aac2c65b0cae13642275583a96a0ef4a0b5299a53214daa6ac50729a956063ef83e4aaff4ca4240557d858e5422abdc59f1035524e2889492aaf3150cabbc815103d4aa69548350aaeb1664ab9c2070bc955c610181c6aadf109431654d18b325342ab6c3bd266d55ae0928201293155a66378d09077a36b2ab3c5a70b32362aa3dc20728f555962d38d86aac71b0c1ce5561a4821bea305c60b04a618baaafc5130b1214c212ac60b04aa18baaaec6f10d8d556e08d9008aab3081c9eb555780ae5556029853696d7141c5b547418e821be2aa9c3d70739554633d950caa9f0ef47cd554d8a06360aaa5c1290a4d544638b95110bc555262038524aa8f0c9c9d0554580ae10b2aa1c32f10b64a9aaa0c129293d54fe1039498aa7b049c549553b8d661ad432a553989ba1a82a9bd30b0a5554d62cf8716aa5f10dc331952eaa6706bc1e6857f0d7a1ca2a97d52f0df554c64218864aa5f21b44248646aa5b17fc37194a8aa570cbc371873ea07b18cc317842920794a8e1d792a2a91733bc33c8b4aa6cf4d9c3524817906a205c40686dd291554a6a8482c707b9522e281859f29155196a32929eaa4f0a2432e54e9a9d2) (ReplayFast.packedGroup 6 0x16e0a580c70186176c4ec806b00d2019c1e3805b0da64a5443291f50426167c99b9423238e449c8148fcb2e120bec29f944d01fa077c0b9815704463dc2109c05b078e052c06380c30bb624441098a07201227b4b7d949e84270024035806900ce01948e3912720523c0c7e585b510f25134262844501fa077c0b987f32452056202dc3c70296031c06185db00ce019402d8a1506fa22d4109944480b72764035806900ce019402d859f0dba473ca1191c7224e40a47e5888d006a14fc0b980fd1196065c0fd83e913fa402451385e5106220bc40e91f50446479c9af933707da1a0c3cf43e98a7e1b742cf85e5106220bc40391f5044648f499b83e90d060b6a1e3c14b00ce01941e3819703f61dc41be8a608ee300244f58a1b13b201ac03291f310ce21bc40388350bca281c80496f714050f1e06180b500ce019446782192889052e00e8013029624b41e3813d1436046c1be8a610dae4e7c197895c878f052c50d80c70186176c4d1918e829700740098145018e030c2ed83c7140e473c0a58911142a25043b8811b255a514c43e4771ae1225020a5c3c7140e031c06185db0ee2031c06185db2846473c05a80670296232c81481750432431a0a5c0c70186176c0a5918e8fab19ecb85414ba39e031c06185db13b2063c0a590c68ee31f5436e811b018601ac0348067003a004c8e39127205214fc9e7813d036a05bc83c8fb90ee24b3443c8f6728a11f563ea89d8878f276406380c30bb624e44cb83c70fab482ca6c8900878f144c4ec83c7239e49c4a6243c78dba144c2c4857f033e046c061806b00d2019c00e8013238e449c814853f279e387c09e81b302de0e049cf8879066a0bec0ef82db0faa0f1a4cbc9d91222046c4ce82072932250249cc9d90a26002493896f08ebb4c44a0a96668c6318c44cb91cf124e271449c89b1239e1b443768a5512ae0cbc8e789d900d2019c0a5920b1fbe1794845853f0eba20c24d8c631132e473c4d84939938a18c44cb80c70a76030c2ed91cf14c2276449c806900ce449c8148a452e1e22024e2c6311272265c8e7892700d2019450a86ef12ae2984a0c94112ba5265e318893913b20314061806b00d2164c4cb8f070dce1ba437583d72dda284450d83bd233a445c31e91b0932f265c31889d90a765bbc37689c50a823fba4e2c63113632764035814b241642e24d1c06b00ce45f42a08ffe932f27642cf8631127201ac03486e70dd2296c4cb837d232245f431e910c932f27642cf86e712ba14ec06180b500ce0864b79820902a63f7a49cc9d9137e473c37386eb138a167c4ce4631ae26240489685930da21aec4d19195133a24e4a74823d0df6219c403832f29d24e7c08d86312012265a318d23d0802189c31889b09347164c4ec806b00ce268c2ca855b13395bde91e96f70bd55c562c99194ae27276436886fb10e21f944378835040e0f94a81d5030bd55c4603580670ab62502b86c23d052524ce1db8932a55f0ebc9aa512d93b21b4437d886f106a55ccb8686d100ce01944808939065e482c957939ea00326741de89409dbb40048968edcae1b5c4436889d92e1a1beab88c9d90da2228c37d886f2e1f20d4ab9570d90de20d440d570b891219bab84c06900ce449c1b49028ae0f1f2cb7e56d58d0a5b52b82c1a726bd5c0e9a281bd2df95c06095926eadff041c07e8526adfb0cc41c456fb8256046c80489ecadf3140c2a1544d8c8651329e7c87906d24f3c8f94fef94aa01a40338fef0c7a40aab7bc4012deb137423f4a458da21c6c1b48956940f2764522859f0b32281ab79c8cf0b3e22d2b78c9d10b3e27aab77ca610b3e2852b76c9410b3e2572b75c5910a615ba6095852aadcf1bbc03580670a32171c2b149d98012276403580652dcb13c424256e382e605c475c56e186621cfab6fc06500ce084ca2296dd8026007409e56db8b121c328a2d14500e95b663748700a6974d2c37b56d7866e0ec41b74e9787523a5ab6ac06b00d21962b69cef9055a558a3cec21d0f3a3d9ab68c58f28d15b3e0b896cea6a316449a8489f8752227a04ec0d701393a4e2c38e92acef0e9cb3b537b8b1a4dea940c1d125015b3e0e99670a5b7022c96d547fa8fe4d12ac0c2c905965602b66c32704ae0a62b65c2c726c95b262c685faa617501c198930aad8f080493156c5808e02124bfc3ab12fd5b0eada92bcad8318b43058410ad7f04ac9a256bd87561c32b5dc5c30bed5ae695996b7a49a4d12b5ac11b21fd5ace7c986f8ad630cc4b57c125273d3e7e3478f9ea4c71414093852724c64aca182c30524395726ae49666a74f18149d356ad9f5e3b6c0b98ffead57166494454419d4e416482294411fa95aa60488097095d597e04980970b054d6e9ad8ee92cbe3c12b53d1df238e119478156a5a31e15048be56a3851a197208cc6bd0d7e0462b50c4292b4d5a7e3be92e527f1105e30484170c5943ce36990f2ad3b1414294569b8b2617d2b4cc3b71529523eab3948f1b3d59a6b348d1ead2f0ef45cb569597ca221c5fd54a5876e529499a56938d160bfc3514f798d1619c2749c5b711153a2e7bc8eab1d263a2ab48c4371b315a3e4438b4ead1b1a14338568b8d561c6ab44c2b922b91476378851ca25f08c4b3f50d9acc63b327a3c093012a0e8a0ddc1bb05693ce679c912f1e8e0b1486c5673812e))))) (q (q (q (ReplayFast.packedGroup 6 0x99249bc3b7077a24da75fd0550c7a41020b2c16506fa5e02453c3312b91059605e80b304220054011813d017a3afc0b2806d2cde229a75fc015004604f404880931f09229ea1080bf017a024404988d3113a0f5c45383bd1f053a7e31d863d2bfa05d48014e9d80ba025c0488087012a024c88090411e7e44547f4911321a6087c0698033020611941f691449d0b12f49df4a5f8342069496b49bb8c7a3bca0e0c1c11e5925563da950887b34ea41ec475ba06a3c3239bc091012a3ce21ecc0bf01660054012873712aa25644dd808523e2296413c875b07b2270c52f83b11312430cbc18e8494bf024404a970f0516297a1ecc0bf017a0f640488015012a00948618e9d04ca0ea41724e9da1865ca23adc95523e2296405f802504f202f401189bb02ca25641448327051a270c74e970f079e430c3ad90e10c7a434274ec3b11312430c3ad8fe306d24342742c2652e5126ee4aa8a51137647c452c4a5f85c63ce447949bb8cc2020c4f44955a79a495239bd1f11dde1d3c74e863d2f0a297c4aa86df017e009413c80bd012e02440438095012619ecba980050d8612f41eb83a5137626041de95fd1d0a3a7c76581d101aa0bd439b4e9d817e009413c80bd012a024c75f8e9d2ea61b0c1eb8ec1074a0e144b28937077a2642bc2c097012a19cabc1c09501260ea41d050c3812a024c1d390c28cab1bb4346860d0ca95e069e68700a9af1a1ca6b8770aeff278c77684ac9d8b16442128ec521395df6015851f03671ec40d9857c85a30ea41688303074607bc0675595805e06c4aca577b8756095c17057798b8e4b4aafec3b72bfa599abbbc335023e0d32bbac3b70f3e599abb9c7070bf55db66ee976d1cf94d8e9b18852aee3164c82b576f891e19babb6c4631ced50c641e94310d5a18a2bb5c6d926265422b61d6c315fd543ea878716aed30bbc9d7576782563492bb2c483094a1212bb1c5ff2a555d8636586c90d9e04ac607575f83be59c2baec20d0b7e17d2badc6b51ef15d3e36c96b2ae8b173c7434911ae9e5d1435986b71222033ab1ac4ff2c695d660958d6eaeaf04ac69457558d6a5d4e04a80970ce95d46565812517a1453e36586cd229d5d3e35986b703d6079c2ae574d95220914583574b8d221a7aba4c68b0d3d5d1e1de8938ae8b1acc35b806700d6157aba1c6850d3939663838e58ae830c1434e573f89fa1a9227dc4fb2c6b083c2fd4ae995d258d4581573d8c1a19c292fc69d24be1a7ab9dc60d0d2619c2a25d44b0fbd5ce61d891eb07ba5cde14d94feae6b07dc2ea57338f62051c2be5731855248c2b97c0dd26e15b0e45f89d92d855cb608d90a6860b136c182572b8dde1744394572985220a4c041837eae4f136c269873cad0f07c4b4346578dda1a4c32b57258b1615f274ac05d1d295c8e199834c9d2b017c0318e94ae43017406e82ed0ec55bceb799370adb71b34b6d525faa2a49ec92f571f8b32510a9a4c6dd26921c6ab8ec58703693ac628890a70a620154758571ba15e1634b8cc0550a6116961e28337070d045615683a1073a1b0c08a85a50ce95a36306968ca46b0b1406b9234ae2f1eb418d40a789e6029ab89c6850e793c860e181bd1e415c3e8b3863d220d09ce31e82fb04e5324e68e8c93078a30e2aebc0d300e950562658454a67b47ac1d8933c9f2316648fa92592bae1c5a7c5c5910a713e063e1881506e23c4635785469c3350549eb4de38be603dc2fa4de19bc638640e18de09bc707040de8de29e1b3e0478847af8f5e3c327c2cf151f1206fc7ca4f819f2206fc7c247af9f0206fc7c5475b94a223cc122892a807700ec162875b01391e3e3c787aeae1b3b6c0ba8ffeae1700a409e570982060562b83c23705695bee2c685f4adef08dc78956f3a6f20c62b77cea702ea3f52b76c23328815b7e753846520f511d623a8a3e9d63042475856dd866e0e220d9c1f103653c8e046808b1e4518ae31580568edb087c15c876cac2303c435243f7805a00ac1a283f682cf2a2c543859f152504460888166ab5705ac0b480b7002e0212268c4d107f64f1aa8fc20704062af2a7bd4f71a26080c56454f7840e080458154d980be01841b954698cbe192aa29d2e50e6a1424b38544d892a1ec2a11c5870b7215fa9e7c185267704240b4532f83e605aa981c1292825487e90f923ca5ef188ca74405780ae0992896c3790e09431e361862e87f30ddc1fc5089ac9e00bc097835ea06713e434e4fef874e0d8a7dcc58d28d13dc630686c69e83097c76643f984be182c903862f06c20fe402a812f005d3c1e981871a9c3f547c2954a458b2212c24fec62d0936594a4f6c60d0cad2716a7b86890cdd26c6385853293470cdc42c83b10f06213c1c4499d8dbe42224cbc6430c7645fa49cc6df20664a22488c75f0996156239cc3eb00821ce2183c095060e033a220c4bd07da1102451c2b5047219ba446c6070ce11fce343869e8f3f5c1c3ef47718d0e19c2262c5891e810f1e189961082e70f1c0b988b500ce0194b6e96ac888b1b64b86933a878f0dfca10805a82e7016ca1083c713b205cc0a980c3016a08641bf92f711450fa6886836922d50f1e033837f1ffd088e997934484270ebcad54173adbe22620abc13d2889052e3068ef8818f1b74819933680b7031c06185db13b2052c02d806700ca0664b5696f3231d) (ReplayFast.packedGroup 6 0x19b42565635841e17e2af5c02b003604f2aebc127024a2f8a26ac09700d20c3c26a55c989de48326cecd810b3e3672ae1c1f12b8510d621a9635019d56c6b86909eaabb1444a63553d82564ac429555318b16543636796bca8e710647c55469883e3eb429a53cd86ee5b329e3c6bb20854f161e2833702a64e0a9e1d295077a21c48fc87e50cf654341ee53bf855a19d29d6c02f0c2a0acc9d3c4950ce906ee0f281bb229e59da992c25b28b9488e1889222a29f042c0da4f8f81c2453a74fce9f1f1e410207ec0fd262f0da43ce5221891e1cf27f7c33b1fdd473e1f9844e8aef15dc0da514f85e61d82136c36904d9451639286bb0cdd09ce00d808484e30da47b3400f86d218f4232854104e6003c138476f89b24f1a0b6c1f302d909d6110836904ea1dbc9fc5135811a0bdc3b0400b801609b288ad08f2df93a1e0678f9f275a3a1a880c32b0d4a03cc14c50d3a1a62c22870c7190da658fa869cd7719a2498c6d350d199ea325c9318d0aa14b0c9cbbd4fe3a7ca54c47f1505da8e6345a66acb2320ba19e484c4c93992633541d88c82a13331fc68c83b119a1417633c9055a0aa30dc1e28c90a0ab0ef41db8c24968f324c1de83b7184d2c8e5918b2516720f145ac4b2396462cdc1d88b468a9b15342a88232a0833a7cb1b8ac8845308a414c4f8f9f1e0ef45534e9f9d3e2a9281ad70d213140beb229668a01b30d41e28c8e9fc717fca344f8f878a3a7a777c3a91ddd3e16679812b17993cfe74e8ae69e7303948254f2fa4521ce2796c0e120953c7e3b592ff053939e602681449c8b01540a2498193020b9a0c0c21d030138f671e863b0c7a39e271ece450c7238f2787c2f725413c36028914e9de75db4230846d1ba527b634289ec9ddf48c40f7839c9d9708342fa4ebf83e215dc0db4e9fad322a5a74ec12b2a7928ee193823d113d158e2b19254946b19e4203968e9447299c33c8a9e940f0edc1de8c2293ef176446680ce93cb03ccb6247ff8cf22d222b1c563284213cc3ff4947877a5972476cc5b19620ec467a48e99976319c1d88d0085ff0bfcba447ff8dd61af426689e48d130a1c76645638d92158c38686a50d3a1a14382925505021bac36886bf128e23b4344867b0626164ca1091e913ee161c2ee81f12d0e1ffc4748d53189a32946a083b1034e3afc82e47ff99ce336c6438cdd034e1ffa4fbc6c90ac61c3492a858b2441158e2b1869d0d124d9c3529255279a487437586bd28421c2c2fd89e5a442176c0f8944c91d31c5c4f288e91105279660d9419190d276e36e95b09373082480685e4932726e4443497d8cf22c9a292d5eb0a49251e34e868511da1a94b51870491db42042a892548ac70024a1089eb0ac61a944768313127e50644c9456389e6158a476d2550b261bfca1086bd20ae00244f589d10b4e27522b1d42111da473c2c989d900d6019c00489eb2de216642b1851913a923b68e785930d7a1bac82b8a06915f081c9594165a7520592161c5112ab905960b282c30cbe22bc04a86792d1a23b2457c09528ae22ba161c2c31242059404b80952d1a27949a889da91d31f949ac48afad1a2792161d0c312fa251c47488af06ee02fc05e8091012a26d44a783cf076244d41618f5493cb05944f289df0cc629324edd50113ed275e28281270a4d22be74e88af1432275a4b4d1ef24ae47aa4a3c091012a251a457ce9d0122008c00a8093115e04f439148af812e02444578015004612b42c8813f1d3a25a24ebc09112d3024c39148af9d3a059427888af13ae199451a8a22915f4dbc27889db21863a740488095012628ec45789690406069c8178f1f0586251c46f4a3b82ca3a7404a86630cca28d4b468a4c946b0244011801501263a7c09f87238e463e124edc16513b6198c3328a3b274e28d2760c023002a04f274fc591084a5aa2259c41f09653a7605e80b30421260600a80251301386623c86a493cb0594332865f13c9299670c93109433243c0118015027d2606193826492cb025c04884ac82cb1d3c9b78165018202f404b809312ca4ef42c585d892cb030405f80bd004e025404989372ea61b0c35d860d278e157415183d7074924de3609752919b030405e8097012659f2426c27d05c51586193869e87b349742b84165a3e2059486180bf017a009413c83cf07b226244b2898106f215844c889372e1d0f660b283d91d82270a1ecd1f1017e009413c816521860a8c1ec80bd0166024c1e78ecb1d8225641d886e31d7e21341bb88cd1dde3a7474f863d14ca400c0a981751432429421c82189ddf05941bb83d900da02f4059809104be0d64528866113d2583410c8f2e909b02fc0b291f1004a09e41ec806d052a097c12b884c9d9705948f88a591d830de4bc04677812e025433b484da78623ca39bc0330cce575c426875482cb0f640b28737064e4f12495c31326791cde1ec81651386256404b80950e6e0ef47fe8a648e6f0f640b28ec10d4a24ac1d480bf017a025c04a8ecb0e6d24ae385892b12b2270c05f80bd012e02440118015012a024c4c483cf07623bbc171823d262e069c515890f0b0228040a287ab02563c3c7c74eef87621cde04b8015012a23cc99287369d830f640b289c312b202fc05e8015004a27244798eef13120f3c1d88ec10e6d3bbe04a8097017e02f404983a11d973ff41eb4ec1a752)) (q (ReplayFast.packedGroup 6 0x342c57d81251f2a4d1484f81410f76144446494431d621de424d84a5027a3f7c0bf90bf1e6a043406990cb2cd25a0498c83b12ff14a5e38589310bf6171c1d485bd0b7e06dc25a83ab056e325c55b8cc30402049481c8f950346050428888c92886126c90084a5027a42fc75a8f35021a034c01990cb252d5fe61e890a8ad030bac17883d521514a5e4c8898d13161d5c17595f0a1971c2425e84c12172432c32685d69263171c2de83a9075612d42df821101d224c455b8125252e1ef4438968123de5fde37f8cd6ad0316f4615407588b201d294bc5bd075249bc6155239838e1e1c3c1924b24b24a5a498c5bd0bde07ec49897ed2d7235a4a9e8401241924c60fd90af02360cc42ef96b90dfe36b4496d63f273d12d62e3853b07560ea4b4085930b7e16f42dd81b7179e300c4988a93177a24bc496820124c6069c5f69039288642bc05c85ef042204f408d9239243a0f5483a80d101f65e7c9598fd5209a41643c182f1076a496498c84b50add5a062e383ab07521c2cbfa85f5272e07a4b958bcf18062ef40d3968120b14e5e6f19396a40b144490288c8ad3707ecb4d4fe587be1f7c3f087b510d23f927c9c2011f253f5e4b081a7100a2034427886f1fae0e22958d2b112c15fd63858de30bea5fce0f28210afe35fc4093812517d55fc6572812b15215a06b408bbcafdf2eb49998b98afdb049479f57eb86260b8abf4c3b72d175a2cb4257e781b61ccabf2d25723dd5f8e1d896dcafc3081cb334fe19f325b8c7f057df8db6081cafe443d8e1610f2beed6b70ed15f5633d8560af0304ac55d518b9962540466b45c98256049455545c788ee1c2c1d483ab087a1464b2f86a70b6e1724bc08fc32fa910f628c85c7087a462abedc71907ba5f6633d97d786261a7abeac6a50d3e13dc05842358dd608d4758855ea46b0bbc10e923504d95f4e004940eafa306f4b33434fa0620d3abe7c3b710f14266a808d76a0ab415484c57818c624d0a77ed4251dfa406221ec6ef087a1572837c19f20dd5de63439778a0330edcb7e45cf8b9e4062bbec5070b4e150aba2c3c5266d578636b85070b2a1bdcaf08542ae431b643698c66ae3757fc3728c84ae13523c6d65647826204dc01755a38b1a568a911c0f72445588e10497c684db0bec13655358dba54d2161c6cd05851246248977c822b0ea408a55ef811a5c8275dc1eb1d754c7698e92bca86b12f4a1a55c38d6a5e0232bc5912bdd18ae3068656845f08bc31555b58606588a183c069060d43ce38790f2aa671bbcba24f2381123c8aa21c5112e354c16a219646897712ec982552f8dae54ba00fc6d5003d4c769f895b48227005c08952c58b9a54ca91bc3f307fa14da696cd2d1a82167c69c522590c259c251fc54f147e12b214bc66f0cea136491b422984520a5a2bdc57b2b853e9e02992248fef0764b84475580c21d547d3826b25891d563fb875500e50b6e0c889e480174b9498e800b05b55f36029813c94bb035c52e457783e2042c2bb57cb8b1a17cabc0c6bb0d865e02be4c139214d5f1eb339353252950762cf941caf8b476493853e3876e28e2505c6eb0b8e462c9ff8a0b27c55f0e3e1836ea9cf167cbdf439b8736539cac857c190d24f92920d24123e5121e243931509095efe1038a64af7b0cb442d57bb866e499abdcc40f0a615ede1009666af6b163c7d857b387625b740de919aa447133c91157b18872488c88155a3a15e1444ad188c8af43049c95d55218d9a23aa799c58f2a411fb6bd0845707391da609581c6888f10b4028921482b7069c6d6400d81a600cc039874b0ed21fb4044805d03c2130c7998541258a00340ad826b088d5ebe378855eaf5b04ac67a57ab8b9a451234cc0cf0b961a648a257a98d261cf2ba0d7410d494c8e0469322ab4717ccad185f4af4f157c084807886e7054c1b957a582a6571abd1c267247d08ee159823aaf430c3413c579f834e08041d892b31dfa5b72525d2b314965702bcec1a72db95e6e0de8960a4ff49fc1b75799875e5b729d8c33710b51a9e28c90568693201c1a4885a8bfb17f435393b10ce15e5e9d386c128995e5602f805d02f9437686e9294af27220c38d5791876e4cdabc7c77f0ce94d2e28186d726955e360ba8e88af17106c3195789a55a5e1e43e92b78f96207495b49b79f663ea47be8e8f1f2a26dc7d054bd80aa52f42164433803200a409f40b9817210ca81ec029005a40f4216561180aa43da5f4d61101092b8e571812702562a3a571cae3024a2fa27d3c4c30a82111a3cacfa70e511db61d883c519cd0e1607083db070a1db2220c79508813a160478e84a6030884980829ca973043ca5c5785821607940da55c7824a05e4ae3926eaf0302b4229577b8d0e59163778726a8f3307c618541fac8a3212971c599283d15ae2f294790ad512862cc92e30ad90b9e33a84a105cd5db6a478db8aebb00b415a830b13e15d2e24a8ffcae9318549d3570f8ba607dc95e570d855a0ea417356f1ae3a1c32b62c591226d5b0612c94b6ab4f0c94ba54411ad82182c7ee84112b4d49cea84927329695a8e342814a81631a2c05856998756593c1b1568f884e14d2b3ec6852a2d59a6100812528fd58feb1f86d918d158feb34963f22061b5c36c8c5cacd31b4c36c8c70acbb1c2cbae563f8daa1b4c34386851b5558de17182e90e16) (q (ReplayFast.packedGroup 6 0x174055816f0a760eac1d482b70122127c16b82df05ba39e425280ed003a03ec06782eb023e04741e8805d0116401c8d1913b21d2465c3fb83eb043e00dc341411f811644cc86f915b22a63fe410f8f2f0fed047606d81d107b6082cb79878d1fce4b943fb4105875206141e88f151f660b5c16f82dd070903fe03683a9023603fc01a819700ce154c15183d1037a022c85c90a903b63cd402e849f05ae0b7c16e84a501da033c17590bf2122420c84b90b107d612f410f80dd25ad036602085ef01a2036408281bd1d6a062c7ef4105823617bc2de8041033e1c8c08d8149032e0ea424f82df094a0a141e8871281b305bc29d80d90fee48a4082811d03223a2416b82df1d9e087c75e411d9e2a0b5c16f8fa5043e3e72082c0d90206017c045811d0322041208ece89093e0b7c2528ef71d7a1ce477441058116067c391849f05be12947e08f9d0e723eda068c5ef00824c7c0df80d081b303640c281911d3103667be818b1d1d03462f7853b0132067c0b780d10fee3f7c0c2872281a302640cf816f023a064439140ab80820eac1d4870b056e42bcad19319028e17bc25280ab1d624cb2055d3190936568c2f790af028e4deca2180ab0322414c98c9443215e568c9bd85ef093602ac0c884a51eb242bc0c895a30bde4c7a055c4a50a2205bc29d870901560344bd783d1020a04743fb80d8823b48a43a881bf25e63ad2082c11d1d2a3cd478e8f6f1d123d747b487f701b612f49728733226a3d1422b8f4c81a3144403585510bae0fcc7b8813102de0f440829647046608dc0688f1d1eba3d349808f4481a3034406cc1bf1fbd03460df90a921224c0484540ab894a051c09885111faa40e48368f2b1d4e074c06a8033015615442eb83f300d603441e880d9020b00941a240d982de1c24b76964681a31444384907b02ca183a055cea70a7641a4b6f84408083171c29d83ab07521c2c38482b703421c3c0209443215e4c6409e91492bd600a401180fb0212043408580ab1faa034490084a5020a3a9c79587592071034602f94430a2217cc2fd90750b7e16ec05c93d90fae0f5490e80d101de3cac82c904d1d4e0bc40ef803322961d5c06c84b720fa41a4326845081570adc1d585c7008242bc8a480ab0e1606843879443027a042408285f300465d0208ec1db03b2401a082d203240902ae8579443027a043408480fb00464c64288853b0e161c242fa85fb0b7e126c90084a50156175c32695f105d604147ef90bf1d6a3cd402f81d921964f52082c08b037e074478e8f6f1eee3a24bc684c101b644fa055d3190bf61294288823506fe4c82020c1a10e1e171c1d583a90e160adc0a081a50b7e16ec0db80ab00ce154c08e8f891f76022c031811f0bf61c8c7ca849f05ae0b7c16e84a503a23f047d28f9d1f523edc25e83ed05da087c02080e114be041208fc063075206dc7c48067056e02e42f7821124361f5c1ea8fc901a203d474791571e2a12dc7d4803303b60bc43ab411d875206dc1d581410e1e09d407481a720d204740fd80b90fae17241ea9156823b018c1d483ab04ea03a40d388b3036e050438585fb0e46127c16b82df05ba03b406782eb207241b48269049207e038401f821f023e07f408e8e84823f018c08f8a81150a07fc0908e84823f018c095811f157607fc74240e9abae2b740958a8881570ea42e381a50b7e06dc1d5814103421c3c38580ab2caa0f548028211062217ec391849f0ce502ae1d485c7034a16fc0db85bb075605040d0870f0a761c2c15b84b50bf607ec10880d101de03a407a91570b923e247be8fa90a9a0bc47d0836901564fe22e4c275076e172409297808b932f145409263178109d613a85c914fd15363848f891efa3ea47e48e8f1e2a076c02f82f1006603643ab8fcf096e3eec2a69178896b0ea42e381b70756050490187230122127c16b82df05ba129407684b5019e194c18786728ca7194c38990391faa41648248e8d20891c4e04581bd01fe3f7c85490bf210642c4845805f07d600fc98b46539f2a3e247d983859f3a3e941c28fa8896b05040328069121626da0d2c3ab028206842e3853b07521c2cbfa85f30bea4e5c0f381e9034a12d40458653200e455c02f81030fee127c16b82df094a48a48d1913b21d2465c10f87388ca70ea40d097f50756171c0d2870f1d3d16ce24f866e896b1c3c74f9058834b1c2c2fa939703d207ec0a081a520f241647c487130e2a049409382752bfa2f020d2c70b0bea4e5c0f3855b03d2073c2f981410a7606940d395d71f660edc1e28c32834b09d47d98f7d034a040c64681a9077a5a7a13ac125024e2ec20d2cfcb1efa1c542b48fcf1f8219b4249849f1f4a13bcbbf82f70c6a194c13a8fa08343177c2e3853b07560ea438584b503425fd42f985f5272e07ec0e781e703d25cac0d28125240a05048688f891f663df47e585b31962527cbfb45b38762069c9fc87f10b65069657d8ab7034e410482c41a1896a171c29d83ab07521c2c15b85bf0b7a06dc49885fb252e06840d28afb034e214c98c81412fda3e2298cc5111191214e90084a51d4e1c8c7958055027a03ec0848fd50eb3215c3b5875910a5069610081251a16069c7c481410a222324a219201027a0424b7741a1a52e1c2c49885fb0752171c2df81b70b7a12d429d83ab2072022c0d381a50342) (ReplayFast.packedGroup 6 0xeac62882a1034e0d1406944bd876e0752220c8310fbe08242209286844b19941129548896b1bf443788352772110610985e4868b0d141f5c79f07bd0e161f280e527390d161d7977a81f7046c38590a701f50c661d483ab172d03ee1d483ab01f60b661a285230e160ea41d582d905be00140958319176d0d1638583a907560b6416f811b000a429c6558319840e47bc8cd94bf10de0ebc06c88352e561bbcab985930f290b7e08d8bad0256429c64442d98b8e0b641d582df02562f140d383188157166405543198db21bec43387cb2dba4ccc1d7977b179d0b7e2e382d90db20ea437d88670f960c3467581a72dba4ccc16f430d8e165cb2183c68729ae0bde24d866e85bf0ebcbbd88ec85b30cdc36c853b056e0ec48f7919b2712219c43296cf0f961efc3b591eb06de4bfc167c2f504420a7a10fc70b0be617ec2c9821e854304ac628829d834e5dd213ac20107bd096641188210fa22204b454235931a25745018a2d0762047a10fc1fb14c9082e04882e283fb069c6b3812b180107561ef9353269906de14d97ea834b3a7479f812517d90516015801b028903b6009801d00ca03b20d0ccdd19c2069c9f28e4919c6062614d968c830f59aca2d4185834e04acbee415b8dfe3422090c1a72b6e4d1208fc1a70a0a4fb4b6e411d98325c045d6410580d61214a6140ab834e5e22020cbbb025632ba002c041000a0ea42e383ab056e1bfc05540fb972e04ac60e40d9977a04ac65840d3975604ac62d40d182564ac2055d65d01561c2c2fd81fb0be6164c12481b701a2036460c8bad2412325c19786d901a621e206cc0d9185630a436985b52aa24d9206cca65177a335c197919b0db24e7c08d80fa81a307ec06880d90762466c82c875d02b5036606881fb01b231c45d581a720b2414c91c818f01f704ac85788ec81b35f3c1db8c6f034e4162068c0d1187a30ec5cc86d310f20cc4069d39f023604ac857963081a303440c790af01a60f147018f851f65034e6858bcf19ea5eb495840d1a0a645ac1e281a71a1500161d485c7008259740db800520a60ea42e380412cba06dc00280d105ba3cac0b780ab20b2034c81c81d501aa1c8c0c2819105025102069c00500820ea42e3965d036e0344167904920b20bdc16e8f231e5603e40b7853b0f56063c0c48193232a41e47c48fd50ab6484c3d28ea72ebe017c08f80d325ca036483640ed828a0662068c0410752171cb2e81b7000a41340b785df0a7602ac82c82f120a60344b36820f0f56063c0c48193232a41e42ad92130f4a3e247ea8ea7023e59c402f80dd20da4b9404780d9897e1d82068c53b056e0bc40b780d12072063c0c481931f123f5475389ab25a25d7a068c1d5020902ae89c92ea800b010438580d10bea00140558189229a010438580d10bea02ac0c4879b033e0b7497840ab81da0014020870b01a23b2c8ca8de3033e02ac0b785df0a760eac2ad92130f4a047c06c83210ab6132c8ca816f0bbe14ec0678015004605940a291df1f9a40ac8eb8569097e4892076c00500821c2c0688ecb232a17d46f1816f0bbe14ec1d4811d0ab6484c08f80d92b6a1a6c88140d9a2c2456c0768ff8800b010438580d11d9646542fa8de3033e0ea406c811d0ab6484c07d84cb023e4f8409083d5061a0012090c4cb2f6205948eb411d85460a8488183d081f746542ad84cb27c2484c244867481db07740c340d980821c2c06885f502de177c29d82b701b2127c16b82df01da076c07d811d034204848a381871fe9068687e8fe7030f15a425f88610fed04860b7853b043e0a743d1931b25ca5cbc3fb8e9903263ffa08ed14321ea407410f8f1f0fed03ee29d8189030e461417881db1db6017406e918f011615a425f95dc81db46bc8d1913b03ba15a425f85b1104e20a497295ef0fee3b8c90d900681b3010438580d11d9646542fa8de302de177c29d80d9235e077407690070ab6484c3fb811f0ee6468c4168569097e16c2076c18922d50366020870b01a23b2c2fa8de3033e05bc29d80d901ae03b407d811d1e4a3ffa08ec2f125b612fc8c740fb81da1c2c06885f5033e3c9407d40ff849e096401740fb80821c2c0688ecb232a378c2ad9213023e4612076c0d705e2076c020870b01a23b2c8ca85f51bc605bc2ef853b0312064c2ad9213099603ec07f80ed023a047e97483fb2da20a9c33886971dd9047680e8ef70e66448a07fd0291e063c9c89340fb86260c1c42640ed811615a425f95dd25b6017474c40d985e205bc29d8f731eb2063c0c481931e2a3c7474487f701ba48a496d8751097e131c8828f6f1eee13547a240d181a203647ac8041015617bc06c909f03a216ec2de85bf02de177c1d583a9056e024424f82d705be0b7425280ed01fe019406782eb01f639e41e8963b020a06f47d440fb85d607440b7853b01f6057c1e8963b020a3fe402f811e820b038418c878f041503fe0cd819d02be39e206cc0d10bde16ec2de85bf011602ac020816f0756036402e80ff020a3cd47ca849f05ae0b7c16e8e79094a42fc8489083212e03ec858821f006e457cb9741058bbe01042df85bd0b7617bc06880d901fe05bc29d81d101b6041408e8f1d0fee4b94914878d0ea2082c0908f5305b24dc479e412187520f6c1e88f5c823b17bc02080d900da16f406885df0b7e16ec07f8105032e)))) (q (q (ReplayFast.packedGroup 6 0x104002803d0b8e1bfc18682070966229c0fe44b38b8e001401e86ff00820c341e0d6b7115d0c366cf81a7044b31dc0edd26f0e065f8a0d0c041000a00f42e386ff0de20ea40d08cc9198232bc10382250fbe0f7c0ed962f2315089628287b5100e0d4429484010c4e4f7466741db840e076a0d0d3450f661eec3da9259109e1e243ef81a1034e367c10397e103fb36b49a287b50fbe076e9e483de83435bf480c9425075e36e46cf959f2b590106002803d0b8e1bfc1d583a90e16046c09580df040e0c3402081fd2eea0fac9e48d7c81bf429c6b740d587621f24bf140d382524ac201ec5c701aa00f411281db01a6037c9d186630cca0f0425981a7034112ce9928d04878344f468a41a182ca4c9498e83271a321a9434f859909ba19ec2f18f91105d037e06a803d03b6089406980050b8e340c0d380df0cc6199468793251a19037e68180df0dde0cc49a281a10f661aa492c884f0ada084c1c441a1a6264d120c4c6ef07e6173c22840dfa956344a06ac22503b60cc406980050b8e4d143d99259109e03540c494ab25561aa436886d501bd062601e86630b8e034c11281db01aa4d143de88710f66213c92c8331000a191494a86a90da2037eb1f81a7071215b41d785930e5213546db40d5a68a1eec41a82072a0651fa01ec22503b6034c2e3803d01aa037c0c493450f761e24457914b1885062611280d303b603549a287bb0f1200f42e388af293e4d143da87df0f7620d410392772fc251fc1d78d6906261bbc39485930981035611281db01a6171c06a9345293e1ecc3de884f10e206848a58ceb19de069c9f28e49031233c20d0d3450f7a21c43d9884f0341037e198938081ab171c01e822503b60cc4069870b268a1ecc42780d50a2212cca61899519ba069c06f83891572429c09881371fba14c461683070ed90356a4f8ceb268a1eec406833112c24e04617403d844a076c19880d3000a171c38582b70a9a154466f8d03135212cc0d38ced0a0a30d49a281850f661eec92c884f0f1220343fa856d0712072c29484bf03c60f0406a803c8aa308940ed833101a6171c2a881a7125915462a8822501a6076c19885c71259154611280d303b64d143d9884f06620e241d790191c9249642a6800512a60a6c6a486ef0e52164c2b784890fa5153611281db01a600142e3854d1a1a366c0d393450f66213cbf18c728a9b08940ed80d3000a4d143de887127ca1534a2b8d448a9b089406981db268a1ecc42780050b8e13540d3967d1a7113560c48e4883b7076c00283a928ae327c26a86630cca331c9928cc4813b027497692f889ab00140ed83a9044a034cb1083a925561b6461141db8752089406981db28be30620edc22501a6081c0ed83f787ca4d943ef86ab2825076e103831307ee076c1a887bb106a4e442f541db840e3f94178862309aa1bec355834d0f761e2441a81c7039a21dcab985eb03b612e452e80070075135643387850f6a0734b91803a87ef081c18986fd2552219c437823d0f0a20d418cc1cd0bd6026426e96370d4509564a38ca4846f04c41d583a90e120fdc7d39647046e0b8a112c00507560ea41128bb7175a081c12a919b172d09561d78b97077a47bc5de886f0dde1ca441a84b4844b00142e383ab044a2fec0d38bc704aa0c6443391ef17450c663e596dd174509561d88ba2844b171c1d58225178a081ca648ba0844b0c641d580d30752069c26a82070a9a08945e0896124b64a2a112c3a90756034c18c85c709aa081c0d3870b0a22429c09881b9044a2e641e28bcf0dde09542af8eb120a5095638485110dde0eac48283190e16429c4808531075e0ea41fb96470e521c9c5cc85c7026206e4002842f245e09545e485510d1a2f2a2a8c6d90cbe3f8c1b48fd8844b0eac5cc81a70db25b743e688690df2452c112454d840e164c2cc8bcf0dde1ca41d78fd7178214442ae816125d513560d392b30f061e2c3c4884f10721f8c26a85e50b2616645e78b990dde5e6439444d5afc20f7c1f283af076215342c984d48a9b4bd45d544d5862613069c885e6863300142e383ab01a60ea418c8a7f15122a2c54081a7040e50943c5878910721f8cbf083df15260ebc3778729096b164cab94319875600142e383a9096a2edc5d68bb504020c643f0883307be206c80983af0b264bd45de4319896a21a48f78318896b00142e383ab01a612d45e38bfb2f3e2e8a25ac5c70756034c10180df178a588c60185c70756245c25a85eb106621a498e86fb0daa2ffa25ac4dd09431a1c34e40df8406069c95987870f061e2c434877724b2213c41c86fb0dfa5e540bf881b0bd61aa4355846d01be166c2cb857107120e340478f0e85b31f3420395b2844b0eac5df86650cc62f249928bca81f7533c94540d3861a00142e383ab01a603ec16c8ba3173a2e8447d8b99040e14140d384a117561bbc1128ba5096a197c98e8ba6844b034c16c83ab061a2e741128b9b0b8e2e840028b991746081c07d81a70a0a12845d586ef11f64c945d386d526ca55841898593287a54ccb9f95a70e523a8c909422585b20eac06985c7174200145cc8ba3040e03ec0d3830d173a14142508bab0dde08945d284b50cc64c945d342258a0a0892069c11b0e16429c06982d9025630ba150c48905361f4a069c5c7000a046c16c80fb0e16429c0958c53040e) (q (ReplayFast.packedGroup 6 0x1eac006916c832b1b3c1e380c501860f3c1d3806b00ca17c4242400380ca0f1c00189d900d65832001c5df0332000c0ca879d07c62182416c3b107bd0f8e426810500d601a4033806524163f6c84d90851d563b449b2419580d6019c2ad87950b26046c9cc4003833206542ef8105109a030c05a806b00d2019c0328885043222647ed909b210a3aac36c91ef06d2558443884c303c21f9400183e28333081c08241958286213406280c300ce01948f9850310ce201c293811b033207ec0ca8893113259dc7ff83cf105906668f98867100e48f4200886f106a0f1c03580652dea17aa0a1c06700ca050c08d819910a521863ce956090a70d1c291890a82870d1c291801d002603b40a18fae81db019c07643e987d23ffa426c06700ca56c40b78f60878f213406180b5078e084241dc6c506bd0f1e41d89cd03f61c14a628009020a24fc905800923de0f1c8cd94bf10ce241c1d783b113d6201c4b384392cee274408d929e907707ec004893f10761e52426c06700ca066cad888aa9077046c082806900ca04e4483932b29010f1e36c86fb10ce1ed40348065065e0d2c1e39364905b45ac0348369221920a61038a38820b530c03284f10209209ea1f86c120ad1fc61d391fc8f5b163486a47a585660e8a3cfc51310011e7636b86d912811e6e0d390508f2b019403381988f1f19bc33a830b2e0d1e3633c8b448ee719e459d476b89d213dc4fb476184023e623aec67b24e51d660fb93e707a11d5e04994588abf565c2af8bfa8ea336942cc8db088b746fc8e4845b23b51d260d38cdc8e7302240478f288e6736c46c88d7513f636fa389c1a72bb50f5605e90c307a91c0e1d4839c8de31b5cb9046978b1a14e2341c50719d5194e290851f005d193686790bb0c8642322f9c5fb03d617ca23ec4f908f90c7639485f5244617ca005c369063a0bc400587ac8bdf185415586708bcf0ea415682e48b9f0eac9e945c983be0da47b5826c8b8f484cb0c459b812a4a0a2cbc08b2241157e60585a717e1154eab28db28aa316642ca8d368a9b184c30a96468a1f1b349644441a3de47dca5a4187830e484a18cd193132e443a186c9372cbd0c161e89591144908de39383050e51089601a80db02ee01ca0fec58f09e6076e3528189895a03ac0ad4147855a223208bc117028e3afc299415b895a2224254411dae4e175206fc07f051d035e193938e81a3232429c90210a2e04f2020d4c70d82427201ec5070b2a4552002c005007a171c37f80d103fa0ea40208cc90e16035c186811b01bd035e6cf81a702560892020c03d0b8e1bfc06b804128ae34fa020c5c70dfe00f406b81fd008204ac08e823d04b650a42038da4823b010406b81fd02560344103803d0b8e1bfc1938ecd1b4a101cb74880f100e1e2c418831881af035c0fe8041025600f437f83a9034e047440787bd24de30a208ec041023a07f206bc1fd008204ac0688207007a171c37f83a90ed21e1c925880912c25afc660404181a2081c01e85c70dfe0ea40208d67195e069c1d4803d0dfe034465780d518b10106068803d0b8e1bfc0fe804107521c2c06b815b229606220adc331024a056cae581a3876231ba0c4c2070312069c63790a70762046ca1641898a22081c853811b1dfa076c6428aa30dde04c429881b90312157c3cd903881af171c1d486ff007a330406881fd056e08dc55a8441024a260c103834d2b961eec3da87790f1220d43ef81c7039a0f940d180d705e2452c651957302fe165c0378756846f0ea437f803d03fa08dc220c32f185108de38590a70236144429883a90dfe00f44c4898501a2081c0fe834d18521eeca9f94810f12335c18981cd0dde026411b4239a4fe0f7a0b1c7b50881056e09283c081a300f400280d10dfe3442068c0d10b8e00f40ad40d1a27a1bfc01e80d119e614443858531007a1bfc68b80411a360344679914b19ca198428883a9056e48240d389bf138607f420084270826143c19386a309d213dc2eb849b0ce619bc11c82a70d7600bc06781630abd143e68d85ff066226f44e0867b0d0e347c36d8599260a3e4443e887f10761f2c42d92b7106e18a4999850f0a1a1924123879c85bf17fc20393b481a30ea41d581fd0e16034208ec12b12c1034606882df023a135681889608983080c93144bf840e12ce0d380d487c3069cbf141fd8dfe07f21c4cbc5034e2eb20fec041007a0eac2e38005179a0ea45dd8c09040e30040d381fd180230241c492b70fbe20c443e83e10bce0c4c26e86a30cf61a1c8708c1687130ebc1db977b182d07f61d580050b2600f42e38c011812166460b86ef0e520ebc5e6820722820eac1d48bbb034e1f2c40e838907161abc14d857109123ff2020c03d000a171c1d586ff0082302460081fd0b2616649f48c1683fb0eac01e86ff075201045dd85c71802069c5e680051812081c3a48bbb179a0ebc1db92bd182d06863e6880912c1010601e86ff056e010490485c71a12069c0028d110342347c342973d0e7a0a6c2448e4924ba408a0d0c03d0dfe0adc02092090b8e34240d386f1257a0ebcb7e87cf0d261c9439e859309123b82020c005007a1bfc37883a90e1601040d0851103fa33244c28989040e30a4a9f926f2902335c3dd831309661e2455a81cd214e026411b85308587183416144b38f6a1f7c9e4928683fb) (ReplayFast.packedGroup 6 0x2d7a44cc6270c42526a444c84d0ee621d44448d3f2a022f52449c8850e1a000ca9986ef0d0e5dec392832703ee1a8c27b849d22e63ff2444c0030d0e1d3c4428889064e1a8c27b849d1ffa19bc8a282a70d763a1c0fb8f3a91131c340028889177e337c66d812b034e4afc244949c911322245ee8d472eae34d41038a4a9113069c444950101f616545e9488997ae5d9ca4f488580061d3c34386b30d6a0c9c79d87250ee2271435181f706124e1243ad50d10c31a1c3b5849d0d39214ea808bd8909b000c9b7858f09e61a1c351884d0b8617049cd484d8bee1fa49aa483d89e61a1ca4647739942328c6438773107a327c1038c1b0db2466cab083af0b264d5241ec4f30b1e54345d7812b2576092464d479d834e275c83596dc8f2b4ec430e8886803f0cc400f477f84121374072476b80061a1c34e87f30e9e4514337927b0d763cea3a0c3270fe51cbe8e091b90ad24192214c0030c0e125433a82b308525a843294429800612543038675056651341cc8631072a10a420a95948d13104c334c4270889196636191e90ce118c6001944d035e415c24a858b014e491427b876b01620ac43394399800651340d89057092a0e64bc7867310f613dc04f83f08b8b0ab4ab193be8b6f0ddc3cc4529840e039225cd2bd071e5a3223fc5870b721b0435d857d0cd20862222c003289a06c49d6441f878e1b1a1f1c20715a10f1e001877e846b04bc0f1414b8d26052a10cc5b90e49078e0019608832b125c34c4173a7a24d520a1c57b0cdd0416418957281cb4a342f540c58006024473c802f23da030e20996ea816b04f4936814080d70ce442d406982ea1932033c6c521fd01962c3870c80b71624885401d87be004e25c80e505e2078c950400f865e1b7c1de94b510fa21fc89287b50f864d1c1b8400d8402466a004c2090bd1000e009805b0012041406180b500d6019c032800327e250844f088c714aa121400684dd13b20864104966f0bd620cc7fb886913f247cc5278a108007004c001801d001e5b5452d400f80260024007800d298a2784034806b0cb219ec0048105088224fa007c01300b6002406180b500d601a4033806504320314a6288ab2fa6278432c942721923f7c75a90b90cf616d48fc84c3001d03164ec801300d6019424284dd2daa041402d88c714aa08242e29294803b00243d089e1001a0072009c05b00060024009942124aa1bac06289eb001a0de40b940c5818a030c009942124aa0f5c375805b00060024082806b00d2019c00e800d115624fc4e883bd02a63fa4801863d2015004e009800913ce00340a14157865e548a0a1c0c300b602d410c89d9020a01ac03488cb0412055a00ed25506f218c2009c6d5254e004c02d80090f6a201c00e83e3115627743168633032a481c360823d120e23241a881291399007600984010daa016c0358065003a22ac4618485001a107c26e89d9116248f492197151169007636a805b020a030c05a806b003a08d400689d9043208240a19426846b00244ee84251399065602d8009018602d40358069281e08640abd08b028742e431e90c8803b100408280090df6221c00e800d13aa163c2798f7b0bf6164c2dc81fb028627aa00ec05b018602d40338065043259bc2954013832a004c11a83c700b6030c05a806700ca4da410894448027016c06180b500ce019400e80130422055a1f1c06b00ca120a1e3c0030d9e3e2c2c883570e1908d632f85ff27ca219c41e84010c5219e411e800900d6019411a848510e21f9443387cb0012041449f88dd07560c9cb9c889f12cd08d627888dd094a0eaca5b419580b601ac03296e51155050e432887123ea1f941f283132a1d016e001800900b6050c1be89e68287000c02d814300b6002449f806900ca06542224199847a53a20cac00300b6002449f8689001227740ca867911ba0c9c36c81050df2219c3e5976b047a002444f8967076247ac3a08f2d2e9d0656004810500d601a4032865f13c24fc432c89eb0cf649cc11e824505260c9c46e414386ee241a02dc00306ee050c14393a10fe6016a0a1c00306ee04140358065206e121418984dd09f21a6c4ec863100b61c9c39283af0b260f7443a87e280b718c4035806700b64d0c2ad40edaac2084c8cd400d80d60194b064003878e01ac076847d109a00341e38003083222c2076c84d00060034458810513b203b45279195119e164cbdf889881db1c14426800d1196276445a91f310de20d436b8105040e0f8cab9400d832a03b4006806500ce0f1c0cd806b02865a947a4414380d601943d5848481db0f1c076806b00ca106423f40ed89f20f1a001c84d078e1c14082806b00ce01940a18003124e232c07681990f2a066c08d81fb046a14142818a27142a16dc2ad423587be01ac03287df100e14a420084f908fd06663828003109a232c0cad20b2b3903b636780c3075e255c1de83b114c22614b3b83a7236a046c0cf914f2dce285407689d929c65092076c0c3003a5bc2006c79501da0194033819b020a030c035801d001a0ebc0ca855b2e2240041d88a1b12da1ca439591b5238a1af4b8e914f0cda15f20cac3af020a031405a8195128240041d88a1b12da1cbc8da41958b260ebc0fd84390b6e5e148da823514ca24ca006c84d078e01ac034806700ca06547fd9167220e3b4cbb284851eaa))) (q (ReplayFast.packedGroup 6 0x311a4fdc01302c62b4c52783f78cf229b20b1c01302de0fdc10a816313f633941008a0302de292a501c3a70a1d27ee0b7816307ee085400989fb19c2337c1018a030cf2143c0028b4893f708040b789fb07ee0854525c37f213d28466a192411a61280e66f8cdb124e33742c492c5142127ee0b183a7132b143c009416382c63394651899517ba27ec46e499582c622266a68a551111058e1fb8a4b02c6280c4ca8c87177e049432286d514b5280e3a08a5c82c705bc1fb8ce11a8632845ec8a03024a1bbc0b1934494970fdc5258a550ffe2976530819514b9298633c8b612ef60ebc51693f494bb080433c8b6116ba249c5af4a558026293e2c8950c94970fdc5258c469407280c65043f780264dec2c686cd14aa293c4268fb111120fdc4ca8cdb16922efc36b8245024a0d443de88710dee197c52e43f7840219e4589868709e60494351831307ed297e930857094bb1d146714a5ba63a338a52ac01326f616340b786cd19c2353469882010dae47cc9b288670f6a293c5ec8a03024a32841a88fb1058e2d8a527c0130d9a163438683a7109928e6525867916922d9c5b08a391675292e6708d4d1a86328451cc209299128b60b286ef0d0e5dec34cc7f30e4a1a6434e4a278cf22d7250dc2032f4928560d395c49423585c0b58fde8b73141cbb1431d863a1c92137c58d0a264024a1185b904dd280e6a68d3115a62f6436b96b093f7328c67283b118951cb637686930e5927e60f3816a93ef02ec065821093d72f5c5e9885117a9275e1d8820928065eea4e7c7b50c460d2a4e5c295052203c404247fd9a9a3384ba78c4686c710cc1b147739a8634c44288d3a8e8b4fa42e187fc8027508400940ed84025e92009c0ed19b2272c4e78d290e8a21bc43888350fca1dcc69282072ae649dc1f280130bd51dce0768d270cf220f45ad4745a3de30fa076d42101da33943a29501177d1d160768ce519c21dcc36783a70e1a162c66e87ff125a2ae4616859ba3de1d144eb40eda84203b2001c0030b351d5e00187568ca7000c329431d80060c722a6c0030a9908de001823681ff000c07f49e78006591a182c00306090a5e001829693c3000cba0439b80060e6a4eec00327352766001978e93ab000cb4c49d1800640f24e6c0032971183e001860e886b000c21a40b1800602c24e2c00325d10b4600182d09387000c7ee49bf800627da4dec00321dd26de001925e9357000cacd49a9800639621fcc00307f1265e0019088931b000c7cf4411800610424c4c0032ce51ff600187fc930b000cb27496d800657c24b3c0032bd12576001959092af000c9f0494180064e5249bc0032439233e00191729127000c8d0487b800648ca429c0031f851f5e00187d68ebf000c3af4819800621ea34cc00324f50ca600193a48493000c90c40cf8006033a017c003005d03ee00191ec81db03ec3b980ed1a9a19e45b383a9112503b600180ed0ee603ec37795f92a66214c33c86870e9e3cec1e680cf09ee1a8c1948105aa022c4a076c24901f61bbc076810510ea2222082c24901f61bbc07688750cf22d8479d8207075e466c59340ed9a9a350c10380ed0b2655cc4198869119d03b69f48d4b188e1b5407640fb84921dcc49b80fb020a1a6469a41058a0620646a38bdd2eae4a7c4ae88070b26041240cc67912ae15ee3438ef9055a1b0c35d8ffd246215ec39240fb926e03ec33c887516b903ee3b983a70d9e1c342c58249067624dc40c8d471a7e165407d8679033e41c45b3481984921dcc1d386cf0e1a162c49b8819106619e44a082072b8221d45af494190ea2d8249fd2792b8124de1248d4d1203350c69888191066081cab9847f8b262402124d4210ee609243f88bbf025611fc66d929f101e1ef49378c2c88ff1a1c88142498ee611fc4a08937049227a45ee9757127e34d4281895d0b82231c444495da7d23544a968c4a927f000c49f424988fe24dc279858f049219e441e89579626519c5ae4941926e250456b95011505250649b847f128219e441e8b6692835504bd0820117a610e41d7919b173523ee36791fc88ff000c3b989df1a9a23ec569893708fe24fe2de843922060f347cf84ff2c6924de3b987f18d9e1fc247dd7a1040234c447d84389267258469d40218042501a498c12b024e2a0a496c33b06ee25fa493c5952481206636b8818922f17fc9da4773832a1dca34cd50117a5065600186870e9e1254ba5819512165eac1538fc324ca1a62485c687092a5d2ca1f88a30d76241e1848f3a832b000c06680bb01960652482c68726aa1c9435e86bb0afe3d5c3b84901a6aa23ee1d7919b188d11fe6a68d31201e4aea10cc6870b72086423f93550d7a1dc47ab942291bb0804092942c8c3b12542c040af815e160230cc6d70a060cdc30e86190c424ed230ec6d70a061bdc43388072762187491e48cfa3de311a465c3ab1691231e001936f09e6170c7e1930e8ee750843b9434f8a0a04a41a7954a918719e458948b58d7e1b0c19e88b19e763c4c3b848ab9a9a222633c8b668ee71dcc69388890cf22d6a444c77319b2326469181a71a5220f4692820710ea2f441f58851075e5dec69047738ee6213444488ab11621ffc33c8b610d0e069c07d85930b2a1c943778b5c91671224b8948b199c2350c0d380fb0b26165469888af8dde3e8a455cd3b0cf2) (q (ReplayFast.packedGroup 6 0x7cc2ad4363867a0d8a78ec59314c93c6e594867918a93c3e1d590a504ae0c9c22b82e905260a441bb80449e071b5c36c8c629dfb04aca9b4bb19762402226fc5eb09c2137c39845bf8b7e568a77bc04505253b6625296ea9dab3b5476c846522f53b86288859101863b4e4f390a69da330dc6398c7f153e588c6124ecf82823c5275fc7b30f7e48fa75ecbed29d2316a75ac49b0d413ac68f788710fca110426394bf2c0e075c9844eabac4a04fa753c0a109593a763058261005d3a56574918e9d1f08041038afe9d1b10947d694c69d1300bc4e18e87882a18b2742c4f709d2033a72cd29510e21f9443387cb076e4374b4493589c075f2c4f087ac9bc734543318ce09b371994a2a4d4d89e216449a8841928ae352e268957f0961007637d88710fca21bc41a8209103617ac00e93649a730c9c44f4d338b3e4f2c93c881a9a5f134424045858ca6161266ec4f1193b10648104c99840e4902644c67916a9321e2cf957297a30c4c9d04bb58cc636f22a9c5531b35228e45186729763144c2c4973296cf02dc05d85d896b702dcadf44fd89d613f40674b3ba0ce21f2527c13b149d2b762c88ad30a6614c420989e695a7164428a80fb13ce109c29c44478bb607c42c140a789e6111c0534acdae3214ca55dc16509e629fe7bd89e11329298636985992485297633c8b5894b707dc0674a558b4e50da527c133005d292e99a8f1b26b128e62cf85b4945b167c9204a118c5608c4b9d4a03840e249a4f5c3a92da5183ea5a95512c0d146e28d860e939f042c09f49018cf608f493948df878a5aac2cc81a72f0d232e28295df2689087e30c8ca31896004c6aa8ce5043e351c10397bf01aa167c2cc819f1a6a34fc426c5192899087e30c8ce51896004c6aa884d17ba232c366858d09e6087c38648cbaeae277ca4c48c789e6087a426c6191a9a19e42e08b66903f166419796ab2872273c43e47f78b26568a3d3d3772f36404a3cac67916d11d2628287948c33004c23f86190fee1e9c3a4929511be219c43288710f96171c3f296dd034e3374bf08d388e931fdc009847f252a21e443388650b261f2c40f85c72dba1d242c6884c903f16346438fbf297d1e9e0098ca51196339c4ef83df01aa1f843d3886923e634da3fbc01308fe313460d8c2d10f25f1c2c981fb040e5bec62247a7833e069c7498d408c33004c23f88c70db21e9c37d886710ca21c43e588070f7e1f9440f816f119621e48fc84c711be0cdc99985a5270653641b7808b03b2040c11082f514061864a5f83dd2fc206f410d929f1a49186666c86790c320a7c94287f691bf321ca608c9e9197339ca308d48903f231c36c87a70df6219c3e5801308fe0f44465916b11be24041bf85a50536429433c8a3914d91e9e46386d9002611fc4f5929510f247e4433886510e2164c26387cb0f7e1f9440f8337266616949c194d906de076411082f514062844a5f83dd040a4b8433c87a7053d28460cf8cd9034e337430c8e9319b5280e94a88710fca21e48fc84c719c252fc1ee89fb857a0814991481f903e321a4f5c01319ce466c4efc1fb132b13cc4a3c58f0bf5240664394cd1551237e67094cd15a5232e673800d15b1231e009847f189a306c61688792f8e164c0fd82071e663112444cd2d0b32169c697484d9c065a6cbe3481fa97e1ff60fd8f328b8f0f148fa884f0b8e4a22063c153018d171e2c985c72db91dce0a985a712711db653280d50b26171e0cf84c48b83163ca8644b98cf6171a23fc255185a09543b68c8684ab09541d88947189910d610095c68027508400943078d0e0f04a8a41438d0e5dec79d93550d7e1aec0a1839e803f19e45b24013803e353400989950cf20ea45b341638b1a43fc35e81728027007c6a68013194621346a3816317ba0cc433c8b670a1e06540028d3f1a6a047428397051aa2207c2ff947482c7222400fc013003e058c670850f0cf20ea45a4417384de0c1a0b1c01f02c626541d4847f0cf229b446f8687086a2d840b984b916c905ce10386870cbe1b549f2947b10de21c418988350fca1a8c93b84dd075e05ca23fc99502c6277c5698687086a350c103847f0d0e591451683af0ff910d638584f304de3dec35185c113b90c1eafc843484df170c765401f8026007c6708c870cf2143c5a48005107a065466d8cdf023a3374b828ce32f82207a00fc7730026232c137884d068a231c48081950a1e00142c886870e9e17bc4f889e7003e04746a28d3d140634ca08ed3e92e1e047200fd3e5003e219c43885010f961f9429b83070d763cec1d792772dfa069c69c4901993e081c0ca850f193a00144938c9a918f2ebc0ca850f17aa00140d389ea87831704463426f8ee6004c5ec826f068b0eb4287426f9942004c1378d43040e240400283452db6046c1e08d3a868b004c8048d3b034e0d1223fc47f142109be0098ca10b1a4dec698826f1a76069c28389fb02364d143d987bb24b21e242b6969b256527ee00986cd0b1a1c3487f85390d820c1a465c1630026232c536883d0a1e06545688005159e081c4938acc919719e4569477380261dcc67086791196143a3b9c9fb109a1dcc0098a4f0cf22d8459d859112165f245af8b5d1407069c428477393f621346a18ca1040e280c65080130b22242cbe48d3b034e1dca501c01307565b6c69d81a701aa) (ReplayFast.packedGroup 6 0xc1419d96770f32097c4bf8047017e22244dd8fae860b0fec05e80b304220f441828a190546024cad88e9f1142494c45c43fbad9a0fea0dfd0631eca06fc85843fb88b60d941af825d130a094405f83d107f65ab444e43fb86be0cfc1fd816888b702fc22d825f1eb218ca22dc0bf111226ec38280470d9e116c2f883d10bb256c444ece9f22d5176605f84331fce4b2c1a9902888b73aac10f43e38b1e44da033c06706bd02fe023858d0d9e1c32023c215008e02cc86180bf20020c1450c830b8546030405e82150bb20c2c81a8edd127a25e44b989908617227445f88d31142237c45c4305854602440498e8b1d3e3e0a09fc3e31571011e02382572d9a400402280f105d1011e382850f008e0974812835f027e043c085944d00563f9c12f82510616085418285d308b6289405b80491d29116e09f802b042a3c8c10f430584ba40941af825f04a21b3c28d8305073e087c451845aa04b0cec4c2975d2049228e22893fb13c603344514f2387a23c7c229845b88b6279476d4f1fad1a1834b898685225d0c16182964b1e3d116e696828904fe57d4b1d83e908b630dc3308c3887f700ac309813f06be59dc35f902d07f63c8a81bc3e92c7630b2818cac3160e2c249e18a9ea05b594c3374fe1836a2892249d67526d60e7a03cce8f1589011e10a86cf06ca0d743cc810d0d8a1afc361833d07a2124c90b8f59008e18cc3c78701043e01e499d854f2b623a7c771d1971dc6117c8ce4079a42e011c03c8fe1053259e4b46502981920ad4b4682790529124e1ae83650f320cf452786c30d7e1b1436784930f1d409e33c8b069fd33fa46ba50258d8640744c241bb86760e741cf82b121b606ec0cd5021a6ba369a80ec4930ce911262078449090536766ce8dab0b2a365a808cd9d1b6d402eadc8da28897112c1ff86f2a00f523cbb697090b2a3662802cb810cf23692539ca6714d229cc53888df14f540060248085008e0d92696cd2d1d553fee5398b2f16de1e745bf4fe1a42e006cb3584511eff40042ae4d2d9a5a10b277dc5691df53a6e7f0817702ea3dfa28ecffb1d35146e306851d0a3600ba801c9e327f6417a800c0cb25953bfe015842c9d3340948c48e989d573aac77f846708d23c1277fceff08d6476a7ffd6e31d353fee813846920211dce1e283370ee53fe653c8b81166a2d145c38a1516f53fde00980350ba6477a41dc83b0a693cfe2c884ae9d93025c2498f3e861710b41fa89f10056184c33a830b056a04fcb3b4ec39d8618ec31e91809d87442431c9110863f0c7c76186391d913fd63388673012e0f1a774d0c91e0a05d48154eaba37e46ec2368ee89a93015475549bb80aa10b218fc63b137501ce06e831f26f201ca696c3f30cb92226015801b027d154690b8364806b222469685511a9100ce01a80331e293b7e13e95849dab3b5476f918d08c645fa76dcedb22e9210e42188049fd3333c63e811f1b493d4608d8f509fcf0d741af8053241d3b6e76d845f22f93d667ac83649fc757340bf4fb989e60f042fb45798be64d0223ec58d119213e47dc847d0be615e27efc1a71a093f76b618b029fb74064be893449fb330bcac786f70256219c4038c2f253e30c27ebd331014a13d42fd4fd5985e30746288c5b034e5a124e1c131026e270a3a4c8070e913f3e11e8ec4905b2dbc59e820710593f362c897c89f971444b754981812a02444c082e49f5f26549988e868b6f097c2db4f47aae641bca1249e787523d1c7d789e682ab0eec0aa83709f930ec4bf181bd2e9d3f0e4ee86a28d0758143414fc187523eba1fcc3f904be431a7dfc08327993ece33d95392485138627092d69f5f0d0415483a31dde453a7d6c5872a193ea614d85a492c32ca44b08b2c9f4f1afc791844913093e9633c8b109f474fcc9374fa184be5e2a0f3c30104f105ae815816b279e56ac0f38f9f9f9a3c140bb90c89f3b2b0c33c8a6a9f232c9433c8c369f1319e45954f81875654827bbd4db287634327b9c45307fa14c211ac33b0469186637a86189ee31b5cb8d4ebb8dba5df24e8c02513a13a1e279920c8b8b0ea42e244918b1612426a7c0f71d751d560098d4e8c131824743473981161ce232bc5150cad130e26187548737041ca2940fd80c203f21c9c39307350b4604882d09edf1b947c049d180322742488c0f7122126aeac989aa9ed75414a744f69840630d27b0c125153d3d76366858d1f613d4e1d48f529eb3015490b4f5581465b027a9ceef2aa53d36a7b90aa94ff13cc9b78a7e92cf1b1428b851512ce0d827a4ccd522dd0f567a488c8817f02fc1ea4f1182a63c449334893879a0f2c44946838d0633a279fc377130a3cfa7a4c421081e293c07d90fe9e8b33ec94f8cee9aff25846bf4f3f932e00a40f1416d82d24cec28b90fe8213066c084816c846b0ddc1d382352ced3cf619b838c833b1b5c36c8c6082130674084819a9e6b2c2454f83bd15853cbe29997b913cd3c8632f87ae8aa753442a945d18ba24b4a74ad5b11d2916160d78584992706bc5a385810d8a5a1a5a3c1af0b051ebe5a38c928eb70584b43855a83831d6c31e87af1e4207048164f038daa3c0a6cecd9d0b325212701c4f91c053cae63f865f19053ca61c497ee9e4f31d432f8c729a9713c48a585910832352c9a84f258842103c4c24f238d8a0cfc03c4f1f83ee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13c4352959902361a2c1ce866d06263b5c255840100aa0d8c4e7905a80671fc42bb83a7067602fc345839d08ae19ec023837703e60de410a83591fde0a2c12e8287288a019c0198b0d15462b1c103912480670854a2280672b321bec432886f23ea20d42ad83f71a5a199497d91291e0a43248b1885505de00cc03994b529ed156e7bb8fd120610d660238377017e0e9c19d868b073a19b42bb845706b2112c2ad82930d363b5c255455ba6520b6c255421189f2163410843638df6219c43888070fca14ac1ee948a817f545c7a0804706c61fc405f436385164b3c16d8fee817f011c2db83a721863fbc05f93db02763fd415989f1149d02fe7f780470aee0cec1d38377089622241b1855b0fda114c149935b1dae4c9c7fb85d3017e00d4363475b9eee31f46df8a651a2d1cf633c8a3516951bce0898ac68ab707cc44481870cde278c2ad9687146e2892363c62321f9193e2788419148918467bb8db118fa36fc68b8d910b3e29922f8c44114f1155e2ab8d168b6f0a1c34f4577acfa15da2c2c20901c915de02386852e261834b3f82810d3d1566b3395fd0fbe19ec3e5946b1119155e33c8b568aab19f43984551992e0cdc61e44fb8b2619ec41343218676095c156889f06423d4a0f9d675144a07cc1cf44db80aa0134ae4439d873a0f5c1d1c39d03de0e8a258d4ef19d5124e151807f243e40ba246c9e3258e19ba240c3ab05d111e62a7873c88ef00a40d94441966a2d5c5ca820114c90cfe29990a70d7a1842147ce9b1ffe3a420c6d1d5282a1a7203dc6cf06c21b1435f86c3067a0cfc0c697530f1e00bc247807b2052277414784571ef209e2180c9e3114600b41804047808e0e9c1d5847708f2110211ac235161111e612f862f0d860d8223bc04706b63b3402383ab074e110222dc60b220202140f3444b911226ea220c3d119aa45aa217c04b24022fa21ffc70b09f508462f982110bf50fee1fd90f687fb59348d343fb885a1aec0c64299a6522794258427f819a534a11ac67914f508a61ff866e837f18ec31c91128377184c0c6d75d2039060e6658d13076231e203fc07f11d102b636f87192f8621fa03fd479078a307c645406795822c0c54e84411601011e03387f100ce430c023823513e201fc03390c3008e08d419d86cf09b202b4b4391a50bb502b603390c3008e08d403f83fd08965c940238067125a112c861823500fe0fcc3678299067659dc01580ad0c9e060c255869b09ba00b48bc867b0da20ff41ff842f023616dc7a18fe1019219d48f184f108b608a42ab806d031a46448c781bb206e0ebc7ab83d504fe06fa1eacd531aaa197c3aa427fa1c221f431088071266349a0ddc3fb07aa113420387511b7d060e961926b1fc101fe03387f10896019c8618047046a00b4b3b87990b6e3d0c496833b053201fc23b9687258616144f881bb01060a2413f91e30cf6184c015833b21861b3c0c186bd08b5060eb3b811b06761b3c363865b0a02463c01a900708925664331818322c63dd41649648830700d46ac948f08f2060a23bc02b06763f842c5851f0afa176c26d89f08893367480842b18bfe18a20c1c6f71492219c8b48d5880ff019c8618047053259dc11a802b0676112435d848100fe060c3ad855b144a3f842bb8477137e0ac480e4481808e0a64033892d218608d42249677005a2734225802b06761d6c7f0858b0afa15540cd848d0f560fc223ccd9b0cc61994805444d87aa14ac40291f5089a03cc6df444d8e321c5cab496290b3252d463b43d59ade0f546b385991af9112e02382991d9111268619677005a273419d86cf0ab25a1c51285770e190fee1fd86630cca378c6de844118f50fee23887fb0ded0fa613d869e87ab35bc6798d7d2f7e31620ddc1bb03d20422033c067008e3efc14c8ec92e263c3a1b2ccad19de25a462a43539e3e0c2e34290328603184c81642a391da58c41db83bd18390a6612e928e83cf0a640f38294817f00d46a18755188e5efc670406780ce097412f825107a2011c764902d0c26265c0b2807d99aa46c2033c35d0d861afc362804706ca04d43678ec90f1d011e47d807d04ba095c03380472cee02fc96189cf042a4cb2079c679172903c6acc865f0df621c43f283dd1911011e02383d11139011e03e825707a2011c12f806704ba085466a82a3051209fc07880f2854740d47f383531f55044e10182011a2103ce1f4963b1ed242a2078cfe70546044c7d3816880fb019c023836506ba0d8c7ac807d0aa102ce10a83d31e9901f603e86c32b761e641e8821505320a54180827901664cecad88e9f21d2465c85491b10c4a3dda059c44d29e21a6c2404081960e19e453c4067808e0c2c128825d01e20f5405e80670166020407943d581f60f52059c70506a602cc22440f18616097412880470d9e1c14078828907f60d7c099844b2186124c52780fb081e557c34f8fe10d4a5a1c23c855b08b5112e023830b04a2095c12e825f089603ec938444b82ca112a2ecd0551e4240ba225c3d11e910fee1a9883b08f61a92078c3fb06be112486180f088931b3c52780fb081e1124225848288b70f1c34286f287f70cec1a980f11e4a20ea185c04706ba1b1493843059602081c56340b3816602f4079c2110f5903c61e8890f0615011e023900101e203cc35240bf867659dc4e78a24808f) (ReplayFast.packedGroup 6 0x1af428b80fb1fea3cec39282af25bd019e1ac800d01e60ddc48582d91eee019c177829e80cf08d403342efa9922a7c62a96c718d50b6616c890b0e9e4c741b18f030cf229a45a0934f16790b6648582d906c619e45a88b2514d62d3c50a8b4c85b3242c3a7931d06c63c0c37d88710cf21f9416c882d16510b6633c82d9165e2cb42608a6685b31bec43887e510de20d443287bf0cf2219c19b82d9299225a41d887492dae53640e9808d1ff60f7453882ef06750d8e343874f2a6617440e34359801a0d4e3438fc485b30cdc1d89388853f2ac46128cad0b3632fa11accef024e2b0a0a1c00d074e050c1e690c307961a1c742869c838f27743f9414f850e1fca079c00d00e70e9c36788610e19019e61b8cef158647bc36c934f10ce341440397791e8900ce10081c6801b3d0400685c100cd00360198cd500ce1b3c00683ab23f90036006804706f201cc6df804706f203ca039c04706f200340398c7d010319e459a4073810201cc0238033001a019c1bc814f066e1b7c2ef820107be035453295fd04721f7c3f0819f2502069c2c984c705fa1f2c3e185a52f7608842d8882525fe0a7c33c8da51b22161c445414f8f1a333a040c04706ee0de4040800d80ce170403380730066011c1bb8353029e003463f8aa519063e4c9f2400d801a08d20a7c03300ce0d4cacc8073008e0ddc1bc82d906b2288c1b1820103aa57f4332814e86c731ec10081d52bfa198c0a7435980ce01cc3678321918e47f216cc2d9152a309461382010cbe075216cc00d14d219e4558407380ce00cc023837900e6345c61d8c95066e0c848528fad1f02551c14d8d0919e6087c16c8386864301cc02383790aad01ce0338033008e0ddc0398ac91a32325c61e8a5d1f5a3e04685879d19e901ce03385c11f22011c1bb803300ce01cc7ce94cb2dba069c9e28321033e169414d86792f2e2d3a190c19f19f63a4c7ef414f8cf640cc10f4073992219e459c4067808e0de4019837700ce095c1d58327214a2724240829b00e640bc82a838303063a7c15b814f06420d641d883b50766257c4ad836287071bec37e95990de21994078821e86c708244378871106a1f9440d83850bd50d660c18209056e263c4c58c2b0db20ee41dd91ef26ca21bc41a833b8412137c00e4321841202641de83b7252a219c4378785106a404c40d88592af630842c9819f25aa01fa0a7c1831d3e02640a78551192e30f48f7886710de1e143e58835071a067c64b81831d3e53dc40d81cd034e164c0938d0b098a0a8a0a7c099252a219c43787850f9620d4051820310360724abd81cd029e164c0cf838300fe046c09383c525aa3f5432b89d4829f4a54437883510ce1e14101881b039255ec8098593033e01fc96a8c8c80e7019c852829b056e011c1bc803306ee0c840398db9199231dc51e8d111602290436f91eb066e4cf43e687d10f961f0c44187df2dae0dc494494b507be0bf40a784c7261101ce1908067214a0a6c023803306ee01cc19d8ccb12d231e219dc04706ee00cc03390a505360c8403982b710f247e494a84c710ce21c43e587e507be0f7407082f306361ea419d8969071625242cb433b984625d44bb8eb080e734346898c8f186a2b0436993c5066e169467c87cd0fa221a43e1888327ca0dc41b792ad0e3201cc0a482670b2612e2190c04706f200cc1908067214a0a6c19383d106ee0cec1ac8cd7161a321410487c923d50d6615b821506b20d8c10483df0fbe1f743f187cb23ea20d42d2838b2f22404c6378c65033e21321b1caa328965f821accab51852261c4c182090dbe5efc1ef80e52126168c3ee84bb276d0cee61d8d1f192a1b7c2d287d111065aac38d871909f63422190c067214a095c023803306ee0a6c1e8821506420ceca7b93b9233641fc3118c7e86774a5443887e524ed0c861908551192e30f4bf28386864321e48fc92950b26166433d8867104e1f2c64685a51865060e0c18a07201907ce5838c7d199e275c6c840f18d0a02ce30695ae815f19e45c3407d8536067cbcb4073a52a3472033c033008e0de41bb807d09e202cc033858b092a0d640ad80b7015e164c33c85f080cf011c1bc807d016600cc66a8067008e0de41bb8073235213c401980bf042a0f4485494f7067619ec31d86a10502445a05fc3d1236102ce0198073008e0ddc03e8d4b19aa13c41e89599017e162c24a815b016e02ecaf180af0cf64ef40cf86fb23f202cc433887129ee3cac3e587e507be5b7464b40bfab320f4410a81f30df621c433c87e5017e47e443c867b0d420c4c07883dd215646b42f08b5083e73ddc76890d32336324468680ab1a0901f6039803307a2011c1bb8379043e01f4817832103e60d66308875b0a325dc219dd1a90db617fc81790e110fa19e45a28a7308822cd45c083372c290c86019804706f2087c03e806706ee01cc1e8902f03e7085485491b10de6198474740bfa9ee0f7c52e407d8066011c1bc821f06ee02fc332803307a201f205fc21507a23ddc82a90a880e700cc34295171e3d00ce190803280cf36c463e8dbf1a2e369402ac5992f7d00ce7a083a70a1e011c01980551fde0a1c92440558fe2011c1bc8055023600cc05f83a706761a2c1ce866b0cda19ec1bb86cf09e21a9476b926b095610046a486d1089901560238033017e0e9c19d857706ee)) (q (ReplayFast.packedGroup 6 0x421c1cb13162a101c1c146898a324eec5a38395016219ca2f8c6d30db217c22e7c5cf07da173c27986892e861be433c886710ca2c8459b8b930f6a49bc19785ff02361b5e39f86998a0243ea344c4f326de143c1d68689269a219443891f5249e1f9433c8fc52e8619ec34c87f714911a6636b8699164d1b5e36b860f169e2d548d98b4c8daf2cb459991b316551a2628986892489173e2e786c78df2219c3da867916e62c84b808b368d8712540fe46998c1e2d222e7c5cf1f891a4603d80128d1b1b5c36c8f888cef162c46685c48cb30d7462d46498b16125493586b70d6a15f43d8943f03e21a2c0588e851d4d18465c28b2f16ea16e45bf45f18cf22cda2f6cbed28de2fe22e7c67b1492172e2c98f7a87db10641f6441d814610749934423ae3e1f5421145c5892a4efc2e286c1073116f65978b290f4e2cb22dbc35d165116cea808c508b6349ac35b86b50b35168e24a8bb08b3750fc82b867b2c85165e10381d48aef4eac18597130d0a183413d967e8aeb014c9b6813c84770d0411d455b90ce21c43da87cb0fca3f6a2abc86510e247d43f297da8aa30014a904539a95e5cdc9ac4515aa02315227fc0050759137e9a293350236187cb70850121fd130e74b92a3113d052e09583510c4e53ca0a1c14b0285130614d9638897749048cd84b98b260ebc39644b38f821ed4311950889572e645d18b9b174e081c078931d173e28b45d543d58dea0f543328bb4804304a40104429a75210a211dc615047512662c78fb8892f1b34a6f44878a763dc2240c6132039030e28a80c288fb4f1c92a447783c2130a068c58d01a1116e3728f10889b0034b94439b80be0e6a225d14b1a99031602680c481fb00fc07e4441872e196205ac04d0169068609581a0887b1b74a0e439381260e4a168c0eb05a104561568115244d10ceb4385da885f5aacb8f83fb875e0fe633d89ea87db557c23e43c58126025c2c043b997e22eccbf08bc287670ecc67443b5af223f6c5f243b390e21f9443387cb0f6a35845f08fdb194d0e36443923d06ba2fba1c3c20d0d390e16bd68bce87072c5491e8b1686ef32f44438caa86c759445b7435d82564c349be86f686b304acaef970086af1a1c446433ba6c64bca191c3d122d645f4180c07f08fe10dc3d742a783e2033a106c20d041e02c212fc5870afd095e0f0922484a30aac17342359d0a1a92118cd2f0f8d07ce4b680f30fae251a0daceef036900461f680112869078e191830905ca129c35140d5840e03520e3cc312e0a306209ccdb1040e345a039d573040e164c95783de808f1a1c7fe866f0d760e1a006c00d00e6003409c804682871a4cb9e93e92b7a0a9c1804139a57a1a343ac95a7079d011e896804681e725b490a404781e6011c0064135ad223552023c235008e095c1d5897f064e1b0c11882e8825f1a1c3a78e851f85011e0a1890b008d01ee3439516808f01ec1a981f3027204d40978235008e1a1c3a788b506763fd41fc835d06b2071c26e8679168a2dec5c0879b170d04e611a835680f7242c0f98235027201ec343825103c61a720f9c047046a07cc12f8fa12d42116a1accda51b220d642ca8db086b3345c1ac8fe8846b08d4a2b8f0e85330c4ca7a4235829e1b3c1c182350b1610f43864235808e0ddc766823507060e1414c867906c50e1e4838048870b440c21c85bd0d220f3c0f48f3287073b341bb804703e70d4c48581f30cf23fe21bcc42f05250d96409854686c72cd45a28b7116ae29e45c083b10f390d86b0e848686bf41746df40498d0e012479d435b9b224a7c6ba4359999e0ec463e43578b9e22d419d8360867b19846da42999a2e3ddc14c43018b860f3a14ccda5199e12cc63e41f383e6345a12ec067158d08c634385b30d4507ce0f98db080cf2ad41d88aa2808f011c43a800c80934b7c39240479e82019c02486850cee4c74023418989e2062492441e78d3619ba0e3c70b0d3a19b4880815a827700bc24c89d882671a1c3a780df8d323cea024c0f3001a1a1c099869d04ba09443a780670d9e04ec02480fb0a1e078c1ad86ef2c8a14d4b7b849b1ff9012603380df02660034343869d04ba1bd44f8951709ee10b410f830100923b6a09dc00d0d0e1b3c09d835b0e1a071c3b88ffd0d7615d439241c7ab4e474209dc00d116a1d3c1af870b038d04ce06f800d0d0e019c3cc88b506c20d7438581e7027604cc7fa82312a2e272a0f3c4330d0e545c225829903cd071e48285cd0b96071a06fc00d0e9e019c0a180df1e8604e44b388b513620d7a0a1c3630019037e06f800d0d0e019c367825d0d3a0cec1d39677028604bc2f684ed09fe3fd439583cd119d0cee00686870d3a094448581e38d0e13cc27481e30ee21aec79d97350e49078e8e88f13019217549aa40df801a1d3c34380670dea1b3c3cc833b003200a4016833d0c2a3fd40f183610cde0a6c11882af0e16046c06f9517043e0fec1ac83570cca198c3f98ccd1a2a24ac63d43599fae3a1a1abcf030dee219c43888070fca0d5c1b2929f1afd0d5e33c873d12c225a4416934b167d037e3a78905092e17344ee80df019d0cee3cc800d0e9e1a1c19d8361026a04bc7fa975d005d0cee35f86c311610bbe2ff864885b311dc816429fafc601f48f5406786b2019c0a18235801a1d3c343850f0b220d5c29c8533084e) (q (ReplayFast.packedGroup 6 0x165ca808207202612c21bbc6f910e21f9443287bf23ea219c40387b52eee0ddc0a58c5313e635b4a5a90bd2622581c9eb956b0cfe19f42d3821a86ef16ccb808d6285470e6415185992e3e0feca1c42a3876a33b206ec81d100e5a8cacc82ad0c2e03746058c03179e2fb460a850529fa17fcbde40dd8fca0ab424083a913025a8c06e81ad29fa3d544ae41ad856e2fec48c891b1746301ca5a93112c0e4f5c33f867d0b564c2206ecbc717821e9c5e240d9834a00fc06c86f10df2219c3e58807035a0a8c32c80dd06ba23c4bd98cb085471bc437c88710fca0e341bb82a324ed0dde37881832c4250e4955812b1ab106b637886f910de20d443387cb0abe0ecc1c19573181503660d2803f002206b41c283770cb21b6447886f901b25eb443883b110d61f94a514377800a0f441c6837705460ee48d542a3aa020a8a1dcd34d10e21f94a1c85e107bd0e369a688670f6a0e64a80838c876b5c0461a438d854633b440f8c2e870b00fc0d293610df2219c3e583b3070a302c6018bbd097e2eaa1c2c03f034a0e0e9b086f910ce1f2c1d9886523ea5904437883506462fec5f28ba30e922eda191c5970e2a55ca0d6c03f034a004426e84f1035a0c8c32c86fd11e221c41ae97ad0fca0a8c93b8d708647185c30c934d10ce1ed44038323269a21bc41a80050a5e0dde9a688710fca219c40387b52c420d2c44c823d0a720dda191c3992b9e298467641ad8c2e18649b086f910ce21bc3e58807106a0ecc2978bfb2b9e2f9201fc1a5002219dc24a8bb10dea069424a97132b321be443887e510ca1efc8fa886d0ff2219c40387cb0f6a004433b84910b16233430b8649000a06b430c845307060c8c1bf832702de0e1401f84dd248a12b4051842c870b037432c88f1053e036206eccf5070a4a7c680403f8706125401f80dd05bb52d427d931081bb0374a3783b51839037662f807f0b2d00fe1e886f51fb223c4bb5832f007e189c30f849308de11ccaa1938923464544a1c95a507de03740478476835b192424a858b09e2107425680a105ba0b5c35197492f2e06b409d43838bda0ee4a3782a317ca165c5e041a5834a0fb4008850f000a0e74acc858f071a0d8c27986f907060e74acc86f910ca47d443387cb0a1e00141b1858f071a185c30c8441296619ec26f84e12ed6166c28395248b3701fcbce8cba89c3319c64185ff2a5d137eac3807f07a51106acc86f910e21f9443291f510ce1f2c3da84f3088223c426f860f2f66330a26fc4df191911062208c32870721c43f2886523ea219c3e583830766138430783e1177913865d58b9714aa2e7a0d2c011073a5664008839d0b1e0e34a2b81a486931be443288670d06166c7ec976b0c4e187c1a443b39e522f3a1cec4f30d0a52321c6c3a9055a3ec4bad86b9073906960d284f300220d8c37c838d10e21f94432924f23ea219c403858f0c2e186427095cf05460ecc283859b07ba0f7c18981fb0d4617dc33d85932b0e4a746bd459b99e25d8c61744e18df221c43f2886523ea219c3e587b507321104307835d1ad10696279801106c61be41c68617000a47f435c86b52d260e1c0d28618870f0ab41ce41a589e6004400291fd064e1a8c33d86f910ce201c3e587b506c64dbc1e881a52b9e0a8c1e98e631c9658b479c963c834b1be443887e510ca47d443387cb0f6a0e6422088f1296a06941c39772888331c47ed8c20873333acb808c32871b21c43f2886523ea219c4038383071a573c5ef8b9b0c1e2efa1c6c8710fca21948fa8bed1782183c5ce438390e21f9443291f518062e843078bc486c74dbc279858f092a192492284ad00a2028416e82d70d465e5c4ec81ad835a02c2008c011070606541b1850f075a0e3433c807b07760e6434686f88733185c0098399077621c43f2886f106a21940ca861100e62c945a78b55169a0cbc2ff803c87771a1cbbd95330ba20f2c097439990e21f944378835162201cc58d438da7d2047495e844105850d8e00886872a2e0e0c00881950c2e004c33c86fd10ce201c1cc85b72ed61b6430b80130dfa219c40383990e9e1a1c313861f06c6550c1dd838d16d62db21ddc6ef2a6617443928593248613747e14399962a573c58c41958e9e1a1c0ca943f0d821aec1cc8f3a87070d4c008c5f10b9e1be4433886f10e21ed441a87e5002216441c1867917122d645908b3711ea23dca3d9277040e5ddc478976b065e0bc41dd811b007e187c1209473214e216c5b48b7d2ae617ac284859d09c10e0e00885f10b9e19e41c186f910e21f942cd886f106a21942d888f12ed60cbc08d861f0dad16c65978b252aea2cb22cdc689161d0e0e2c888cd0a26415c2cd85930c2650e459186690c6100462f886c7002217c42e786f910e21f94437883510ce207440387b50cf216c42de86892e020e0a344cb112ab22c6a2d8c4f10b1612540ed4105a70e056a008c0110cf22dcca808b20802317c42e786f910e21f94437883510ce20744038679002216f40828383969655645b74105820a0e0c1de8a348707101c51a859706c5004630b858b092a004492284ad00a210b4309851f0b35004624a97130be2173c2c588cd0aca19e427484f70706004434485b0802311548e4801123ad0e0e1d685b08023023c03186f910ce201c43283830b6e23c4bb5832f007e187c120873f0202) (ReplayFast.packedGroup 6 0x513c059813c821b003460485112dd61004a27955d1b621644566914b0d9a00a4098810d160231dc9c987b9107e04dc11e8245030e2e1a09bca430a3636d409b82b0830f513c09885910a222b348a58005160231dc0068c0927261ecc427810b021a5574b7591c3005214ec3668a430a36061c838962519920b9c7d492108847219c432881d23ea108a255c5532041127624e870c892707a40f593fe8923547c5754477a15a11947564473802e3bfa237c2030402337a139c45508a602ec13943898712114a118c60704611116ba68a78888300a400b826485eb36fc1af8713199d088611082f5264510be277858f2f9617cc19e85dc883b1e7c8a790fe87f7410c4e1946887db182cb508e888367162c24a81b280ab04ac80f805487c3181c4fe43cf8cd619b4b2c43cba1da417a1e0c607287d0ee613280572aa90ed63aa85991a750ece608812b1aed0e8e4c484ac874302c434e4259876e166402a81a704b10e6692681cc872704ac6bc438d82562dc21c4d5eb246d0e160928a788707069c6004377abd6195a1a4d0f30e350cf605d848f09ce056a18dc83f0c510c2e59d953485a3001432442a38a061b849da4251833e162c30e424f8a9e28fc25741878c26061a0d0c1a703425bf2118d057287e4e9ca268b5b03e2000a09bc33d1a8d028e0de935e80a7014c1324015802a009c21696a880b3028c09b842700b1082e343930f1e761c940fb8e84812b025410541c78c2a094208ec9f10ce20acc01740d9931a5dba059c5911f96429c770854d049e0942055d329046101560d3937680230034008401fa33e190c88c401d8b222b4c79740118022199430b86910156004400e86850c1a5c4cb518fc5287e007c27880f10d420c4c02a80b325ee157ca0c8c031816280c5fc40b38cf22cb45978a031655015600e80ab2d46004402a92f71f49015633c8b24803f183400886652cfe099c3ff897d0db2230c3ca832f077a48fc11c87c1040e1ed4a858b60803b02ac008865f0cca059430b80b3003e036400e92f7182a2ffc55d8055180d007627883552b32059408e8951157631d4a80801d18ae32749f740d989e2162c24a85c503b5007e00880ab0166197c332816517b6354c62483bd003e34f440f81c71a8a0c4c9c7401f8b8a007a059c65f0cca059467184f126ce19e45aa83a9055a00fc1c3848101b102ae05980ab25ee00420e3c6232a9d06b61b186c28157004433286170c32197c0b2811d0cca185c30c807b0cbe199430b861909e206b424a81c7157602ac34280f10d421bc418982a305a2081c1f286232cc90b4663c818318d21c4c62f42a3a9f2308a055c6f50bb2320c6138c6d01563c9a0e3cc19187230cc18580f1034e30d44288c30835b197cb8993512a02315a059c0110cca185c30c807b00220594332865f0c2e186408e86650c2e18640d6865f09e22aec0e382a30d0a5a3405986a10536157c189933d28322ef2151c6f50bb230545ff8bb90156301a0e3cbcf175a2f1c46f8bc4835b197c24a84f12e2630549e18bca823b2e9c18584aa822b195c289968f088903661a180fe81230ea4156970d01460284240809112ba26ac1d18893131a123c339403f87520ab444f970d09020244051895d135609fc1684011802200fc06c83a9055a04547fe83cd0796123c09740d9807e004444280d9063606b40e38195023a3c0c34383770545071e0ca80d9110a0c6c08e8f030d0e0a8c37c886f106a219c40e87b5069216440e3832f2ed6187c42d832725324c3c26e849b0bc6164c8a241c7838e30ca151cf032c420a8c37c92ab10ce21943e583831f9232f465985b9198d0e0e6118c752b1a17fcb7042a3991e30d46818d0f19f2069c2ff85070e86494441085930ae212248a241ad807e065400880d9110a0c6c08e8f03035a0a8c1bbc6f9064721bc43888350fca01ca18dc687000a5dec2e8870d03c60f3a151cbc517320e245d686d910a21be45e188672ef61f2cbcc41ad97f62e8c5e38bb70db2069c37c92572fc5036624c83c109e64d543f4930e807f004406c803f034b1b3406ec5911f6100fe30b8011034a00fc06e80d90b220a8c0d68323040e0c6c36c88f12ed60cbcba786f90236187c1d8886710b6330c3e590a70a0e166a18dc20718e230ac49381a707d60c6cb5c43239a1630f464b88f1034e046c428886b214e01fa0d6cc790306332c0d68da085470adc369934d10ca21bc8fa883505460ddc191964086ef4d3443386d30b220ddc478976b065e046c30f869910b50dde9a68867103a59846198c1928725c14a55831bae5a01fa151d34d10e21f9443387b503065884a1c83d30696131c15183dd07be038417981d720960c6ca5787a912ee25d43f342a3991e30d468181ad834e21aa06ed3610df2219443891f50fca03741d482ad2d46260424081ad18162f3c10394fd07ca257418980a30bcd06b6156848107521f940d682a30b2e081ca7e83af07ca0e84189839285472f142178b98835b06b45e340dda6c21be443887e510ce1f2c1d980dd0546300c5de83e117550a8ebf096970b2d03765fd818317465e745db40d9807e0694008861701b20ea415696a313021204acc86f910ce2194437887123ea20d43f280dd05461964478976b2f5a08f4b8684c301462572151d5990df221bc41a886523ea219c3da82a306ee)))) (q (q (ReplayFast.packedGroup 6 0x13c43d582a5000607d42e6935b032e51142588ad115960ad456c813f25210a963d886c1287d03ae07584f70d49062626b8189089d04162c586b7168e15f408282a507e1041635b858b0afa2d1c08282a589d213dc4a080030d3d0416050858b020902862c583a9078a12546498fc72a62260419382d505d20b8405082a500063a1435142d5892a162c1d4870d1f8e54c44c08c93078a0b9415282d507250b9619386b90752260417287030142206434f43779dc20dda324cd1f040e36e21e2c58b078a1712318c6dd0a064eca040c08118dd187e0068b9e8c3b5fc4767442f9ec610ba211c5050845136e26d9472846b08d453e451b8a365084548451b80222a34249c4a10a361daa11ac4f326ce3f142c788970c3a2a4c347823509265aea30ec6ff150e1b949c783131f8a19ec3088a808c330ef453e45778c1a099431780111519099644b8a7d263a2a4c54094bf0aee546200dc02d00360992309c3130cf6505a29ccced0c3a184c29c8b6f281a186230ec61d001a2f9456f8215028204943b0461d8c3a35c4a1086128c3b33b4629861d001a2f943099273047a188c8398d6a8c3b14e4bea8b6e8c27184c6b58539227a2dba309c0111add14e6676861f0c2635c434386790a7235aa309c00d17ca35bc62986791ad6181c7668613047a35b4aa786850c3a5c4a30fcc53001a2f94a108d710cf235ac76689010a7118761898eb50c591866629800d17ca35c467685610cf649cca5a823d10fa220c69c87b50f961f947ed8caa8c2700345f2862f047a5dac33189231a4918461de9416888f111c2e9460f8d7e1c022fcd4e10bf118161978ebf24dd04f680380110615043e0a0813d021e14c22f0ce070e190e4e74283f08623553cbec9272846b277411a42b592625d4203cc31100f10a8628085832a990a66b5f87b324b2213c3fa82a11c9106e6282812b2951051610387e50f160f9414c949681bb0ad40a28db501ba35e415a8d1b0372334c0068c1307263204b8094830f760c4c3c485e70132525a06ec6cd056a06e406e8cd2856b00346098b911a360ad41c985e10bc756040e6859b8f0e1e2492587e30b360d422f0cd1b040e277c6da42b597223a342f041b99a3632041d8800d182606e46da820701aa0ad41ef41b9828a06e215ac7df034e1ed46d49345023640241c941b9972217840dc8dc1070229641f680292b4e0ad41ab41b98372178a2f8c599034e4ada0dccd1b0c1e06e499a94b10f6a1f7c30285f11b6906e668d83b70c2245743e587df0c0a36d43e6924b268a0d1c0dc858d0725184611e860f05360ae45c8834703721c2ca7f860f9a360edc1ee87df0f6a4d141a381b90b220e4a302d7e11a3506e668d83b7182611dc44181b9268a229c3d987b5040e213c3ef8db522ba4d642f8c2bd028a2e420dcc11b0726429c6ca83490b4e40246d441459a36051441e8dc1077a32020a2d4b3028a47a47bd41458ac205146bc86cd0b1a3ec40dc950d182506e6669867b0be21ecc9a2811b201243fc6d48517034e06e482c45f1a3ea213cb7e819f034e36a426285132846164c38e8dc0828b551c6a885610a460034609812b0be2334cbda86cb1ca637fc0a28141032226ec9fd8ee28be304acb5f87b30f76213c40696fd033e069c6d48e93253e365209dc1b102750e66092939304060e6216cc6070b16125428c842905b117b64c996aa8bc7003460945e18cf236ea2ecd3f300225fc22e7d02f002241522dec2870e0916e60958c588b6f141409594888a3b167ca0d953482d3133452d402b88b209ccb078453282a00ac0b48e9882ef05bc22c817704e6583c2299415005605a428e417782de40544fc93cf2b5642ec7de81771de116ce2c58a0a8b630064b8545658aca174a2cec38d163d03ce1f880f316cd12ae25590fa8b370b1c1f245978dbe0dbcb13928889fb18143748ede89831ed440384fc8297201c3da814a896312c42604553824a080cb5c44b18962336a27ec34d0d5e552a258c4b11a6e1a1c2588d3713a626dc2a944b1896234c427e855f8cf614e22a9cd35096234c48c384252a02348229cd05f0d3a146e24d918689fb13f49398c4089fb08f42588ecd1a61139e27e8718896312c430b80131a6e276c2738c9b19b6146c12294a52fb2292a28dcb5d0c2e004c69b84e71936336c2b08c410cf652d427ec4771105139e30b80131a6e336c62083bd09c22d7412292732fb23e6a270cd3909bf24042b044c1801a2f4a258c6852e26153c258950709364f72258c4790c1a34c410f8ef9144d11e63068479292112ae28b86c11f16109c08e44778fca1ef43e88fda874b25741d242cd859a1a7a1e7c2ff09f90c460b78e8f0406343a185c4ab0aa6364a131c4eb074106ce9fd8eed0d3906b623b845d08d63aba059c22b001a0992040c19506222cd404084290165020618881ad18ee06546428495010231f41e087d3079e098c014830b036502060408311832a32140d68c7712b217141688c3b283e20a4632430b8a26146462c8c650b3e54d41858881080220d47e9924485631ab426085fc84c719ec1e041878b3e140ca9a960110fa22044038835285e4a7a09bc3a90d9617143038147055a098c24089ab12ba0c448388eef070e2004b0f410d848a00345d440b38cf231f2057d55d1b6202bc0868a43000a16442888acd001a) (q (ReplayFast.packedGroup 6 0x38cbb58a9886131b7c1979273296a184411e887f062618cc3e197a306f107ce24a844720ad076e1848310817302e44fb81eb0bba12540f941ad835a076a1d2c1531ef90e8626a926e867b163c19e43958006242a086c6d502190e4e34a922082d705bc0b54387809a3f5a068c00d01a1084e36f855882ab1b940aa4121825614140d38121042644520a2c145101d0d760929570818f031c35795ec86b3351c6aa8ca319ca081c9f1434f859e31341a78c1b01ea3114766823d266a1ed43ef97e118590d3e7668607230e08f420080032ade310c2db8c3e859f3384623834f0b260d741ac82cf19421d543f88f3317b2403c0fd949886bb0b3c6508d43069e000c1da434f8eaa0d3c5b19419058e0034ae98bd886b3311c67086cd0eaa0d641908d4286b30b3c6508003188e33841ac8754869f0d3c6704357855a1ae4bad8356869f311c167834f19410d661da97be869f1d5400684e117b10c3625382e8859f0b3c1a786c9068e0e043aa8ce108ee220c623931106b20eb48fe926b06190d663aa8ce108ee220cbea94b4869f0e0410f43198d3a184c352430d876a350a167c00d17b10b360798ecc8443069c1ec90f882ef05dc60386850ac20b320bbc147059a05dc6028661064e49245eb417782ee302416681dd84b641ca0bbc2cd0cbe44f46024159a96a21f43e597e303ba47ac43f87c3077a1844b6b95fd06e20384167810304421e8c2d692e5040205620a3c635178e0b3415b8919061a302c36d817718125684433886510e21f2c8fa87bf0fca2e8ca5a93110cf619f40a380212cce4d648f596d703ae03841104147859a051c18c4177869e1bfc5eb8bf1086e2e8c31a817723c62a2a1a7d1e32f8a0d3a1abc3a9070d0d3e5e380e32a3208541a7430da8420c320f1d533000a1a1c79d85d103c6214c105434f8a7205040938f98861b3024186831980223012188cf3b2546082a186d13d059b0b3430382a518120c341888f190e090c468c3849b0d490c361528c0917462f1c16686072842302c337867b061a0df4a8c9124861b0a943828c0885c319eca8b42cd980a19e458d42a596360b8415282cd0c0e301c3438357124627c422b90030c5e053c05242a596360b841529186859b2c6c16682e18cf23012166c91d263a4f74152c40118161b4c21282a525725a52152c495013e4362139d14b085d0086139895305c200843d08cc68043323c18682a50a7218d4188800d176e308cb1091e3155e0084166834f1966332c2d98cbc862318d464f8311134e32cc0c6843706fa45fa188c273061a0a9429c8aaf001a2edc09490eb28510c3611e8ecd04e50a9615282e1999209cc64f800d176e308c36c82e1198e198c37b88670f6a0b96a7d8ecc85c300347b58bb685ab0d7429c42a5854a09ce1398cc4854b1bfc15291e3155d0b3609495d90c0a1ecc31d961a84e709cc647800d176e308ca108ccb03060f441668b43048a0c42166d421199600345db856128ae1a1464f8cc70cc255ac8b7837d155d09ce0088cc882ef05bc0a9817722fe09ccb07941523fd0a96659847d193e105c61182a5198e10dc0068bb7059a1ecc9c942cd9966308c0a986e50f7e493c22d8549075e164c9ff8182854b5b6427e945c84cb161c89b4235966a2c7c1ac8b7083cb377473b845f1ce1076e85d90b308be3ae20ead581039902860508b34833306647664167801a038a087c10f0d8210aa071c51b00d72a4c0b38a8503aa2a3407a8a8b00d6038c54181db15221b4c37d860708462a240f283c083b7075454680f500d61b2c44b86eb0c121c1430396a1287a3c64305869f0d4a26f44fe41d583b601ac0ea82351521059e0b382651521059ebe286ff02ce0a66342847882cf2a0c14c8167150e2a3c21b80c308a6471c2e980030b450a662c8889709e65f2c4f085fa84cb07547468a8c83cb2a4413285130cf60792132c67b1522075454680f500d614640f2c685151e198cbb88a4881c71bfc54881d512a62a32035ca8515161c3c54381670a0607941328a8d0a4a116428186dd112a224420284092a2e544433d88072a6a1474b00929f10fe2204b7f8815106a5be42f284b701c6138c40192e50e6a2174300806a84cb2a1ca88880721d648f20f2ca85150e1c3c0b38a8b1506205c43781e51522075495a8a8d151e099476641e5902e2204a9a867b0f422a3ca0584dd0d39076e0ea86ff152107560ea851b15250756540861903ca50e40ea81db0b2607ec54485991e662a2a0f2c65f03c9076e37a8a810c32076c27d943883cb15dc54741db95222a0430c83d2832f16340a041899e6e3cc42a08f16827f00345ee413b8b722ea2086c6db0dc2366207ac4f30d4a0c9c09d80f50b1e1b2c30384f30e1a4ea4006862d2d421a7420a83a103b60eb40f481e5021904ee30386cb0b1e1c3427993a91e664e3c00683270c5a5a8434e832b082a0e8440c81f103b60eb4086c66d074904160d3829881e70b3444640eb968a2e541db8b56814b3b0c18c40038006027e0ca84288007000c2c58495061a5e5cba4974b0cea19cc09d81af0d821a2c0588e850afa027c07940a1821a31f2001c4950b1604143868391072a16043d886bd0a26000c1f884af09e21eacb0887228007162c05081050e1a0e542c093bb0f62147c0c485210a260e9c9948e7901d602940ad805109e6) (ReplayFast.packedGroup 6 0x14450287f50a0a208c52f878b04023d6c0e588d1125e046c1d5837b0c1e3752028c05102be291c1328a2f0116023c0448429143a141c2b88a5f104607ec3c581cb023610320afc05104ca0194045808f02be26b450f81c70a7207243c387830f8649642b9856f0ae247ec50685930d521abc375855d1296052485a41c980a2057c1328a1f135a0194045808f011a072401083b721f20884aed87cd0a021aa43578a0d0f864d5c37585930aba23644a541c980a2057c4d6808b011209940e48201117a072c08d83a9038e14e404381b4838f287c4d680650116023c04485230fea141427b882314be1e2c1008f5b039622f47a8817682bf0194132808b011202340af89a5038e1c2c1d583a9000a24544b88a09076e43e436e88dd0f9e4d5c45b87890b263d6c76583d113de107427e415f80a20194045808f02be0f8c1d48005090e267c3e788210ae5057e045808d06ba208c41087d1110243e40e383a902be169caed931109f50d76045808f0b9615ba0e3c3e300c9057e1d4800512dd01461328065010e022c0478089001a071c51789c7125e21dc10387870f061e2452f924b24b213d43f185010a0a141c2b783a9140a28742c986eb292615744af94a1073249bca8483e511a2046c11e831321c6057c17483f300a2108a0e3c265001a022c04781c710ee1e0c92c9023122a147c1ae89ef025654fc4a2435dad8a01920e3c51f04ca021c045808f0112240c4d2902310461e2c3e88f5b06ba072c9608999114a046c4b181b595ba3e2c01481b5038d099623c826509aa0994032800d0432240c0bb8877040e1e243f18f4b0969099623c84bd096e263c1d489c700ca099452388772db61e1c502880902564a7c37f8a1c84cb12dc23c898f0752099403244bda842019225bc47900ca1b2425b85210b121504804811b097a5af44974541801a08640bb955b0979148625b808b01121484006821902ee539429c452188f2022c0448a050a421f3c3c48f5b09a9148623c92c109a912de25b808b011a21dc3c1884f25820e2c1d785208a4b0034486452188f2019425a84d5801a24ba25ac8770f1620e425a93fe896f022c044800d09a911e625b84790a3f0eac1d480050a3e022c04688770f0647d442790f912de4cdcab684fa8a3f240c4b1899f25821f4444193372e8a13ea25bc0650d92022c04484b7135a161c7d8950d12c6135648192c10f9e1e247ad84d5133112de04385c5096e0d8c01044d5aab6072a25bc3b7096e0d8c1ec44b791ba019425b91e3117912de15b806523c6059a243c963135a4b042e0890288f301942c5913680cb2704045808f00ca290443b878324b211e4514935f204615bc50b8a630b2622ba23cc9c100ca290443b8783109e135423c4065890e27fc36684b714520194006851f00060eb228fc4b706c628a2243c4b7145200342438928896f022c044851f10461e2c0e581c9023607ec20689ff1eb612da206c58d2d921a5c87f84a5093617d420687388a3f022c04787f50ade15c44ff85930a0e568c50b451b825214e227ec37d209d13ee49d83b7126913de045808f011a26b450f80210a7252b487c44f58116023442784f5134a28bc87c897089eb213c92c808b011e023481185712036263a271c0f51189138609380e289af02247ad44d5a58212da25ed08f258112de0068928890f022c0448f5b0f06213c96084798006261a22dc00d178500ae0b6802b202910be6258ce51aaa5efc6a3442b86120854851811300223dda214c0050a1d0e0e1c18bba884700bc4ae9730860b5fc47c6411382260c1220bc5d91bfa1c321c2c385163d08aeaff84871b3106d6116822b036a48ea20ac4d710bd0dfe1bf95eb02821144b3585111efd0dfe1bf81408813114cb0793fc880b1974b078eaa87ef05bc0a984370056405499d8fba87e300345fa40b9842a00141f8936f01723dea17acd9105ea36921f8c83d042908de43d8236841f083c27a96c887b300340bb43c5931a033c39383030d450f064188ff286ff1444bd343199662004459a40238052008c56e847286231e7c87d40f3865e425493740bf862203cc74f80be8147028cae04311a8420742079c31101e62ac2188c1d10dfe0c441bf815886230744be280f315622aac0e8800d01c6508455b8a95065e1b7c18c8aad06fe05641da831100410ed69d084f90e0a1e8414683611ef50dfe0e884590cc20a6455943198dfe0742188c5032a22201c42d861b247903ce00680e3152a3b3411e81d1284203cc55b875d154d0c26006837e83a32ad40e88ab1001a038c7469501155507460088ab482cf035c37f87a114ee059ca108a7a82cf29ac5338a6f0dc20ef4279831882b32a640068159059e3b3411e80e302ce53a456b416782b20b3ca108ad9157200340718a990abe0c220accab9001a0fdc0ac816715ae185c0098ad9056e074455496a315aa17fc56c96a315aa1b6c1d480e32d8a000c5658acf03722a620e8c0e3115a22a419883b714964cd4a5894490f6e1ecc14d82ed03a203848fa968d15aa155492341598c2e004c56c88a9047a00340718245048229b469c856115523a7c33d8a9906621b7cafe8159282e03848ac962a82cf0ed418881670c2e004c56c934d10e21f9411e867914da34e455484bd26b23cb4a5743b58dea185c32f821f15aa5a8c1fb4311801a))) (q (ReplayFast.packedGroup 6 0x33d437f8ce917822554a88423181ae03d4a454189801a2f043d08cf303125a8c5a5867919de517411e94e9185d0626b89868519e6004467793dd2cf63ad20b4c69b01f21c9c39281f7060605a448785d4829f0854258815908de3adc8668737031102960528cf3001a35f407a8539047a2fac0a7829b296232bc00182531acd053e6be80f52d1a223433d814e8367126cb89414f81ba1b6c6798539040e14e411892e31acd02963048a0112a64c7469481b304b6053c500931d01ba1fcc13d869b0149096ea93930e84a708f40068beb0b32574c62c42319402094c130865304b6000c16c808704610b66001808705b101060208f6c888b01047c740fd808203f2213c0412bb90e6e020839a883b010496b431580820c5210dc04104350f8e02084e4872301049fb437b80824a921aec041227d0d560208766860b01043b142e580821f9a166c0410ec90afe02087348577010443942a780821cc2152c04110c50996abb970484bb097410182011a05097655f820715e9088638781cba84200aa09bc02b026e1a444a994211a7d04de3488953001a2f54a808e8d1a4500ae0b58dad00563504be281371ad105ae0e5816b04422e0a0b5d13d0022369a015c02b02d6478c6d6416b801a300c0b586630cca31c46d58f6b1b4d088633c8da72a023a346b4416b801a300c37a8c7102d65dac8988da6805700ac6d6800d15f6300c9c58c7080572bec37f8d85005635a40068c0302ae31c2015c02b1b421bfc6c28afb001a300c50d8c7080571bfc3d08d851b5610dc57d8c7102a600aa0e8c129098105ae0088dac826f05ac6d685230dea003409b416b82d6072e0068c0282d71bfc8f18d8518e2055c57d41379ad2300c095949f1b59041608282bf058a391a082ce2f057638c2047c65104f1023614089ec81171abc9a440899d8e3bc43218f0a80cf133415340659b7e08646d8405b958e019405f805b15f2003407180671d1a041457240878d0e0b32033c065010e2c343438067001a038c05f833100b62be40d3808906264cfa044c05b15f202fc0d3800d01c64ce412e811307d5021e03280bf00b62be400680e3076e069ca249775222a576c22281132fe21544578406580ca2b942c886cd1f6229e4746902680cb0034071812b00b62be41d08aa280b7016c0ca8b0c80b7016c00181d080b7019453c8087204e03d402d4087801a038cbf88679114e2c1c07a811280cb003407180652fe2229c1b1811280cb0d8c02dc1130eda2a8a028c141042a044c182404d9d2e0ab41d794fd2f2501060268479009a0104433805123e6250c02d83af2ef64a544af405b809a010407a894b28da0192026c04110ce47bc0284041801a013411e80411a72013411e87cb00a23b340088220809b013402087b500a2021c09b82e4809b072c3da835c808302343c28041001a016c02686791d1a019443b8a3280b70144a9080f5075a0f8c02d83552d1a0e4416191f3141d016e07a8051010e1b5437c86631c060b3a026c06510ee2392020c00d009a01043c288d500b603d433c891e80b70194028887705490136026804101121e14032800d1eba21dc0bb404d84ca0106026834701121f2c02d823d07c60104110405b8f964b043da95091269013604487b5009a08f4a84805b084a11e202dc0890f6a013411e83510236195c1a586af010e16441bd853700b6145c74e808a809b02242c8837b0f6a107421386332532013424a808b903a022c047816a809b16443da842725322074045808f1e7e013402d816b82d619e42b888e2883b10741978ecd08f30144008894c883b022443291f50f6a021c1a6811b1d8a1074360851701f60474159867b00ca0144008894d296a1dc4529441d81121ed41a6811b21f51036362832d069a046c32b968f12b90dee0d2808882d7022c0478571144102263e58087011a02240b5896b07c604dc4fa416ba5821492044c08d103a1e14045808906f600347ad816a84cb003413243e3802201421bdc0870b8a00341bd82658f96019404588fd2fc623e2046c08d04ca0034045878500ca022407a88771eb605da132c08d0f0a019407a88770a71023604683e3011a19e41bd8264811b20743e580650116023c04689f50fea28841ca800314a643e44bd43e38cf223821ccc6630d210dee3c2808b09ad0d7602882e580222534a84891e84434bf448f416b8116023c0b541cb8f96022c04681cb11f23cf447e41cb8f964b043da82e5126905ae48687f512290196006890300a2004449d8199136501460288221114a003448180650f0e492c9c9893a80cb014411088a5001a240c04481250116072a028c05102d60194132c00d11a901960b5805100ca09948f1888e84cb05ac028808b0112080409281c50f0e492c9c988d68443478c032416b80ca478c0b5800d0442038c45e88770f0e226c92586792a1244c4462422182d600340328201044205dc43b878911f21f8c9eb9421125d0886100816b0116022409281c50f0e1e2492587e327260d444a582c72b5105ae032816b0cf2478c271416b82d6022c0448201024a19e40e2878724964e4c07a894c82d7003403288f923c6038c07a86ff123e244c1da815312121e8438283550cc205aa0e4d29326b1071e33c82ce82bf16548f385070dc210dcabc4051897a0994032808b011e02240af8a2f138e) (q (ReplayFast.packedGroup 6 0x5a1c2e7413f811a0ff472986cb0d661ae438486c90e52066c0f6839f0b9d0426041810881e31c1c36587090d921b343678141082d023609f86b3011a04fc3598e6101e25c4c4f6974300260a0c6e6846b0936395209fc13f02c30a3472e413f827e058436686c9064e1c1c36587090d9e0c2414a84412306105a0b0c17109e25d540b8869b027e0c9c1928199050e3a0400986b502c20bdc0e341618d66037c0b7853b0d961b242358e851b92372c6ef8161043a189431d8dc518f636f468a80dd0b921b642ab9294838f004c35a8dd108ca39ac4f1866e8333004c36586cd0d9e0a547308dcd003611ac2328eed2a8a45c20b8c15906561a7435a97530162058434e86cb0d661ae438486c90d6e15748f496870b9e39920acc6cd026504fe1408e5c802704fc3d08012827f05646248ce3027e0b3c130800d17b619e45b281591aa6137c0e34159833209846268ce702e2004c0068bdf043e0ea4652825511ba478c0ac421f83320984371821f059e17fc0068bdf00261b2489b926b0b2204dc0dc8d2a843f44f40b84199843e08f4009817104c200349ef83270ac2158c33d824104a611fc923887d0f96035c1288177173606645d742518f9649cc6228c1b0be20cc4b4282511885094e00986c904a509060b88013043e0c9c9ef823d0d920904129cfb1048f129c2f3424182e230b40068bbf0ac219ec130847f2ba2491a10fc1710c6a071e0098561064e071c385821f05c6115c3368291095e0df41bc421f8ac21a2c19393df05ae127c33a86bb0c2a49f413c8ef6838f0c9c9ef830d226d066614f88df17a905c60098035059e09843ca82cf043e066400981c711b6158c59381710cf61a7c7e2882706262d84a3e8b5e82e30ef419786db0bfe491c939887d10fe220c12382410c461ed442d87c3106e1f94323926f020242f41ef83ef02e214fc0e98040846314f410d421f801a230a0cccb49038e04fe01a801280fb153c14b860d2b85004e03e8253002501f6009800d0c2e124c11880f50c0e18bc03e823d29d2004c0bb94c117bd01f6009800d0926185c1188199177d01362cc804c802704fc625825b0026355467282af043e01f469f82b51a8e166451d95d2856b0abc12d8013043e0ea41ab91fc855f22ac12dc49301ea351c03e8d3f1aaa1664217421f994601f469f8c4b043e03d46a3849311be355203ec13f0006312c157807d0f6649bcb80950902363f3c694407d9946312c427825b1aaa169403e933284b7096c1ca42af9156096e12d82618926004a12dc363000627a416883590961094e00882ce826704bc099424985aa05da0eec207277212e43f741c186821e92097c03d0d761a1c337858f09e6123cb4985f3025d00f637786d1007a00440e085390df6219c43787b5103a20d40ee849318aa356c9378249014635920eec03d03820044006849317cd070601e801103821b44006817709262f2419186fa8383540401ec2490079057e35d86bf038100f6249803d0dce1bbcaa681dd0dda037436886bb00f61a1c3b880130cde115c24484d104b610dc0af911d239631dc1298db084b731946c8832f05bd057e21b815f24d244746d28c6f04a718fc203832f276900f60ee86e70dda037437785391abe31646b38d75065e01ec2ff803d0025092635d86bd287e1c7c82b41dd8dce00340ee8493181d077600686e70e8257da0e0ce970e423be20a7c2af1fe904668eb91df0ad241ea060c6cb00060eb49354035801a508401a80f502321bfc0608b5b2d06092208cc14f006a07d40f880bd08fa478c2088141023249520a7c5630069022618f8088806b053c01a41ab83d2582a0a7c5bd20e500d68f1800d006a3a340a04035806a1c14839828b0d4a1e8492a86bb0c5a175c07a86ff23c65a9c305869f03ba0f8417f84a50d7a50849d4827d07da415c7428ae9089206ac10a81c11f3d00d692492550d7a508437f91e3001a03d40ac814f298e415c01a8215056a11bc7cb414fa4921a943d092550d7618b42eb84a5284241cc382828b0dfe478c00686f501ea185c9e797cd021605042628035029d030605e80c10bb508c61a78b9a837f1e2441a8f46834306846c7913d037d0686118801101ba1b2467e8d89001a2fd463181bf034216447d88cb7076223748f18aee846308c46cb81bf00220c1c06e423198c633f40068bf5037e08c46c480110b1e03743648fb1196e11dc44185cb262108c6631823119fa220c3f29558846333f41de82dd2d5636020dfcb7904a606fc5778b79001a2fd467e80f51b1208c463141bfa3c603740df83f084a719e46c741a19aba096c6cb82530dce177c33c8b79032a3cec2bd8d81075e068465b425b825654fc6314253aa020372118c32f04620d2c1a6950b2bb208f408d8d8f1d8a3572118c2090f7a1ed443887df23de4f5c06e94211b2d06fe74695011ab9007e0df801e831308c46778189002233ca0c4d421031108c62498189831233c41298cf30462522c303800d1d9a18b45e0825b0cc6106c66c425b847a5dac6174231846214e467a825b0b3e33a42cc8ceb13360b4212dc253064e33cc0c48cf119ea1b6c11885391f6616d2129c18919e233d436d82310a72096c12993df0ac2137433d941b0e2d094e0068c2f04a608f45e08b4b048a3b34677425b99ea08c429c859f0dfe33a2129c2310a72) (ReplayFast.packedGroup 6 0x1b203bc3bd2b4a1d1c9b9406d80221b6437c88710fca556436c86f910e21f941de83d30cfa19fc9eb83dd040a07fc51886d90df2219c3da83d92afa0a9a025c663002613c49e140459d9a004422c866307aa31ec68a83bd28c22aec6d74031929e31fc98e86910cc631ea00bc41909de136c068401581c2075c153400b82e2002c00b8e5d002a01dc1428e191c7e3a0435a86b30d9239d432d808c801700c472e801500da01dc384804505d20a1407389c9056e062c0b7804b002e1c1c36586c91c52393c71a8e811c2638fc0058e65103217d409f406d85160052022c0152652005472e80310322005c022810500da38d400a8e5d0062064402580170212011436486cf048a2f346f08f5702c101b603b8df91bf60b1478a40458d921b34367859d1c0900c600b8e5d002a01dc36486cd0d9e0a2c02297f103020a141bc80308097005c72e80150d921b3436780ef03260a2c9158085008a012cbf8803180ee1c2417487070d961b242f08df91bf6380478a8625058a2e3200bce5d002a04f40fd8193002e1b34099801500da1b2c36780111aee2c246088c7f025205fc3bd9372802f005c72e8015027a0a2c0c986cb0d921b3436780110062027405a8082813b01dc38482e900ee1b2c36486cf1c9e37d4162831914ea4e2c58e4031802a0a2c71a40178cf639748fc8015027a0a2c0c980ef002648ac0428045002e00c402582851fda00440cd8663033238d403b809d1c9a38346fd8e3b080603f204ec2f1037a02746f341bd843a5da43cb8791042d066e03b8df71ca238e472192351c2d058603b8e651c9e0f6c714413d82c204f42c986cd026619ec3658e810b6a1a141ea41998d961b3433286630d0a35ca09ece5d027a06047028e5d03021b3400a86cb0d921b3c2ec818b2809060600a86cd0d9e06440a0413d83021b3436586cf002604f473d81991e9e39bc29c817708e639140958e0483331b343678e7b1e9e119c124413d8d9a04cc72e80150e0e1acc35b84cf05b606640c58e7f0aba07cc09e41998d961b2436686cf0105060638385f482b3024c04b80bd277900566ec81610026005473a84651d0100560b080131bb207ac0c0816102b21c1c36586cd094a0fcc23a80151376551471a8df51c0a02740e182eb122238a20c0c0771c9d05c603b869e82c313c40acc0770d49042636586c90d9a5d846ba410580ee04146f58de5057237a2078c0f712ad02de0fb83d6816b063c05a408d8c7a037203bc08d00ee004c07880b702b2042426c91cf02c2374434d81808213056405b80f100ee1a6c0b88dd31ce60a240cc810882e302dc03b81590d3603c400984610336375a0acc0f102e102de07880b705060a046e640b7837a01dc046818d037a02dc03b80130d961b240ac8e3d064e03743328b8a82b3056407886b50cde3774078808d00ee153c6e9801308c2079c24d8dd6837b54ec35a808d00ee153c33740f180ee0234078854f2e260632078ce8100ee004c2328e74816f01dc009808d0d961ad435986cd0d9e0adc05b801b0512551413d958508a6079205bc0b701e206f46ec8077011a071c23a801303d739bc2358e80838f06f403b8013038e12940f2c1e503ce20446e941e788ba11946e841c79bee37c42328dc2837b0a340de849f1bd906f635a81e681e306f4078819b851a396a078c1bd016e03c403b80130336375c73984651cf906f605b80f100ee004c0cc8ef3033701dc78680771d56004a0ccc077011a1c1c0cc854f1e1a12a20ccc28d1cae0a3403b801308c23982078c0770026023438386cb0d9a37cc0788def049e12b46f883f508c610b40258dc281e301dc00984671bed02de04c8077011a1c1c05b8e8101e2093c084418188d6119c6eb410980261c1c36586cd1ce6119c2368e6b0212374a078ce7500ee02342a79713282902de03b801301e2119422f84631cf602dc73840f181e205c66ee8159851a3982078c09900ee004c38386cb0d9a117423080f11cda375c084c47313a2012c1d140f180ee004c22e8e6f016f1ad424d81e680ef5d5403b40838bb2381203bc08300ee03c2041c73b00ef01dc06580bb04c501de4d489dd016e0324041816f08b2023438386b702120a04143807710f63a8c0fb81ef0afe05c40ac813c82e307dc0f784591c5638546ed8e831c8238dc71080db26ea00dc10e874d0ea6446c3c8884b06ce0dac0cd8011049a06f49cf407782de0234366817100ee04cc0088e65016e032436586b90e124154219839f1bb6390486d87571c2a5f9c715407782e2023435986b90e12066411b872903ea5a1c0f881c700ee37247048e232fce38b203bc0771b8a371c0c08dca80ef023401b80770e964b640f68e171c160bec10e8f6707864ebc0f58e110c6a189498a8e0e83db00dc03b874b25b209c47128e431c36036c88d862303d71b2c3648ccf0762345a0e3cdcf1cd2389c71993750ea6212c0cdc6230ccd066636686cb0d721c24364819903d65a1c0f8902f1cd2389c70e8e33037a188c39941998d721c243648e671bb6390471b902f006e08741cf807721b61d2c70a92d904d905c604686b30d6e164c3949057027904fe3118138827b1b2c364813c821302dc064808d0e0e1b2c35986c90d6e04240f48237126e1d5c2bf813d02e10426041808d021204fa0b8c6cb0d721c243648e531cbe))))) (q (q (q (ReplayFast.packedGroup 6 0x54f4b74832f066a1dd440781790f1600cc0ec81a90efa4b949fc853b1f2a27dc04e4091810e012c04880b501ea369205ac087012200340b780e91ace05042038fb6812305bc00680e90096177cb1f81330056562c94a96b128a20cb44338871047a1f94048814b0cf2062465484c316d9024602580f52a823592046c0f50095021e043804b011a024405a90af08b21e8420480ce816b0244025808d0b1a021c22c800d02de1e8405a8389019f4954373802b2ad6317463684372392198407a8c6a816b1bac1bf4091810e04943d08d070dfe33dc1fb8c32811b021c04880b51866055c04640b58dfe00340488087024a08040b781411f2a27dc04e8c5d2ad6072a04ec1d10eea04940bf806f02f25e5422c93cb2616548c0a68151101e0ccc3c5876903521df415f83e70862113c7dd409182de00340a08087024a062410086ff1aae3e544fc83a518a1021e00686ff17de2f14100816f00962e840a9808702da03d43d08bfd17fe1984815408782de2f8c074951b2795012e00680870122012c0bb822100562e84a7386ff17dd012e04382210056027404380b518d22a6c02586ff18b9012e092804a816b027412e802b0122021cab58a650dfe2ba2058c0e1054d02768f180868123021c04891e3157d024661980871a0600345e28a1b011b1bfc67b4087810e3424036800d178a3b3411e94e91865021e006808702ee367c0468e8d00d90236a808538810f00340468c01010e124c01580911ace04ac04e4091810e124c015808d001a3004048809daa7e31ba048c4930056081c08d809107be1f748fa933721ce360a048c4932ad1021e0468da5010e330404886791702027401584290af502761d48a2b001a3004637953f2ad6046c0da805a8123359caf9800b001a30040958a2b18de54fca32802b1b063ec40af81e2811b01b4303956f011a124c015929510e21f94a8094ef24ed0236006820700da2e8424994bf0055021e006808d1802081c0368381001a021c015821317410236198808d047a02741c0806d010e4374015408d811a0244198809d840e068c3db4091811a081c0488da5048a2e0404e93e3114e360c08d812b289e359a04ec327040e00ac98784dd18de0ec407240918122124c0154091840e084c637408d9d9a01b6022801118d5013e00597b48097167c36e8203143655ec5098831075e1e143da9571039a0d349a2819f05960cb46109401165900c638780450022012c04880310022000c63581330b221a1c4a783bb263a01ec6308c7b002610dc28395e105a631cc2c9833d09e64ce4395887b0bed012e0058687008a00444a78133001a16442878fb10106013c02b83b907761a7474386bd09d257e40b4820a808b00340088045009633ec4da8bc928c606240368d0d23e6517c433886510de046c40e88350146341408a8c910b8e065468c40858c2a00a4159834103824e9ca7540838c2a00a400c85ef023a0eb203bcadd0c2a00a400c858f04de083c06c898d029e033a036c58f008a00440258bc928c606244da84f326fe49bc9c9811b158643fc10796c920121af43608f7b0be602c433784d3078a4f02025c011008a1b640068bc9065e01b40258d0d010606240958076810742bc08d807795764aaa025c0031a0a26d4025801900521854159811d0ee219ec68c85990b6901b60058045002200345e484ff2a024b240c4404b936a5404b5781891dc22b0a022c6d9009601141cc86f910e21f94437883502660034343806d00e6051c279933906260f940fd96c880db01143a7868700960e6409988f102361dac06f84a109361af429a40458022011402586350db20034608832f00da219c37c83d52a025abc6bb8cdd161101b60228011182201b402586350db21ed43e5950924de08f408d83b3007e51cc82a8cd107aa5c0cb59406d802201140258635171e01b443388710f6a1f940419509058e0f940fd8207132a36ca036c0110db21be41ea800d1a964264608404b808a0044025806d00ee02145c786d90d0a3f146d98207001a3044b6594e8810b00440228077009601b4b8996a3073a12546688db3097e05aa041c00d182101de025804500da1a4c37681330c1a0594b9d80770852125c50883970e4d01debd4862b04ee195409980110a9e005c099800d0db201dc5f9832f2d5e2b7457640778266003403b817727162b747ee4077840e12ea036c165002236f43b5868701be1fcc25084890d761bbc18980f909921dc46c7894105364cf466683cd0e5617342e18da328ee36ba025c04500221b6437c886710de1ed43e5881d106a012c478811b00da29346de93931f9204cc5828ccd0b22429c08a81a11b46028c0b18dae80db1b6437c88710fca01b4b9d86ed23e2076c95e406da3e223c408d83470db2004437c88670f9601141d98fc919a21a14255404b808a00340088c11181a012c0ee8176809724840a187451421011636c83bd0096011437c83d328725acc4328871098e075c3df87e507ba0bcc070806c808b1c3c37a80830626021403b82670d3e19ec3429273047a01142268012810b0044025800d01060c4c9d58c0c8107020cb03406d80da1a02041cf870fc101b63ed882b06aa0e44030836c8097012c36c806d0c22581c33d87e110d24d343319033002501b61de86d917a2004c33194392d66164c3fe404b8096) (ReplayFast.packedGroup 6 0xcc428085130d6235d4b5f87b3109e0ac2051c35f199e36fc28c80a31b623a4c0cf80c1019f034488a96b51ae9028ebf087df0fba1f2c8fa80ce8033294408d812b1aea00646d8855121fe40242c68d910d7a00ac0398ccf05ea069c18e859324ea208c3e897e318f900660958d75023600643d987bb24b220d4804802b289e028c6c84019825635d408d9009025635d4103802b0032333c0d39335047a10a46c897050b2a141c41193eb0fca1f4404c83e5036e392200cc12b1aea04945838a51081a0062077cdb1171a005c2c88d170272004c069811b214e36442ca85070ad6179424488332e26205494e80dc81a756042cd949680cb2c1c09280d30b1a01940778ccf1a2e080403980fd8bc62e32077c02b024a5ae41008d1680cb177c583812500c9034e2ef8b07024a034c032c0650006333c9a287b50fbe5edc68b40d3960e0d1c01580d3199e0494027858f09e62e3468b82012b0202ac30e40d381a635d2074c3bd18f9039e1d487b51a72548411e94951ae90366387838100560bd468b83b70aa235d40d380c101a304ac88a40cf8a32513482b819f0b265fa2062c1c9203103060068c0e817308f40a240b59d4215a477340ab8af217ea036c06d0156508468040ab80da30c40068bc3015633ec33c8b4d0f42035ca2b8561034233e42b1867b0bfe02d43d9939323c62af205ac6df23ea54ac38b850120ae5622055c03500db33fc0188cff00da004467d406d801a2f0c67f80ab157a26841fd806c815702ac0998d01252a219c3da8189024e201c29386af069a116a055c0310022411c67d400b8016127204ec00b083d021600591fc80e7002c7d8404d801608ca00bd7c5002d01163728372803b544c6304017801a013400680170022337400e914b010a01147b08ba4802f003400b404d99ba10642c88531021e51ca00bccdd00b6452c00b801d1ec600ac9a88489009a5794225404d80e6013410192ee811b04e460796b9199d02160088045033a30943228ba480f7002c3864073804231dc6c587731b7100767b1841900f60074a3982731192030c1d495c91f82145c04680c4803b3d8c8a5807b0ba610642c896a900e6401c04e9473003a3f0420c914b010a0acc278864f2d1a02aa04ec30902260854850408d8b225aa40428a4e80e7106403d8f63229600448c38045061631cc6308c99186d015e6078c7d1b62286c6c8404d97ee154c65c403f8b1600aa018c0310c0e50f40188ecd007e00c48c38607009a04cc0069599091a015c046867b02665664766823d230e100407a80c10df600ac4338865100e47d4039408d8c0e3b3400986a11e320232039c133110e14e4b8f8ebc80af461c2008ecd01ea137424d9663000600ac37d886710de201c41a8887031214bc29c404d9d1a00c201fc6072e261a141f4967e806300440188045186d00c6005800d012200fc0228ba5129e01342c6937b18c247cc43387b500623ec4a6e80771ec100c600591fd00620eb2026c045007e01340188c24809b004c048803f008a015c1c08073009a1bf2039c663142231ea02bc429033a1bec026c8710fca21bc41a807318e500fe022800d007e004c63f8b31009a015c63091f310ce219440e924f000600ac8d985a723ca22cc63d4057812200fc63f851100ae31cc94a886f106a081cab990130b26415c0154057812242bc98c858d00260034598804d129e1bd4ad185bb013a16fc18485b1070e015c4ee90e4813b002cad185bb0b26163438690af2886253c098854d2cba27749d58c7b0cc6292433d811c809b2e9472c8c24807f00340488045174a31fc01f8c250ab64a5201fc04518fe1b4c4a782ad013a318428885510b2200fc2e284812aae31cc015895d0099027600583a9008a31fc8f9886523ea02744758c72813b4cdc51c83af07f24152048c00d008a14545d2408d85123b52037c32f077a1eda025c2c10b4900ce00583208057012c01591e3006601ba025c0d7009500ae019802b00b6023401a8af6811b19e401580330096059c02d4087880e004a036d501031100a60368adc80332b7401480190186279c15484231dde0c42036c00b23fa00ee4ca820d010500ae0158033811a01b2015c033010e00ac01a8d04805700340438bc5024a00ec5a7802b0026012c01981370e1e05bc12283510f761bfc4068f7b19ee4f2cafd82110311021e1008033005604dc048956b010e00d463540918056012c09b800d17423c747bd4087805604dcab5803b0cf22cb201dc02b0026551c0254033801600ac09b800d009634246008201024a229c660858f1f6201ba015c00b013a021c01d8d0904020244092804b006616340b78fb11982229c01595210172126204ec087007601be046900480770244092804b0bbe58fc008809d040251447f293650df64e2cb5896af05e2219c432886f06660cd43c2924f0ef25e540bf8179007601bc03881df038a06a43be878125ba4b9415f87d9060a057421883c90b5a511a04ec04b01ea3412048c087001a012c2ef8bc518020804b1f936506264e3c0254033810e00340b7804b0bbe03a40488bc518022f8c100963f02665e8437d802b10ce21bcbe394bf0f0a1de4019817903b2040cb4f81a881230244200809d026600ac94a8867100e5ba49c58c50813b0244200816f001a03a40a080871a12359c100953703a2)) (q (ReplayFast.packedGroup 6 0x31c0d781bf1d71031e757819d2175015e0528064801306cc0048017084a0712004c4f1001100a62cf83bd018d002637f80350016002427984dd001a478c900802900ae06845768b091e6a01ac5618afd065e167c2cb95d32832099ca0841a1801606845e48c1102ee2fcc1de956d028a054c7b7887e83431b8c005832f034201b46c38d93077a082411c863b224906860058153034210d468c41a1943655ac6864057834236f46d78c0d160a34542cf832f02a65d1a014c0310342002c0148b0b182a286c6db40298052343c0bb956b15fd00a62cf80790bd220c441787b523ea4c4456293930391002627981d523c6076c37f80350016137400681d9174a30dc63f8c61153e1b6c2cf8009106220bc3c287b523ea3d8402b834d0e362cc4196802883b307640ea41db806a31cc0ecc4f1006107562798c750016320c37f81a10b3e13748f18aa118720024417883923ea1f94a9a97d92b51072e05180a50a6507260068bca838f2a7c0188aa0838b0374018801882e305c40848595021d070e01f81330055070622c840a802711c400941bf88c2004a0d8c45f002506be2318012835b11a4009407180e2004a0cec46d002505b62328012829b119c009414788d6004a0a2c437002500ae2c0802a8287160c0154133892a00aa07cc1af005503160d8802a814b1624015402d806a0292013c0270059019e0498066811f0c3c047409f826635da020c05f0081013e00580e7029a013c0628679003203d40bb80f92ae620d43f197e1028e027c01581770c0e55bc8c3814308025754ab9404f8016039c0a28363009e05b20a2c14d0016039c0bb80f92f7e05120b6c02b033a051c0b6814d076e06b441188210fca1f4444090f92d0a5fa435582270b5216ac38c82f92cce27ec9ac41ad828e05341db871302ba13fc0b681ad05365a3406e86db037e19ec38c887d11061f2c3f2966726b25a1410281ff057a0bb43578227034a16a499141bf911a19cc00c84890cf21fd481180c5028615440bb41ad828e0edc1c587d1110606b40df871b0b3202140bb41bf8d521c440d241ad876e4e3492386a901ba22cc2b841a58ada208c41087d111025fa207cc5930b32167c01586a702b9037e0959290817b13ccba14049840e04ba01ec1ad0025002e005803d0941011e2028012807b1fcc02383cd0d361cac05e80df0d7e5a1c38583530ed6126c35e85310079011e02395f90d760bfa023c7f30ed603e44e2400b8e821a1c1a9800d00161a8c1928049068a00f2005c741008e00341d6800a800706940069457000644f400c40038026000c01582ad009e0ebcb4680dd0cc217fc0df81c11a7208f43148841101a573a0e0c5390312050c10383df0fbe28eca1841bf875e101c31385390312050c10387b7065e04f2016c02d06ed06f633c801881a7081c06941b990fa1c6a008c0112eb100660088018814b00440524081802202020dbc0112cb506d600883848277004409d405b8022016a0d1c01104550676008838281430044050419b802208d2075c01101d50666008864881bb004406e419580220a82057c011015d064e008838c826b004409a418b80225fc20c2c011205d06060088f8482e70044b2b41718022559a0b6c011124905ae00888ee82d300446af4163802231920b0c0111971057e0088d8a82bb00445fb4157802232520a7c0111a2105360088bcc828f00445dd414580222ea20a1c01117d504fe0088c3a827b004462c413980222dc209bc011170d04be0088b56824f00445ca4121802223ca08ec01118ed04560088d1e8227004466b410f80223662084c0111b7104160088c8481fb00446be40ef80222d12074c011195d039e0088c1681b3004459a40d180222dea062c011163d00c63308012802300c400840a38a2600aa008c0a300210246179821a802300440484031802e00c2060c6a70055028e4a98030811b120407f40658afa00aa028c4c5005500a61d78e9720a9006668b80c1003207ec4ca8028803300646ba812b00a203f2014c0191aea04ac0288b8d1b6204e4069401980a20064051802b005203ba02bc201024a0752014c34714a200a4032405180a2023403980570b1a35d2046c019014636fc6d887512f7e31f202bc051003236fc07482ad014600ac07396a310fa53b42fe81b918f901466678019014600ac6df805102720a72028cccf0032028c0158dbf01b2069c5c680c5058e512200cc01900b60034607805100ca015a028c0190612016c0068c0f024a345c100808d075e10e46d8805101a610a45c6408d801a303c00c805b18fa4e4c3da87df04ea345a03bc43b24cd006600c8219005601dc0688ccf025e163c528817280ef00645288076803336c404681050a26162c0068c0f1a2e01ec00183ad199e00649a281bf0f7504162c5800d181e35d4095807b00060eb40028d910446333a046c02b1b6200346078139020a35d4095808d1b2224fc1ad408d801a303c68b8db1027204146ba812b01a62e34046812f14a2078c0394105811a00ac2c8800d181e01cc077408d805636c40068c0f199e04e40468185023635d42c890a71b22040e973970481a300346078d75025e0482067c1272a3a4f2a051c0031b7e333c1af80a31b22033c6d8813927c5033e36e800d181e11dc441871b0b26034412f819f019d034660784771106) (q (ReplayFast.packedGroup 6 0xec00180a30022164400d81330092050c5ad802b00ce056a01dc005014616440998049022e050a008c0d7001a006433c8005002216440908add007601ea008c00b0102001400d81bd01a206f4097805b036a08040b58005002e164402a80190dba02f406e81c50bfe13cc04187750fbe21140bf817907be0f94323807102a20efc00840838f0a20740e68099095a1224a6a81328103006433c812680af19e4097405580ae015400580190cf2001400b801b01a2049c04081450dba20bc06e91f52e2602f438d8171026502060028017003604bc0688127028a321c06e80bd026d016633c80d080af015400580190cf204bc09383bd01b1015600280170016000c02b81bf030a002c02a8115064e4e3c0cc80e5021101560018005002e02040e2805500b10206002801b00da0c9c9c7852902bd015606b800b000a1c4c02a4059800a006c0b0843d064e4e3c010405780ae03740028083010245bc02c83088107002c001818480b30adc00b816f00b2020c77281b1035e0cec7af9199094a46b2041c0170b22064419f405982de0adc00b8277050a0a0413e8ee500b202540d7833b01f646b476c8f5e8103002c00183d080af002c0018005002e006c09a814502c20574002801b00da0edc005810d0c6a11dc44183490e32164c33d80491f8a05c202ac39300a7164400d80a30266111c024c133005b028c02b402b81924a6a013c5030dba1cfa012c2070041004633e82a6800b00b400c8027001600941c08005030a00ac006804f0092004408e8055027900460298087119617b4008405391be14e2024c02b000a009404080530a720624bdf804901a9014e013802d0032021c012800d2a7a013a026c1a7034900ae012800b004e00b400c80fd020a021c0068337005501260cf8593034e070a002c0250702009c01680190cf2001409c81bb014e12240998019010e069ca434005805a006404280250702002c013839d000a0eac06e94b3009e043433d83310092062407e817309cd0126043802b9dfa013a012c00b004e00b400c802b0b1e0214012839d00e6001406e81c5296603a40b085ff021a051433d8087247a210c32340258056009c01680190cf204e40778087004a1fc40688503033500ae005802d003219e40158139024e04dc012805301a100ae0058027005a0064001815701d20084043800d009e075401594332dd2001405c40278016020c01680190cf2009c068804d009202142c780ef024e13c407587130266056c90a83ff01550126013802d003219e40268127010604dc07780d1025e01249f1404d805a006433c80270272020c0688127009a04dc029c0190cf2014a026c02d003219e4013808301a2049c09c87f1009e052c43e90330cf6478409981fc804f020c01395470057000c0b081130dba055c01081b7040e06145094027aa8e000c0c2808309e200b400c8027005614e40c480fd29ce04f2015c1a30a0600ac0828337009a05c408f404d82660134b898401122e0372015c713026602040269713066e100406e85ff0c6204ac0d04027800606140d1802d003205a4087806d02be058c12c8337007e04cc0139713013203744d185ff033e065401585931e0d020ea2b802480a7012406f81a0805b181c006862f0c5a013c11e802d080250ca019c5930b320302013c03f0959000e0019783055a3a5c1a1808d1a710096005802501ea00640138679024e00cc097402781ea06ca012c01b03420d1c012813b023a04fc06980d8804b002c0d08347003614ec013819303160604012801102de19e400c8ecd047a00b4ae9927300de2674aa781230b420242013c1a1001649bc3da87df013a009c08a80d30211009e00d800b00a649bc3da87df013a1ecc8fa86df0cf200640418026813b049c0979559026d020e93787bb101a5a7433c8401230e0062029c1390312034c29c404d807e04cc2544027818204cc2c983ca804b039c07e4023865e1b7c11c401b8852557400b86ff003607140b28511058616440618acd12ba3c7a00dc6ff004e006c00280232aba513c7e68fcb082604c44c080fe8037008caae804d215e006c00685748037008caae804d215e1634be48053045a009498c822f002e006c37f8131288602cc200937b047a0064288833d0ce219d4161809d245a19ec24d80dd0da217e42ff85930c524c1c0e4404d804608f437f955d0032002c0068679009e04bc06c8127026e012403740238a22008c20096ea80471bfc00681592aba006401184dd03b6028428885911f96104c4b28ed3015e13fc041823b0cf61a14133804d01ba1b442ff82ef14ae18a2057d44f02361bfcaae801900160214057867903ba03620edc159000a23fca278fcb03b63b82050d55d0dfe028400c800b289e046c33c81dd025e049c019813683bb19e4027812f2a7e049a0acc6ff004f0c248c84023801a1bfc8ed955d09e610ac27484f30016009c2c880171f96129424d97132efe0774011975302b2529a011c0172aba3f2c01185110b222b3477082b313b1077627f850e83b723fc155854d05cd076683b91dd0ad2474a0dccef50ad23c020d2c599034a4adc35481b883ab04ac0744097812e050a0aec00d02b9072633c8717024d06ce00c867901b10686006804e81cf04ac073408b811624e20b6cf091df63aa2063c0c7216e43140b68eb2818f) (ReplayFast.packedGroup 6 0x1c33e867f0c6e010c121823f2a2e000c025806d0036062409483a10181012e19786db0c6a14ec022807d0f82022488f885b00e216bc284850b0839010e197834b0f661efc022804180b201b2009c011077a0004197867d0cfe1b6c025838100de18fc134805f217a004c92588472a1249bc121804328320f743ef87852ad614f40f0810707360d74020877d0a1a06a412b809b10b1010e000806f0026492cabe40138db619fc33e800100c218fc134805f217a190c31d83bd065e1f8443f83df07ba4c440eb8317062a111491487eb058e0b241a587b90f661fe439f853d020e0d74b678857250e0f8c21380130a0a14340e080430839017e1de805e80df0ef4197923f00bf1f043e187b50fc254a2025c3bd065e19ec025923f0f861f84beb83dc80970ef4197867d0cfe1b6c31f804b0f9a1f2c92587c30fbe42f41ef934700bd012e36d867f0cfa0004030863f00de009403b804b017d01de36d867f0cfa0004030863f00de0ef4197867b009602a4beb80768153016465a406f865e0d2c037899d2ba6553c3d981d7062e213c39f81070a7a0d7410484270ace14149998cad003632d202fc3bd065e1f343e887cb2496211c44187df24de040498883df04620f72000c67b000200442b08b52800f00444d74001865e19fc36d83bd0162017c0008007015253644ce87c304961f843c9971707b902c633d80b30162023c1de832f0cfa19fc36d8015247e42f431f8149016a164c03187df10b614042ae406387be018c1ee40b3865e19f433f86db0cf602ca05aca6500c65062059c011077a00942b08a7511ce005493340b1802215845bb40af8cf602bcab5806c80c7074c05840158e8e1f0c44187e10e360f7c00a83dc804717fc19783bd0db6008c1b7859703ae1f143e188490fc2192c1ee8063016102be008870f00da0094006856100d62bb453782450d3e0c4caa740978c6a13e4a0a84ed001a009404886bb0cf60bfc338869f08ae021400f932f01e2025c0cb9444806700cc2c880950a65006616d801881574f3c00c40a783220062042c28d003101fe140801880770a1c00c4033802e006c045922b008e0064296818f01ee126c0048d4f2fe6046401d402183d20f5a00ec6790042007453f8b2e803b006433c8021164a0214533801d0cf61a7434f84dd0626161438a89b8803b006433c80850042299c59282090c2e0034587812500660c4c1f287df0fba1ed40a591f506a2016ca9a801b003900ce00c80850bbe19e40108b2514ce08240458b33042a1a9492484dd000600c428e90cd00662caa010c01927be13742b0867b064e02140458021152e30e406b9249186a000c01882150a3a080c0368033219900869ef832700fe029c00c808b27be13742b0867b010a003406b8021015605dc46e8a9c8157006404285852fbe2a82010c0bf0b0a008203fc01901164f7c26e85610cf60c9c042870f075e0edc0538c2701ae492450380310a3a000c10a807f00664592053c24700e5028e13582f3015902860368201092101f622a80bb019601f204ec5ff00da2b040c4850310b6544204cd45714dd01962a7908100c900d62ca85a70069025e1a9961304fe02dc4ab85f48007158c0014095a3b2000a048d2550005023e3758002811b1ba4001408b8f42000a042c37d0005020e7f185ea809b032c05d80cd099a0132027c003014a028c298840f00361e8420a84d1005900d600180351b66013c01887a11b6d013e027800d02ee009463c8b03003636340768d12809f000c04180351b6614e4043800d02ee31e4197867917124f7c039804f16060df42519176809f14e40bb804f2a6d020e00180351b6614e4043800d03060f448b7919906fa52f4581804f1f69019e2c8801b2c1e3dca02dc05b00ce020c29c818929ce321c41791f52a6a19ec00180350ac23c6a041c00b0106000a033c00300ce5084041c00d17da316c02d818923c603b457340678006478c02d853b00ce02061da800280cf000c006814100b600d4033808115c219e40b34081800600d402d853b031255ac0928c551f8a02048ea8c57028a00c47de40818532000a033c00d0dba06245ce80e3077a054c100808b27ae16b42d787e10fba1ddc3e18f6f23ea05f41b8836d028a52d4038833905fa0aea02dc00d00061bfc0018189284235845f08c4f2ad6478c56d40598dfe000a02bc08f0d3d01561018d33019e2eaa027c51b02ed01364e2802c80930124026804f00aa051c0dc8ea480ab46dc2b49060809f06740a680b4809b01340ce814d1dd501367808147237901260b6872f035a076201fc19d078100ae0159633160500ae2d3802a807700fc0a1402b8b322baa012d1e3000500663828002802300d400140058126025a001c0031d1a0012001c0190006015c0018011001600ac02a8019004a06f40938137190e502475d4025800a006c02c40038016000c012803b0092001400d810f076e0582024c00b000600ec012800500360044015817100aa141c0248109022606640814049876e1b740109471190d00ee002801b0022002c015817100aa01b408a814f02ae141c36e82650a85009600580030056001400d802500da04543898156804b002c001800d009e001400d8011005605c401d802502c201340af403b822606640d383ea804b1c4c36e8021004a284a015c0050016)))) (q (q (ReplayFast.packedGroup 5 0x2ac29880050936002c2b286bb000e007c01081f90cea0e3c03d4021800e024435f800b144a0e9c01280070b2201cc04880950a66411c2d885751d82277402b8292803f164404a8acd0a62103c299810b012600bc048849b0d76001c1598674800b0254003801b014a001400f8051005a031407c84d10042120c2108485078e0f3a010c01f005a029404a8021093614c2010c01b008d007e00d801f009a011c00d8360803f002c0294017812a16440198530800f002c00340158aca00f40508035239a47040d88f08800f005c00340038b2211ec0014007803602440468007008e004e04286a4800f024404680670b221af429883d1003600248d883012391000e04a853080030b8400680010022000c00e8ba48007000433d8011004a004c33e867f0c6a1c3c001869d0d3e001c1898325010a01fc044911f0e2a007c1ee960b117606ac3ef81cf0f6a005431d8639038e3fac0ba9086802b017432680db059a0b94966874b044a0d44152848b1fe1004e000867b002600341708b990022158434f8c37164a00ec03f8031048a435c32190f080270b8431a867b000e1a72000c00d0cf6545c009800100222f2431a870f0cf600c4012800300d61a7434f8007064a021403f911f0e2a007c0d588bb1dd1004e02c8001001a1c3c012806b05c20ef431a867b00061a7434f818d00fe007c88f960b03de025c0bb85990385000600980230c8618ec00085ff065e1b6c31a80150e2a0da4010885b1026152c02040218042140400d806d0096141c05280650086405a00ac013065e1b6c00a87c110fa0dc402c806d009e14f438d404f8026000400a887d0db60cbc02c806d0bfe5d8c3d9926f0696046c31392890b4e4ed40e58188802b000400986db065e17fc42d87b524de046c010801b00da141c0e540138046018400980010bfe0cbc33e867f0db60ef400a90bd029202d403185930fbe216c280853d015e023c2ae402380260004197867d0cfe013c91f84b30045013e000832f05c2013c0c48041010e17fc151404f80020b8401885ff065e1b6c31a801b00da0514325884510b6140428380a500ca4722025c06d0a0e140c0c481cb009e02ac8e4853f2055010e05581ca804306242818040802719e4000c6350e1e19ec00980110d3e1a740128325010a01fc56180010c76190ca8b8003000e02248e68715003e22ec010806906e9001e26589e304521142000c011002619ec387802515861a7c03f8085064a00ec34e89b50cfa19fc36d800121ae3b1c003871522560ca43af81f5211a0a947f8400781e6446408d88bb00420a3a000c011002619ec000802515861a7c03f8085136a) (q (ReplayFast.packedGroup 4 0x8041f283130d4a13747f9938f18e5004e001805b0016004ca2b8679003a2cda009c0070cf2021c01885ff00160054a158013101608f418d40158016009400e8aa48027021c094942b101e1ef49a2801d185634e459b400f8002003a003c003000e00940718a7f02ee0824009805b042a050400a8f99002e051c0a68082802f08242958e1f100e00fa00ac00300b6009427040138022000c01280e300160164004817700262fb402a8bf88027001c01280e302ee004c30f8bf3077a19e458b877f27bd004e0018007004a038c0bb8029174a2e740c386790cf61584587400980b20202003c0071622004433c8bc8800f035c0bb8007001615845e7867b0a3a0102003c4dd27bd001602d80038116000c00b8994800702540028003014e43ea001c003000a004c04a8019240214d2001c005010a000c3524005804a001c0338021003600140058565002e044400a801f018e00248668ee90055008600d8005001615940038021282a153cb0780488043009400d8005001615940038017002a007c063849b0012433486085692075007e00d8005001615940088007014201e47bb8035028a00c48e64015801600440038005002e006c00a803d00f200c47bb4007812a006c2c88531081e001c242876f0d39001e27580170b220254299801b0122) (ReplayFast.packedGroup 3 0x6400e801b002d00766c9800f00d9006e09486e3065e140c0a993030eea1f04409817b02f2499c02285450a8e036c21f837b263601d401b80392bbe52ea00cc0030dc60cbc5708b091586230479a8aed0002560ca5a80ad0146140c43e887f110609a4af387b50f8620543f286030c8249bc0aa83df0a8604b409180e10b5a107200ac0150006001c009800b002200945848ac3000252d443e87b51f45005600180130022001c00a80178312003c04f4015800e004c0058011002a005c02c8d92802f001c009800f00820056371832f0a06054c0a2930306c9004e0018011002630dc0038c55004a2a7c0e887df1062))) (q (ReplayFast.packedGroup 2 0x2b2404e80272a8e1ecca858a6a8003003c28185ff0002140c00580250886515c53d40018002579cb01400f80b2002c0128af300da000493982450131002600180590022004c0058025000e0014094801b00da003caec87bb101a0024a15814129ee08543108f988023000c009800b00220094003801500b2) (q (ReplayFast.packedGroup 1 0xc000802515c6050410a80791f29000600280110002001c0098087065e3bf2000c0110026001c00480050006003c02c85ff0dc60cbc00580250002) (ReplayFast.packedGroup 0 0x6808b14fe)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35788 : (runProg 6 (evenMask 217) (s35788,get4 s35788 0) p35788).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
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
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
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
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4001 := (m.poolC true [11, 35] [2] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4349 := (m.poolC true [26, 50] [2] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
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
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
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
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h14 h28 h30 h44 h46 h54 h64 h78 h84 h91 h96 h102 h108 h116 h117 h120 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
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
  have good : Claims4 f s35788 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3689,(R Z7254 u28 28),(R u1 Z3 1)⟩,⟨(R u14 Z770 14),Z4584,(R u14 Z770 14),(R u14 Z770 14)⟩,⟨Z1712,Z5395,Z1712,Z1712⟩,⟨(R u57 Z2516 57),Z6138,(R u57 Z2516 57),(R u57 Z2516 57)⟩⟩,⟨⟨(R u84 Z186 84),Z3885,Z7405,(R u84 Z186 84)⟩,⟨(R u84 Z1001 84),(R Z4786 u96 96),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R Z1867 u116 116),(R Z5501 u91 91),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R (R Z2848 u53 53) u56 56),(R (R (R Z6694 u44 44) u108 108) u116 116),(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4262 u96 96),Z7569,(R u1 Z396 1)⟩,⟨(R u71 Z1161 71),Z4887,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2083,(R Z5624 u96 96),Z2083,Z2083⟩,⟨(R (R Z3119 u116 116) u128 128),Z6875,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨Z573,Z4404,(R Z7753 u28 28),Z573⟩,⟨Z1447,Z5290,Z1447,Z1447⟩,⟨(R Z2345 u125 125),Z5791,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3447,Z7055,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3739,(R Z7281 u116 116),(R u65 Z27 65)⟩,⟨(R u1 Z823 1),Z4627,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1753,(R Z5423 u91 91),Z1753,Z1753⟩,⟨(R u54 Z2572 54),Z6282,(R u54 Z2572 54),(R u54 Z2572 54)⟩⟩,⟨⟨(R u102 Z289 102),Z3996,(R Z7450 u28 28),(R u102 Z289 102)⟩,⟨(R Z1047 u53 53),(R Z4808 u91 91),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R u102 Z1957 102),Z5526,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u120 (R (R Z2927 u116 116) u118 118) 120),Z6771,(R u120 (R (R Z2927 u116 116) u118 118) 120),(R u120 (R (R Z2927 u116 116) u118 118) 120)⟩⟩,⟨⟨(R u14 Z447 14),Z4292,Z7618,(R u14 Z447 14)⟩,⟨(R u84 Z1209 84),Z5207,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u121 Z2128 121),Z5663,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3255,Z6919,Z3255,Z3255⟩⟩,⟨⟨(R u14 Z602 14),(R Z4436 u96 96),Z7782,(R u14 Z602 14)⟩,⟨(R Z1497 u125 125),(R Z5319 u91 91),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2409,Z5822,Z2409,Z2409⟩,⟨Z3519,(R (R Z7103 u44 44) u108 108),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3782,Z7323,(R u1 Z45 1)⟩,⟨Z873,Z4667,Z873,Z873⟩,⟨Z1787,(R Z5445 u91 91),Z1787,Z1787⟩,⟨Z2629,Z6438,Z2629,Z2629⟩⟩,⟨⟨(R u71 Z326 71),Z4025,(R Z7477 u116 116),(R u71 Z326 71)⟩,⟨(R u54 Z1083 54),(R Z4831 u96 96),(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨(R u7 Z1993 7),Z5564,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2961 121),Z6809,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z489 u78 78),(R Z4334 u91 91),Z7673,(R Z489 u78 78)⟩,⟨(R u121 Z1279 121),Z5227,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2207,Z5686,Z2207,Z2207⟩,⟨Z3333,Z6964,Z3333,Z3333⟩⟩,⟨⟨(R u14 Z657 14),(R Z4463 u96 96),(R Z7815 u116 116),(R u14 Z657 14)⟩,⟨Z1564,(R Z5342 u96 96),Z1564,Z1564⟩,⟨Z2435,Z5868,Z2435,Z2435⟩,⟨Z3574,(R (R Z7159 u44 44) u108 108),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3841,Z7372,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z906 84),Z4730,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1824,(R Z5475 u91 91),Z1824,Z1824⟩,⟨Z2669,(R (R Z6562 u28 28) u116 116),Z2669,Z2669⟩⟩,⟨⟨(R u7 Z342 7),Z4215,(R Z7524 u28 28),(R u7 Z342 7)⟩,⟨(R Z1124 u118 118),Z4862,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2048,(R Z5592 u96 96),Z2048,Z2048⟩,⟨(R u57 Z3032 57),Z6850,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z526,(R Z4368 u91 91),(R (R Z7727 u44 44) u108 108),Z526⟩,⟨Z1338,Z5251,Z1338,Z1338⟩,⟨(R Z2240 u108 108),Z5760,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3385,Z7009,Z3385,Z3385⟩⟩,⟨⟨(R u7 Z723 7),Z4494,(R (R (R Z7851 u44 44) u108 108) u116 116),(R u7 Z723 7)⟩,⟨(R (R Z1630 u30 30) u64 64),Z5373,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2463,Z6038,Z2463,Z2463⟩,⟨Z3616,(R Z7200 u116 116),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3710,Z7262,(R u1 Z13 1)⟩,⟨Z777,Z4591,Z777,Z777⟩,⟨Z1732,Z5401,Z1732,Z1732⟩,⟨(R u121 Z2541 121),Z6178,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3947,Z7417,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1008 84),Z4791,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1871,(R Z5511 u96 96),Z1871,Z1871⟩,⟨(R u120 (R u117 Z2854 117) 120),(R (R Z6727 u44 44) u108 108),(R u120 (R u117 Z2854 117) 120),(R u120 (R u117 Z2854 117) 120)⟩⟩,⟨⟨(R u65 Z415 65),Z4267,(R Z7590 u28 28),(R u65 Z415 65)⟩,⟨(R u71 Z1169 71),Z4893,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2097 57),(R Z5630 u96 96),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 Z3206 126),(R Z6881 u116 116),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z578,Z4416,(R (R Z7757 u28 28) u116 116),Z578⟩,⟨(R (R Z1470 u30 30) u61 61),Z5297,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u126 Z2380 126),Z5797,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3456,(R (R Z7064 u44 44) u108 108),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3754,(R (R Z7287 u44 44) u108 108),(R u65 Z31 65)⟩,⟨(R u65 Z840 65),Z4643,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u102 Z1757 102),(R Z5429 u91 91),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R Z2584 u58 58),(R (R Z6334 u44 44) u108 108),(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨(R u7 Z303 7),Z4001,(R (R Z7457 u44 44) u108 108),(R u7 Z303 7)⟩,⟨Z1054,Z4814,Z1054,Z1054⟩,⟨(R (R u102 Z1971 102) u118 118),Z5543,(R (R u102 Z1971 102) u118 118),(R (R u102 Z1971 102) u118 118)⟩,⟨(R u57 Z2940 57),(R Z6777 u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z456,Z4307,(R (R (R Z7628 u44 44) u108 108) u116 116),Z456⟩,⟨(R u120 Z1224 120),(R Z5212 u91 91),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5670,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R (R Z3260 u125 125) u128 128),Z6926,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z625,(R Z4441 u96 96),Z7786,Z625⟩,⟨(R u126 Z1535 126),(R Z5325 u91 91),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2415,Z5830,Z2415,Z2415⟩,⟨Z3545,(R (R Z7124 u44 44) u108 108),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3789,(R (R Z7339 u44 44) u108 108),(R u65 Z64 65)⟩,⟨(R Z885 u20 20),Z4674,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1793,(R Z5449 u91 91),Z1793,Z1793⟩,⟨Z2635,Z6470,Z2635,Z2635⟩⟩,⟨⟨(R u71 Z330 71),Z4031,(R (R (R Z7484 u44 44) u108 108) u116 116),(R u71 Z330 71)⟩,⟨(R u54 Z1092 54),(R Z4837 u96 96),(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨(R u71 Z2007 71),Z5570,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6817,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z493,(R Z4341 u91 91),(R (R (R Z7683 u44 44) u108 108) u116 116),Z493⟩,⟨Z1296,(R Z5235 u96 96),Z1296,Z1296⟩,⟨(R Z2214 u44 44),Z5692,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3341,Z6975,Z3341,Z3341⟩⟩,⟨⟨(R (R (R u14 Z676 14) u30 30) u46 46),(R Z4468 u96 96),(R (R (R Z7828 u44 44) u108 108) u116 116),(R (R (R u14 Z676 14) u30 30) u46 46)⟩,⟨Z1579,(R Z5346 u96 96),Z1579,Z1579⟩,⟨Z2440,Z5974,Z2440,Z2440⟩,⟨Z3589,(R (R Z7163 u44 44) u108 108),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3860,(R (R Z7379 u44 44) u108 108),(R u71 (R u65 Z126 65) 71)⟩,⟨Z932,Z4770,Z932,Z932⟩,⟨Z1831,(R Z5481 u91 91),Z1831,Z1831⟩,⟨(R u117 Z2757 117),(R Z6594 u116 116),(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u71 Z362 71),Z4232,(R (R Z7535 u44 44) u108 108),(R u71 Z362 71)⟩,⟨(R Z1128 u118 118),Z4868,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u120 (R u102 Z2059 102) 120),(R Z5608 u96 96),(R u120 (R u102 Z2059 102) 120),(R u120 (R u102 Z2059 102) 120)⟩,⟨(R u121 Z3046 121),(R (R Z6859 u44 44) u108 108),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z543 u91 91),Z4376,(R Z7735 u28 28),(R Z543 u91 91)⟩,⟨Z1358,Z5257,Z1358,Z1358⟩,⟨Z2310,Z5767,Z2310,Z2310⟩,⟨Z3422,(R (R Z7018 u44 44) u108 108),Z3422,Z3422⟩⟩,⟨⟨(R u71 Z739 71),Z4508,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u1 Z1663 1),Z5377,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2479 u44 44) u64 64),Z6054,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3633,Z7218,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3716,(R Z7270 u116 116),(R u1 Z18 1)⟩,⟨(R (R Z805 u78 78) u96 96),Z4602,(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1741,Z5407,Z1741,Z1741⟩,⟨(R u121 Z2548 121),Z6206,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3985,(R (R Z7430 u44 44) u108 108),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R u84 Z1018 84) u116 116),Z4797,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u102 Z1902 102),(R Z5515 u96 96),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u120 Z2860 120),(R Z6746 u116 116),(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R u65 Z424 65),Z4278,(R Z7596 u28 28),(R u65 Z424 65)⟩,⟨(R u71 Z1175 71),(R Z5195 u96 96),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2112 121),(R Z5636 u96 96),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3228,Z6894,Z3228,Z3228⟩⟩,⟨⟨Z586,Z4420,(R (R (R (R Z7764 u28 28) u44 44) u108 108) u116 116),Z586⟩,⟨Z1478,Z5305,Z1478,Z1478⟩,⟨(R u126 (R u102 Z2391 102) 126),Z5805,(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,⟨Z3489,Z7075,Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z35,Z3759,(R Z7297 u28 28),Z35⟩,⟨(R u65 Z849 65),Z4649,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1767,(R (R Z5434 u91 91) u96 96),Z1767,Z1767⟩,⟨(R Z2611 u118 118),Z6358,(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨(R u7 Z317 7),Z4010,(R (R Z7464 u44 44) u108 108),(R u7 Z317 7)⟩,⟨(R u117 Z1064 117),Z4820,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R (R u102 Z1976 102) u118 118),Z5550,(R (R u102 Z1976 102) u118 118),(R (R u102 Z1976 102) u118 118)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6787,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z470,Z4312,Z7637,Z470⟩,⟨(R u57 Z1242 57),(R Z5216 u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2183 u108 108),Z5674,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3318,Z6939,Z3318,Z3318⟩⟩,⟨⟨Z644,(R Z4446 u96 96),(R (R (R Z7792 u44 44) u108 108) u116 116),Z644⟩,⟨Z1554,Z5330,Z1554,Z1554⟩,⟨Z2423,Z5841,Z2423,Z2423⟩,⟨Z3550,Z7139,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3823,(R Z7356 u28 28),(R u65 Z68 65)⟩,⟨(R u84 Z892 84),Z4688,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1814,(R Z5465 u91 91),Z1814,Z1814⟩,⟨Z2657,(R Z6526 u116 116),Z2657,Z2657⟩⟩,⟨⟨Z334,Z4047,(R Z7491 u28 28),Z334⟩,⟨Z1105,Z4842,Z1105,Z1105⟩,⟨(R u71 Z2016 71),Z5576,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3018,(R (R Z6835 u44 44) u108 108),Z3018,Z3018⟩⟩,⟨⟨Z500,(R Z4349 u91 91),(R (R Z7701 u44 44) u108 108),Z500⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5240 u96 96),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2232,Z5700,Z2232,Z2232⟩,⟨Z3355,Z6986,Z3355,Z3355⟩⟩,⟨⟨(R u7 Z707 7),Z4478,(R (R Z7833 u44 44) u108 108),(R u7 Z707 7)⟩,⟨(R (R Z1601 u91 91) u96 96),Z5353,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2446,Z5998,Z2446,Z2446⟩,⟨Z3596,Z7179,Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z159,Z3864,(R Z7386 u116 116),Z159⟩,⟨(R Z941 u20 20),Z4776,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z1843 u44 44),(R Z5487 u91 91),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),(R Z6622 u116 116),(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z366 71),Z4246,(R Z7550 u116 116),(R u71 Z366 71)⟩,⟨(R u7 Z1137 7),Z4874,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u120 (R u102 Z2068 102) 120),(R Z5612 u96 96),(R u120 (R u102 Z2068 102) 120),(R u120 (R u102 Z2068 102) 120)⟩,⟨(R u121 Z3058 121),(R Z6867 u116 116),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z547,Z4391,(R Z7741 u28 28),Z547⟩,⟨(R Z1364 u28 28),Z5275,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2320 u46 46) u61 61),Z5773,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3428,(R Z7025 u116 116),Z3428,Z3428⟩⟩,⟨⟨(R u71 Z746 71),Z4562,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u1 Z1678 1),Z5383,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2495,Z6074,Z2495,Z2495⟩,⟨Z3645,(R Z7225 u116 116),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3724,Z7277,(R u65 Z22 65)⟩,⟨(R Z809 u96 96),Z4616,(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R u102 Z1749 102),(R (R Z5418 u91 91) u96 96),(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R u54 Z2561 54),Z6234,(R u54 Z2561 54),(R u54 Z2561 54)⟩⟩,⟨⟨Z247,(R Z3990 u91 91),(R Z7444 u28 28),Z247⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z4801 u91 91),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u117 Z1914 117),Z5522,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2865 117),(R (R Z6760 u44 44) u108 108),(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨Z436,Z4285,(R Z7603 u116 116),Z436⟩,⟨(R Z1203 u20 20),Z5200,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u121 Z2121 121),(R Z5642 u96 96),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6910,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R Z596 u108 108),(R Z4431 u96 96),(R Z7774 u116 116),(R Z596 u108 108)⟩,⟨Z1487,(R (R Z5314 u91 91) u96 96),Z1487,Z1487⟩,⟨Z2404,Z5816,Z2404,Z2404⟩,⟨Z3501,(R Z7080 u116 116),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3764,(R (R Z7303 u44 44) u108 108),(R u1 Z39 1)⟩,⟨(R u65 Z856 65),Z4655,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1776,(R (R Z5438 u91 91) u96 96),Z1776,Z1776⟩,⟨Z2619,(R Z6394 u116 116),Z2619,Z2619⟩⟩,⟨⟨(R u71 Z321 71),Z4020,(R (R Z7470 u44 44) u108 108),(R u71 Z321 71)⟩,⟨Z1077,(R Z4826 u96 96),Z1077,Z1077⟩,⟨(R u7 Z1986 7),Z5557,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2953 121),(R Z6791 u116 116),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z482,(R (R Z4318 u91 91) u96 96),Z7654,Z482⟩,⟨(R u57 Z1250 57),(R Z5222 u96 96),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2188 u108 108),Z5680,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3323,Z6950,Z3323,Z3323⟩⟩,⟨⟨(R Z650 u78 78),(R Z4451 u96 96),(R Z7806 u116 116),(R Z650 u78 78)⟩,⟨Z1558,Z5335,Z1558,Z1558⟩,⟨Z2430,Z5852,Z2430,Z2430⟩,⟨Z3568,Z7152,Z3568,Z3568⟩⟩⟩,⟨⟨⟨Z87,Z3833,(R (R Z7366 u44 44) u108 108),Z87⟩,⟨(R u84 Z902 84),Z4704,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1818,(R Z5471 u91 91),Z1818,Z1818⟩,⟨(R Z2662 u116 116),(R Z6546 u28 28),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4196 u91 91),Z7503,(R u7 Z338 7)⟩,⟨Z1113,Z4848,Z1113,Z1113⟩,⟨(R u71 Z2022 71),(R Z5588 u96 96),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3022 57),(R Z6843 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z515,(R Z4364 u91 91),Z7718,Z515⟩,⟨Z1328,(R Z5246 u96 96),Z1328,Z1328⟩,⟨(R Z2236 u108 108),Z5754,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3373,(R (R (R Z6997 u28 28) u44 44) u108 108),Z3373,Z3373⟩⟩,⟨⟨(R u7 Z716 7),Z4486,(R (R Z7839 u44 44) u108 108),(R u7 Z716 7)⟩,⟨(R Z1605 u91 91),Z5357,(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨Z2451,(R (R Z6014 u44 44) u108 108),Z2451,Z2451⟩,⟨Z3611,(R Z7186 u116 116),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3880,(R (R Z7392 u44 44) u108 108),(R Z166 u20 20)⟩,⟨(R Z969 u91 91),Z4782,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1851,(R Z5493 u91 91),Z1851,Z1851⟩,⟨(R u62 (R u54 Z2790 54) 62),Z6650,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4255 u91 91),(R Z7555 u116 116),(R u71 Z370 71)⟩,⟨(R u7 Z1145 7),Z4881,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u120 Z2073 120),(R Z5618 u96 96),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6871,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4396,(R Z7748 u28 28),(R (R Z569 u28 28) u44 44)⟩,⟨(R u84 Z1435 84),Z5280,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2334,Z5781,Z2334,Z2334⟩,⟨Z3437,(R Z7043 u28 28),Z3437,Z3437⟩⟩,⟨⟨Z754,Z4570,Z754,Z754⟩,⟨(R u65 Z1695 65),Z5389,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2505 u108 108) u128 128),Z6114,(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩,⟨Z3656,(R (R Z7244 u44 44) u108 108),Z3656,Z3656⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3691,Z7258,(R u1 Z5 1)⟩,⟨(R u14 Z771 14),Z4586,(R u14 Z771 14),(R u14 Z771 14)⟩,⟨Z1714,Z5396,Z1714,Z1714⟩,⟨(R u57 Z2521 57),Z6146,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u84 Z187 84),Z3886,(R (R Z7407 u44 44) u108 108),(R u84 Z187 84)⟩,⟨(R u84 Z1002 84),Z4787,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R (R Z1868 u108 108) u116 116),(R Z5502 u91 91),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R (R Z2849 u53 53) u56 56),(R Z6702 u116 116),(R (R Z2849 u53 53) u56 56),(R (R Z2849 u53 53) u56 56)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4263 u96 96),Z7572,(R u1 Z398 1)⟩,⟨(R u71 Z1163 71),Z4888,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2086 57),(R Z5625 u96 96),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z3120 u108 108) u128 128),(R (R Z6878 u44 44) u108 108),(R (R Z3120 u108 108) u128 128),(R (R Z3120 u108 108) u128 128)⟩⟩,⟨⟨Z574,Z4413,(R Z7754 u28 28),Z574⟩,⟨Z1459,Z5291,Z1459,Z1459⟩,⟨(R Z2346 u125 125),Z5794,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3451,Z7059,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3741,Z7282,(R u65 Z28 65)⟩,⟨(R u1 Z825 1),Z4628,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1754,(R Z5424 u91 91),Z1754,Z1754⟩,⟨(R u54 Z2573 54),Z6294,(R u54 Z2573 54),(R u54 Z2573 54)⟩⟩,⟨⟨(R u102 Z292 102),(R Z3998 u96 96),(R (R Z7451 u28 28) u116 116),(R u102 Z292 102)⟩,⟨(R Z1049 u53 53),(R Z4811 u91 91),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u102 Z1961 102),Z5530,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R (R u120 (R Z2928 u118 118) 120) u128 128),Z6773,(R (R u120 (R Z2928 u118 118) 120) u128 128),(R (R u120 (R Z2928 u118 118) 120) u128 128)⟩⟩,⟨⟨Z450,Z4295,(R (R Z7619 u44 44) u108 108),Z450⟩,⟨(R u120 Z1212 120),(R Z5208 u91 91),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2136,Z5664,Z2136,Z2136⟩,⟨Z3257,Z6920,Z3257,Z3257⟩⟩,⟨⟨(R u14 Z603 14),(R Z4438 u96 96),(R (R Z7783 u44 44) u108 108),(R u14 Z603 14)⟩,⟨(R Z1498 u125 125),(R Z5320 u91 91),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2411,Z5823,Z2411,Z2411⟩,⟨Z3521,Z7112,Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z61,Z3784,Z7326,Z61⟩,⟨Z881,Z4668,Z881,Z881⟩,⟨Z1788,(R Z5446 u91 91),Z1788,Z1788⟩,⟨Z2632,(R Z6442 u116 116),Z2632,Z2632⟩⟩,⟨⟨(R u71 Z327 71),Z4026,Z7478,(R u71 Z327 71)⟩,⟨(R u54 Z1086 54),(R Z4832 u96 96),(R u54 Z1086 54),(R u54 Z1086 54)⟩,⟨(R u7 Z1995 7),Z5565,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2962 121),Z6811,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z490,(R Z4335 u91 91),(R (R Z7674 u44 44) u108 108),Z490⟩,⟨(R u121 Z1280 121),Z5228,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2210 u44 44),Z5687,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3334,Z6965,Z3334,Z3334⟩⟩,⟨⟨(R u14 Z663 14),(R Z4464 u96 96),(R (R Z7819 u44 44) u108 108),(R u14 Z663 14)⟩,⟨Z1565,(R Z5343 u96 96),Z1565,Z1565⟩,⟨Z2437,Z5954,Z2437,Z2437⟩,⟨Z3575,Z7160,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3854,(R (R Z7373 u44 44) u108 108),(R u7 (R u1 Z101 1) 7)⟩,⟨Z909,Z4731,Z909,Z909⟩,⟨Z1825,(R Z5476 u91 91),Z1825,Z1825⟩,⟨Z2674,Z6582,Z2674,Z2674⟩⟩,⟨⟨(R u7 Z343 7),Z4223,(R Z7525 u28 28),(R u7 Z343 7)⟩,⟨(R Z1125 u118 118),Z4863,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R (R Z2053 u38 38) u56 56),(R Z5593 u96 96),(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨(R u57 Z3033 57),(R (R Z6852 u44 44) u108 108),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z532,(R Z4371 u96 96),(R (R (R Z7728 u44 44) u108 108) u116 116),Z532⟩,⟨Z1339,Z5252,Z1339,Z1339⟩,⟨Z2241,Z5761,Z2241,Z2241⟩,⟨Z3386,Z7010,Z3386,Z3386⟩⟩,⟨⟨(R u7 Z725 7),Z4495,(R Z7852 u116 116),(R u7 Z725 7)⟩,⟨(R (R Z1631 u28 28) u64 64),Z5374,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6042,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3618,(R Z7205 u28 28),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3712,(R Z7263 u116 116),(R u1 Z15 1)⟩,⟨Z783,Z4594,Z783,Z783⟩,⟨(R Z1733 u38 38),Z5402,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u121 Z2542 121),Z6182,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3955,(R (R Z7419 u44 44) u108 108),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1010 84),Z4792,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R Z1893 u38 38),(R Z5512 u96 96),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u120 (R u117 Z2855 117) 120),(R Z6738 u28 28),(R u120 (R u117 Z2855 117) 120),(R u120 (R u117 Z2855 117) 120)⟩⟩,⟨⟨(R u65 Z418 65),Z4274,(R Z7591 u28 28),(R u65 Z418 65)⟩,⟨(R u71 Z1171 71),Z4897,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2099 57),(R Z5631 u96 96),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u126 Z3209 126),(R Z6883 u116 116),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z580,Z4417,(R (R (R Z7759 u28 28) u44 44) u108 108),Z580⟩,⟨(R (R Z1471 u30 30) u61 61),Z5298,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u126 (R u102 Z2382 102) 126),Z5800,(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,⟨Z3458,Z7069,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3756,(R (R (R Z7288 u44 44) u108 108) u116 116),(R u65 Z32 65)⟩,⟨(R u65 Z843 65),Z4644,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1758,(R Z5430 u91 91),Z1758,Z1758⟩,⟨Z2596,Z6338,Z2596,Z2596⟩⟩,⟨⟨(R u7 Z304 7),Z4002,(R Z7459 u116 116),(R u7 Z304 7)⟩,⟨(R u117 Z1056 117),Z4816,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R (R u102 Z1973 102) u118 118),Z5544,(R (R u102 Z1973 102) u118 118),(R (R u102 Z1973 102) u118 118)⟩,⟨(R u57 Z2941 57),(R Z6783 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u14 Z459 14),Z4308,(R Z7630 u116 116),(R u14 Z459 14)⟩,⟨(R u120 (R u84 Z1227 84) 120),(R Z5213 u91 91),(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z5671,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨(R (R Z3261 u125 125) u128 128),(R (R Z6928 u44 44) u108 108),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨Z637,(R Z4442 u96 96),(R (R Z7787 u44 44) u108 108),Z637⟩,⟨(R u126 Z1544 126),(R Z5326 u91 91),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2417,Z5831,Z2417,Z2417⟩,⟨Z3546,(R Z7128 u28 28),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3799,Z7347,(R u65 Z65 65)⟩,⟨(R Z887 u20 20),Z4675,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1794,(R Z5452 u91 91),Z1794,Z1794⟩,⟨Z2637,Z6498,Z2637,Z2637⟩⟩,⟨⟨(R u71 Z331 71),Z4042,(R (R Z7485 u44 44) u108 108),(R u71 Z331 71)⟩,⟨(R u54 Z1095 54),Z4839,(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨(R u71 Z2010 71),Z5571,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6820,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z496,(R Z4343 u91 91),(R Z7691 u28 28),Z496⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5237 u96 96),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2215,Z5693,Z2215,Z2215⟩,⟨Z3351,Z6976,Z3351,Z3351⟩⟩,⟨⟨(R (R (R u14 Z677 14) u30 30) u46 46),Z4473,(R (R Z7829 u44 44) u108 108),(R (R (R u14 Z677 14) u30 30) u46 46)⟩,⟨Z1594,(R Z5347 u96 96),Z1594,Z1594⟩,⟨Z2441,Z5978,Z2441,Z2441⟩,⟨Z3591,(R (R Z7167 u44 44) u108 108),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3861,Z7383,(R u71 (R u65 Z127 65) 71)⟩,⟨Z935,(R Z4771 u96 96),Z935,Z935⟩,⟨Z1834,(R Z5482 u91 91),Z1834,Z1834⟩,⟨(R u117 Z2758 117),Z6602,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u71 Z363 71),Z4235,Z7540,(R u71 Z363 71)⟩,⟨Z1129,Z4869,Z1129,Z1129⟩,⟨(R u120 Z2062 120),(R Z5609 u96 96),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u121 Z3047 121),Z6860,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R Z544 u91 91),Z4383,(R (R (R Z7737 u28 28) u44 44) u108 108),(R Z544 u91 91)⟩,⟨Z1361,Z5268,Z1361,Z1361⟩,⟨(R (R Z2316 u46 46) u61 61),Z5768,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3424,(R Z7020 u116 116),Z3424,Z3424⟩⟩,⟨⟨(R u71 Z740 71),Z4510,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u1 Z1666 1),Z5380,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z6058,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3635,Z7220,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3718,Z7272,(R u65 Z19 65)⟩,⟨(R Z806 u78 78),Z4603,(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R u102 Z1743 102),Z5410,(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z6218 u44 44) u108 108),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3986,Z7435,(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R u84 Z1019 84) u116 116),Z4798,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u117 (R u102 Z1903 102) 117),(R Z5516 u96 96),(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,⟨(R u117 Z2862 117),(R Z6754 u28 28),(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R u65 Z427 65),Z4279,Z7598,(R u65 Z427 65)⟩,⟨Z1182,Z5196,Z1182,Z1182⟩,⟨(R u121 Z2115 121),(R Z5637 u96 96),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3230,Z6895,Z3230,Z3230⟩⟩,⟨⟨Z589,(R Z4422 u96 96),(R (R Z7768 u28 28) u116 116),Z589⟩,⟨Z1479,Z5306,Z1479,Z1479⟩,⟨Z2401,Z5806,Z2401,Z2401⟩,⟨Z3491,Z7076,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3760,Z7298,(R u1 Z36 1)⟩,⟨(R u65 Z851 65),Z4651,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1768,(R (R Z5435 u91 91) u96 96),Z1768,Z1768⟩,⟨(R (R Z2612 u116 116) u118 118),Z6366,(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩⟩,⟨⟨(R u71 Z318 71),Z4012,(R Z7466 u116 116),(R u71 Z318 71)⟩,⟨(R u117 Z1067 117),Z4821,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1977,Z5552,Z1977,Z1977⟩,⟨(R u121 Z2949 121),Z6788,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z476,(R Z4314 u91 91),(R (R Z7639 u44 44) u108 108),Z476⟩,⟨(R u57 Z1244 57),(R Z5217 u91 91),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2185 u108 108),Z5675,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3319,Z6940,Z3319,Z3319⟩⟩,⟨⟨(R Z646 u78 78),(R Z4447 u96 96),(R Z7794 u116 116),(R Z646 u78 78)⟩,⟨Z1555,Z5331,Z1555,Z1555⟩,⟨Z2424,Z5842,Z2424,Z2424⟩,⟨Z3563,(R (R Z7141 u44 44) u108 108),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3824,(R (R (R Z7358 u28 28) u44 44) u108 108),(R u65 Z69 65)⟩,⟨(R u84 Z894 84),Z4691,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1815,(R Z5466 u91 91),Z1815,Z1815⟩,⟨Z2658,(R Z6534 u28 28),Z2658,Z2658⟩⟩,⟨⟨(R u7 Z335 7),Z4048,Z7492,(R u7 Z335 7)⟩,⟨Z1107,Z4843,Z1107,Z1107⟩,⟨(R u71 Z2018 71),Z5579,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3019 57),(R Z6839 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z503,(R Z4351 u91 91),(R (R Z7708 u44 44) u108 108),Z503⟩,⟨Z1322,(R Z5241 u96 96),Z1322,Z1322⟩,⟨Z2233,Z5701,Z2233,Z2233⟩,⟨Z3357,(R (R Z6988 u44 44) u108 108),Z3357,Z3357⟩⟩,⟨⟨(R u7 Z710 7),Z4480,(R Z7835 u116 116),(R u7 Z710 7)⟩,⟨(R (R Z1602 u91 91) u96 96),Z5354,(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2448,Z6002,Z2448,Z2448⟩,⟨Z3608,Z7182,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3866,Z7387,(R Z162 u20 20)⟩,⟨(R Z942 u20 20),Z4777,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z1844 u44 44),(R Z5488 u91 91),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),Z6634,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z367 71),Z4248,Z7552,(R u71 Z367 71)⟩,⟨(R u7 Z1139 7),Z4875,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u120 (R u102 Z2070 102) 120),(R Z5615 u96 96),(R u120 (R u102 Z2070 102) 120),(R u120 (R u102 Z2070 102) 120)⟩,⟨(R Z3069 u91 91),Z6868,(R Z3069 u91 91),(R Z3069 u91 91)⟩⟩,⟨⟨Z548,Z4392,(R Z7742 u28 28),Z548⟩,⟨(R Z1365 u28 28),Z5276,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2321 u61 61),Z5774,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3430,(R (R Z7031 u44 44) u108 108),Z3430,Z3430⟩⟩,⟨⟨(R u71 Z748 71),Z4563,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1689 65),Z5384,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2501 u108 108) u128 128),Z6082,(R (R Z2501 u108 108) u128 128),(R (R Z2501 u108 108) u128 128)⟩,⟨Z3647,Z7232,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3733,Z7278,(R u65 Z23 65)⟩,⟨(R (R Z810 u78 78) u96 96),Z4618,(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R u102 Z1750 102),(R Z5419 u91 91),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2563,Z6242,Z2563,Z2563⟩⟩,⟨⟨(R u14 Z261 14),(R Z3991 u91 91),(R Z7446 u28 28),(R u14 Z261 14)⟩,⟨Z1023,(R Z4805 u91 91),Z1023,Z1023⟩,⟨(R u102 Z1951 102),Z5523,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u120 Z2914 120),(R Z6762 u116 116),(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨Z440,Z4287,Z7612,Z440⟩,⟨(R (R Z1205 u20 20) u56 56),Z5201,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u121 Z2123 121),(R Z5645 u96 96),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6911,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R Z597 u108 108),(R Z4432 u96 96),Z7776,(R Z597 u108 108)⟩,⟨Z1490,(R Z5315 u91 91),Z1490,Z1490⟩,⟨Z2405,Z5817,Z2405,Z2405⟩,⟨Z3503,Z7089,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3775,(R Z7305 u116 116),(R u1 Z41 1)⟩,⟨Z859,Z4656,Z859,Z859⟩,⟨Z1777,(R (R Z5441 u91 91) u96 96),Z1777,Z1777⟩,⟨Z2620,Z6406,Z2620,Z2620⟩⟩,⟨⟨(R u71 Z322 71),Z4022,(R Z7472 u116 116),(R u71 Z322 71)⟩,⟨Z1079,(R Z4828 u96 96),Z1079,Z1079⟩,⟨(R u7 Z1987 7),Z5558,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2955 121),Z6800,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z486,(R (R Z4319 u91 91) u96 96),(R (R Z7656 u44 44) u108 108),Z486⟩,⟨(R u121 Z1268 121),Z5223,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2189,Z5681,Z2189,Z2189⟩,⟨Z3325,Z6953,Z3325,Z3325⟩⟩,⟨⟨Z651,(R Z4452 u96 96),(R (R Z7808 u44 44) u108 108),Z651⟩,⟨Z1559,Z5338,Z1559,Z1559⟩,⟨Z2432,Z5855,Z2432,Z2432⟩,⟨Z3569,(R (R Z7154 u44 44) u108 108),Z3569,Z3569⟩⟩⟩,⟨⟨⟨Z88,Z3835,Z7367,Z88⟩,⟨(R u84 Z903 84),Z4706,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1819,(R Z5472 u91 91),Z1819,Z1819⟩,⟨(R Z2663 u116 116),(R Z6550 u28 28),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u7 Z339 7),Z4205,Z7506,(R u7 Z339 7)⟩,⟨Z1114,Z4859,Z1114,Z1114⟩,⟨(R u71 Z2023 71),(R Z5589 u96 96),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3029 57),(R (R (R Z6844 u28 28) u44 44) u108 108),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z518,(R Z4365 u91 91),(R (R Z7719 u44 44) u108 108),Z518⟩,⟨Z1331,Z5248,Z1331,Z1331⟩,⟨(R Z2237 u108 108),Z5755,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3375,Z7003,Z3375,Z3375⟩⟩,⟨⟨(R u7 Z719 7),Z4488,(R (R (R Z7844 u44 44) u108 108) u116 116),(R u7 Z719 7)⟩,⟨Z1614,Z5358,Z1614,Z1614⟩,⟨Z2452,Z6018,Z2452,Z2452⟩,⟨Z3613,(R Z7192 u28 28),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3881,(R (R (R Z7393 u44 44) u108 108) u116 116),(R u84 Z181 84)⟩,⟨(R u84 Z997 84),Z4783,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1857,(R Z5494 u91 91),Z1857,Z1857⟩,⟨Z2825,(R (R Z6674 u44 44) u108 108),Z2825,Z2825⟩⟩,⟨⟨Z387,(R Z4256 u91 91),Z7556,Z387⟩,⟨(R u7 Z1146 7),Z4882,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2074,(R Z5619 u96 96),Z2074,Z2074⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z6872 u116 116),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4399,(R Z7749 u28 28),(R (R Z570 u28 28) u44 44)⟩,⟨Z1436,Z5283,Z1436,Z1436⟩,⟨Z2336,Z5782,Z2336,Z2336⟩,⟨Z3439,Z7047,Z3439,Z3439⟩⟩,⟨⟨Z758,Z4571,Z758,Z758⟩,⟨(R u65 Z1698 65),Z5390,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2506 u108 108) u128 128),Z6126,(R (R Z2506 u108 108) u128 128),(R (R Z2506 u108 108) u128 128)⟩,⟨Z3658,(R Z7248 u28 28),Z3658,Z3658⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3707,Z7259,(R u1 Z6 1)⟩,⟨(R u14 Z772 14),Z4587,(R u14 Z772 14),(R u14 Z772 14)⟩,⟨Z1720,Z5397,Z1720,Z1720⟩,⟨(R u121 Z2535 121),(R (R Z6154 u44 44) u108 108),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z189,Z3895,(R Z7413 u28 28),Z189⟩,⟨(R u84 Z1004 84),Z4789,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R (R Z1869 u108 108) u116 116),(R Z5508 u91 91),(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨(R u120 (R u117 Z2852 117) 120),Z6722,(R u120 (R u117 Z2852 117) 120),(R u120 (R u117 Z2852 117) 120)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4264 u96 96),Z7582,(R u1 Z401 1)⟩,⟨(R u71 Z1165 71),Z4889,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2089 57),(R Z5626 u96 96),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R (R Z3123 u108 108) u116 116) u128 128),(R (R (R Z6879 u44 44) u108 108) u116 116),(R (R (R Z3123 u108 108) u116 116) u128 128),(R (R (R Z3123 u108 108) u116 116) u128 128)⟩⟩,⟨⟨Z575,Z4414,(R (R (R Z7755 u28 28) u44 44) u108 108),Z575⟩,⟨Z1461,Z5293,Z1461,Z1461⟩,⟨(R Z2347 u125 125),Z5795,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3452,Z7061,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3752,(R (R Z7283 u44 44) u108 108),(R u65 Z29 65)⟩,⟨(R u1 Z827 1),Z4631,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u102 Z1755 102),(R Z5425 u91 91),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2576,Z6298,Z2576,Z2576⟩⟩,⟨⟨(R Z294 u78 78),(R Z3999 u96 96),Z7454,(R Z294 u78 78)⟩,⟨Z1051,(R Z4812 u91 91),Z1051,Z1051⟩,⟨(R u102 Z1963 102),Z5531,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R (R u120 (R (R Z2930 u116 116) u118 118) 120) u128 128),Z6774,(R (R u120 (R (R Z2930 u116 116) u118 118) 120) u128 128),(R (R u120 (R (R Z2930 u116 116) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u14 Z452 14),Z4305,Z7620,(R u14 Z452 14)⟩,⟨(R u120 (R u84 Z1215 84) 120),(R (R Z5209 u91 91) u96 96),(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z5665,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R (R Z3258 u125 125) u128 128),Z6923,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u14 Z605 14),(R Z4439 u96 96),Z7784,(R u14 Z605 14)⟩,⟨(R Z1499 u125 125),(R Z5321 u91 91),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2412,Z5826,Z2412,Z2412⟩,⟨Z3522,(R (R Z7114 u44 44) u108 108),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3786,(R (R Z7328 u44 44) u108 108),(R u65 Z62 65)⟩,⟨Z882,Z4670,Z882,Z882⟩,⟨Z1790,(R Z5447 u91 91),Z1790,Z1790⟩,⟨Z2633,Z6446,Z2633,Z2633⟩⟩,⟨⟨(R u71 Z328 71),Z4027,(R Z7481 u116 116),(R u71 Z328 71)⟩,⟨Z1088,(R Z4833 u96 96),Z1088,Z1088⟩,⟨(R u7 Z1996 7),Z5566,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2963 121),(R (R Z6814 u44 44) u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z491 u78 78),(R Z4339 u91 91),(R Z7676 u116 116),(R Z491 u78 78)⟩,⟨(R Z1282 u91 91),Z5233,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R Z2212 u44 44),Z5688,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3337,(R (R Z6967 u44 44) u108 108),Z3337,Z3337⟩⟩,⟨⟨(R (R u14 Z673 14) u30 30),(R Z4466 u96 96),(R (R Z7823 u44 44) u108 108),(R (R u14 Z673 14) u30 30)⟩,⟨Z1566,(R Z5344 u96 96),Z1566,Z1566⟩,⟨Z2438,Z5962,Z2438,Z2438⟩,⟨Z3577,(R Z7161 u116 116),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3858,(R Z7375 u116 116),(R u71 (R u65 Z115 65) 71)⟩,⟨Z915,Z4732,Z915,Z915⟩,⟨Z1828,(R Z5479 u91 91),Z1828,Z1828⟩,⟨Z2680,(R (R Z6586 u44 44) u108 108),Z2680,Z2680⟩⟩,⟨⟨(R u7 Z344 7),Z4227,(R (R (R Z7527 u28 28) u44 44) u108 108),(R u7 Z344 7)⟩,⟨(R Z1126 u118 118),Z4866,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R (R Z2054 u38 38) u56 56),(R Z5596 u96 96),(R (R Z2054 u38 38) u56 56),(R (R Z2054 u38 38) u56 56)⟩,⟨(R u57 Z3034 57),(R Z6854 u116 116),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z540 u91 91),(R Z4372 u96 96),(R Z7730 u116 116),(R Z540 u91 91)⟩,⟨Z1340,Z5253,Z1340,Z1340⟩,⟨Z2295,Z5762,Z2295,Z2295⟩,⟨Z3388,(R (R Z7012 u44 44) u108 108),Z3388,Z3388⟩⟩,⟨⟨(R u71 Z733 71),Z4496,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5375,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z6046,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3619,Z7209,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3713,Z7265,(R u1 Z16 1)⟩,⟨Z791,Z4595,Z791,Z791⟩,⟨(R Z1738 u38 38),Z5403,(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6190,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3967,(R Z7421 u116 116),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1013 84),Z4793,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u102 Z1899 102),(R Z5513 u96 96),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u120 Z2856 120),Z6742,(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R u65 Z421 65),Z4275,(R (R (R Z7593 u28 28) u44 44) u108 108),(R u65 Z421 65)⟩,⟨(R u71 Z1172 71),Z4903,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2100 57),(R Z5632 u96 96),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),Z6888,(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128)⟩⟩,⟨⟨Z583,Z4418,(R (R Z7761 u28 28) u116 116),Z583⟩,⟨(R (R Z1472 u30 30) u61 61),Z5301,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u126 Z2386 126),Z5801,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3471,(R Z7072 u28 28),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3757,Z7294,(R u65 Z33 65)⟩,⟨(R u65 Z845 65),Z4646,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1762,(R (R Z5431 u91 91) u96 96),Z1762,Z1762⟩,⟨(R (R Z2607 u116 116) u118 118),Z6350,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩⟩,⟨⟨(R u7 Z305 7),Z4003,Z7461,(R u7 Z305 7)⟩,⟨(R u117 Z1058 117),Z4817,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R (R u102 Z1974 102) u118 118),Z5545,(R (R u102 Z1974 102) u118 118),(R (R u102 Z1974 102) u118 118)⟩,⟨(R u57 Z2946 57),Z6785,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z460,Z4310,Z7631,Z460⟩,⟨Z1235,(R Z5214 u91 91),Z1235,Z1235⟩,⟨Z2171,Z5672,Z2171,Z2171⟩,⟨(R Z3263 u125 125),Z6933,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z638,(R Z4443 u96 96),(R Z7789 u116 116),Z638⟩,⟨(R (R Z1547 u78 78) u96 96),(R Z5327 u96 96),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2418,Z5837,Z2418,Z2418⟩,⟨Z3547,(R Z7131 u28 28),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3800,(R (R Z7349 u44 44) u108 108),(R u65 Z66 65)⟩,⟨(R Z888 u20 20),Z4676,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1799,(R Z5453 u91 91),Z1799,Z1799⟩,⟨Z2651,Z6502,Z2651,Z2651⟩⟩,⟨⟨(R u71 Z332 71),Z4044,(R Z7486 u116 116),(R u71 Z332 71)⟩,⟨Z1103,Z4840,Z1103,Z1103⟩,⟨(R u71 Z2012 71),Z5572,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6823,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z497,(R Z4347 u91 91),(R (R (R Z7693 u28 28) u44 44) u108 108),Z497⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5238 u96 96),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2226,Z5696,Z2226,Z2226⟩,⟨Z3352,(R (R Z6978 u44 44) u108 108),Z3352,Z3352⟩⟩,⟨⟨(R (R (R u14 Z678 14) u30 30) u46 46),Z4474,(R Z7830 u116 116),(R (R (R u14 Z678 14) u30 30) u46 46)⟩,⟨Z1595,(R Z5350 u96 96),Z1595,Z1595⟩,⟨Z2443,(R Z5990 u28 28),Z2443,Z2443⟩,⟨Z3593,(R (R (R Z7168 u44 44) u108 108) u116 116),Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z141,Z3862,(R (R Z7384 u44 44) u108 108),Z141⟩,⟨(R Z938 u20 20),Z4772,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1837,(R Z5483 u91 91),Z1837,Z1837⟩,⟨(R u117 Z2761 117),Z6610,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u71 Z364 71),Z4236,Z7546,(R u71 Z364 71)⟩,⟨(R u7 Z1132 7),Z4870,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u120 Z2064 120),(R Z5610 u96 96),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u121 Z3055 121),Z6863,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R Z545 u91 91),Z4386,(R Z7738 u28 28),(R Z545 u91 91)⟩,⟨(R Z1362 u28 28),Z5269,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R (R Z2318 u46 46) u61 61),Z5769,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3425,Z7022,Z3425,Z3425⟩⟩,⟨⟨(R u71 Z742 71),Z4554,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1672 1),Z5381,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2482,(R Z6062 u28 28),Z2482,Z2482⟩,⟨Z3642,Z7221,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3719,(R (R Z7274 u44 44) u108 108),(R u65 Z20 65)⟩,⟨(R (R Z807 u78 78) u96 96),Z4614,(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,⟨(R u102 Z1744 102),Z5411,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6222,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3987,Z7438,(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z4799 u91 91),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u117 (R u102 Z1905 102) 117),(R Z5519 u96 96),(R u117 (R u102 Z1905 102) 117),(R u117 (R u102 Z1905 102) 117)⟩,⟨(R u117 Z2863 117),Z6757,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u65 Z430 65),Z4283,Z7599,(R u65 Z430 65)⟩,⟨Z1184,Z5198,Z1184,Z1184⟩,⟨(R u121 Z2117 121),(R Z5638 u96 96),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3231,(R (R Z6897 u44 44) u108 108),Z3231,Z3231⟩⟩,⟨⟨Z593,(R Z4424 u96 96),Z7770,Z593⟩,⟨Z1481,Z5312,Z1481,Z1481⟩,⟨Z2402,Z5809,Z2402,Z2402⟩,⟨Z3498,(R (R Z7078 u44 44) u108 108),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3762,Z7300,(R u1 Z37 1)⟩,⟨(R u65 Z853 65),Z4652,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1771,(R (R Z5436 u91 91) u96 96),Z1771,Z1771⟩,⟨Z2613,(R (R Z6386 u44 44) u108 108),Z2613,Z2613⟩⟩,⟨⟨(R u71 Z319 71),Z4014,Z7468,(R u71 Z319 71)⟩,⟨Z1070,Z4824,Z1070,Z1070⟩,⟨(R u7 Z1981 7),Z5553,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2951 121),(R (R Z6789 u44 44) u108 108),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z480,(R Z4315 u91 91),(R Z7643 u28 28),Z480⟩,⟨(R u57 Z1245 57),(R Z5220 u91 91),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2186 u108 108),Z5678,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3321,(R (R Z6942 u44 44) u108 108),Z3321,Z3321⟩⟩,⟨⟨(R Z647 u78 78),(R Z4448 u96 96),(R (R Z7799 u44 44) u108 108),(R Z647 u78 78)⟩,⟨Z1556,Z5332,Z1556,Z1556⟩,⟨Z2426,Z5845,Z2426,Z2426⟩,⟨Z3564,(R Z7143 u116 116),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3825,Z7363,(R u65 Z70 65)⟩,⟨Z897,Z4702,Z897,Z897⟩,⟨Z1816,(R Z5467 u91 91),Z1816,Z1816⟩,⟨(R Z2660 u116 116),(R Z6538 u28 28),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u7 Z336 7),Z4191,Z7495,(R u7 Z336 7)⟩,⟨Z1108,Z4844,Z1108,Z1108⟩,⟨(R u71 Z2019 71),Z5580,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3020 57),(R Z6841 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z512,(R Z4352 u91 91),Z7712,Z512⟩,⟨Z1325,(R Z5242 u96 96),Z1325,Z1325⟩,⟨Z2234,Z5707,Z2234,Z2234⟩,⟨Z3359,(R Z6992 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u7 Z713 7),Z4482,(R (R Z7837 u44 44) u108 108),(R u7 Z713 7)⟩,⟨(R Z1603 u96 96),Z5355,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2449,Z6006,Z2449,Z2449⟩,⟨Z3609,(R (R Z7184 u44 44) u108 108),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3868,(R (R Z7388 u44 44) u108 108),(R Z164 u20 20)⟩,⟨Z943,Z4778,Z943,Z943⟩,⟨Z1845,(R Z5489 u91 91),Z1845,Z1845⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R Z6638 u44 44) u108 108),(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z368 71),Z4249,(R (R Z7553 u44 44) u108 108),(R u71 Z368 71)⟩,⟨(R u7 Z1141 7),Z4876,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u102 Z2071 102),(R Z5616 u96 96),(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨Z3071,Z6869,Z3071,Z3071⟩⟩,⟨⟨Z551,Z4393,(R (R (R Z7744 u28 28) u44 44) u108 108),Z551⟩,⟨(R Z1366 u28 28),Z5278,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2323,Z5777,Z2323,Z2323⟩,⟨Z3433,(R (R (R Z7032 u44 44) u108 108) u116 116),Z3433,Z3433⟩⟩,⟨⟨(R u71 Z749 71),Z4567,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1692 65),Z5385,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2503 u108 108) u128 128),(R (R Z6086 u44 44) u108 108),(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩,⟨Z3649,(R (R Z7234 u44 44) u108 108),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3735,(R (R Z7279 u44 44) u108 108),(R u65 Z25 65)⟩,⟨(R u1 Z814 1),Z4619,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u102 Z1751 102),(R Z5421 u91 91),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u54 Z2566 54),Z6258,(R u54 Z2566 54),(R u54 Z2566 54)⟩⟩,⟨⟨(R Z270 u38 38),(R Z3992 u91 91),(R Z7447 u28 28),(R Z270 u38 38)⟩,⟨Z1044,(R Z4806 u91 91),Z1044,Z1044⟩,⟨(R u102 Z1952 102),Z5524,(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R (R u120 (R (R Z2925 u116 116) u118 118) 120) u128 128),Z6766,(R (R u120 (R (R Z2925 u116 116) u118 118) 120) u128 128),(R (R u120 (R (R Z2925 u116 116) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u14 Z441 14),Z4288,(R (R Z7614 u44 44) u108 108),(R u14 Z441 14)⟩,⟨(R Z1206 u56 56),Z5202,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u121 Z2125 121),(R Z5646 u96 96),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R Z3235 u61 61) u64 64),(R (R Z6913 u44 44) u108 108),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R Z598 u108 108),(R Z4434 u96 96),(R (R Z7778 u44 44) u108 108),(R Z598 u108 108)⟩,⟨(R Z1495 u125 125),(R Z5317 u91 91),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2406,Z5818,Z2406,Z2406⟩,⟨Z3505,(R (R Z7091 u44 44) u108 108),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3776,Z7314,(R u1 Z42 1)⟩,⟨Z864,Z4665,Z864,Z864⟩,⟨Z1779,(R (R Z5442 u91 91) u96 96),Z1779,Z1779⟩,⟨Z2623,Z6422,Z2623,Z2623⟩⟩,⟨⟨(R u71 Z324 71),Z4023,Z7474,(R u71 Z324 71)⟩,⟨(R u54 Z1080 54),(R Z4829 u96 96),(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨(R u7 Z1990 7),Z5559,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2956 121),(R (R Z6802 u44 44) u108 108),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z487 u78 78),(R (R Z4320 u91 91) u96 96),Z7661,(R Z487 u78 78)⟩,⟨(R u121 Z1270 121),Z5225,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2202,Z5682,Z2202,Z2202⟩,⟨Z3326,(R (R Z6955 u44 44) u108 108),Z3326,Z3326⟩⟩,⟨⟨(R u14 Z653 14),(R Z4461 u96 96),Z7809,(R u14 Z653 14)⟩,⟨Z1560,Z5339,Z1560,Z1560⟩,⟨Z2433,Z5856,Z2433,Z2433⟩,⟨Z3570,(R Z7156 u116 116),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3837,(R Z7368 u116 116),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z904 84),Z4707,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1821,(R Z5473 u91 91),Z1821,Z1821⟩,⟨(R Z2664 u116 116),(R (R (R Z6554 u28 28) u44 44) u108 108),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u7 Z340 7),Z4206,Z7513,(R u7 Z340 7)⟩,⟨Z1116,Z4860,Z1116,Z1116⟩,⟨Z2030,(R Z5590 u96 96),Z2030,Z2030⟩,⟨(R u57 Z3030 57),(R Z6845 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z519,(R Z4366 u91 91),Z7720,Z519⟩,⟨Z1336,Z5249,Z1336,Z1336⟩,⟨(R Z2238 u108 108),Z5756,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3382,(R (R Z7005 u44 44) u108 108),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z720 7),Z4490,(R Z7846 u116 116),(R u7 Z720 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5361,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2453,(R Z6022 u116 116),Z2453,Z2453⟩,⟨Z3614,Z7196,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3882,(R (R Z7394 u44 44) u108 108),(R u84 Z183 84)⟩,⟨(R u84 Z998 84),(R Z4784 u91 91),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R (R Z1865 u108 108) u116 116),(R Z5497 u91 91),(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨Z2842,(R Z6682 u116 116),Z2842,Z2842⟩⟩,⟨⟨(R u1 Z389 1),Z4259,(R (R Z7561 u44 44) u108 108),(R u1 Z389 1)⟩,⟨(R u7 Z1148 7),Z4883,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u120 Z2075 120),(R Z5620 u96 96),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z6873,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4400,(R (R (R Z7750 u28 28) u44 44) u108 108),(R (R Z571 u28 28) u44 44)⟩,⟨(R u84 Z1440 84),Z5284,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R Z2342 u125 125),Z5788,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3445,(R (R Z7049 u44 44) u108 108),Z3445,Z3445⟩⟩,⟨⟨(R u14 Z759 14),Z4582,(R u14 Z759 14),(R u14 Z759 14)⟩,⟨(R u65 Z1700 65),Z5391,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2507,(R Z6130 u28 28),Z2507,Z2507⟩,⟨Z3663,(R Z7251 u28 28),Z3663,Z3663⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3708,(R (R Z7261 u44 44) u108 108),(R u1 Z10 1)⟩,⟨(R u14 Z774 14),Z4590,(R u14 Z774 14),(R u14 Z774 14)⟩,⟨Z1726,Z5398,Z1726,Z1726⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6162 u116 116),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨Z194,Z3939,Z7416,Z194⟩,⟨(R u84 Z1007 84),Z4790,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R (R Z1870 u108 108) u116 116),(R Z5509 u96 96),(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨(R u120 (R u117 Z2853 117) 120),Z6725,(R u120 (R u117 Z2853 117) 120),(R u120 (R u117 Z2853 117) 120)⟩⟩,⟨⟨(R u1 Z402 1),Z4266,(R Z7588 u28 28),(R u1 Z402 1)⟩,⟨(R u71 Z1167 71),Z4892,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2095 57),(R Z5627 u96 96),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3205 126),(R (R Z6880 u44 44) u108 108),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z577,Z4415,(R Z7756 u28 28),Z577⟩,⟨(R (R Z1469 u30 30) u61 61),Z5296,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u126 Z2377 126),Z5796,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3454,Z7062,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3753,(R Z7285 u116 116),(R u65 Z30 65)⟩,⟨(R u1 Z828 1),Z4642,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u102 Z1756 102),(R Z5426 u91 91),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u54 Z2579 54),Z6314,(R u54 Z2579 54),(R u54 Z2579 54)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4000 u96 96),Z7455,(R u7 Z302 7)⟩,⟨(R u117 Z1053 117),(R Z4813 u96 96),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u102 Z1965 102),Z5542,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R u57 Z2939 57),(R (R Z6775 u44 44) u108 108),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u14 Z453 14),Z4306,(R (R Z7627 u44 44) u108 108),(R u14 Z453 14)⟩,⟨(R u120 (R u84 Z1221 84) 120),(R Z5210 u91 91),(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z5666,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R (R Z3259 u125 125) u128 128),Z6925,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u14 Z609 14),(R Z4440 u96 96),(R Z7785 u116 116),(R u14 Z609 14)⟩,⟨(R u126 Z1533 126),(R Z5322 u91 91),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2413,Z5827,Z2413,Z2413⟩,⟨Z3524,Z7122,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3787,Z7337,(R u65 Z63 65)⟩,⟨Z884,Z4671,Z884,Z884⟩,⟨Z1791,(R Z5448 u91 91),Z1791,Z1791⟩,⟨Z2634,Z6450,Z2634,Z2634⟩⟩,⟨⟨(R u71 Z329 71),Z4030,(R (R Z7483 u44 44) u108 108),(R u71 Z329 71)⟩,⟨(R u54 Z1089 54),(R Z4836 u96 96),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R u7 Z1997 7),Z5567,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z6816 u116 116),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R Z492 u78 78),(R Z4340 u91 91),(R (R Z7682 u44 44) u108 108),(R Z492 u78 78)⟩,⟨Z1288,Z5234,Z1288,Z1288⟩,⟨(R Z2213 u44 44),Z5691,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3339,Z6973,Z3339,Z3339⟩⟩,⟨⟨(R (R (R u14 Z675 14) u30 30) u46 46),(R Z4467 u96 96),(R (R Z7827 u44 44) u108 108),(R (R (R u14 Z675 14) u30 30) u46 46)⟩,⟨Z1574,(R Z5345 u96 96),Z1574,Z1574⟩,⟨Z2439,Z5966,Z2439,Z2439⟩,⟨Z3579,Z7162,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3859,Z7377,(R u71 (R u65 Z125 65) 71)⟩,⟨Z917,(R Z4769 u91 91),Z917,Z917⟩,⟨Z1830,(R Z5480 u91 91),Z1830,Z1830⟩,⟨(R (R Z2692 u20 20) u56 56),Z6590,(R (R Z2692 u20 20) u56 56),(R (R Z2692 u20 20) u56 56)⟩⟩,⟨⟨(R u71 Z361 71),Z4229,Z7533,(R u71 Z361 71)⟩,⟨(R Z1127 u118 118),Z4867,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u102 Z2058 102),(R Z5597 u96 96),(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u121 Z3045 121),Z6857,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z541,Z4374,(R Z7734 u28 28),Z541⟩,⟨Z1355,Z5256,Z1355,Z1355⟩,⟨Z2308,Z5766,Z2308,Z2308⟩,⟨Z3390,Z7016,Z3390,Z3390⟩⟩,⟨⟨(R u71 Z736 71),Z4506,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1659,Z5376,Z1659,Z1659⟩,⟨(R (R Z2478 u46 46) u64 64),Z6050,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3620,(R (R Z7211 u44 44) u108 108),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3715,(R (R Z7268 u44 44) u108 108),(R u1 Z17 1)⟩,⟨Z802,Z4599,Z802,Z802⟩,⟨Z1740,Z5406,Z1740,Z1740⟩,⟨(R u121 Z2547 121),Z6202,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3983,Z7428,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1017 84),Z4794,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u117 (R u102 Z1900 102) 117),(R Z5514 u96 96),(R u117 (R u102 Z1900 102) 117),(R u117 (R u102 Z1900 102) 117)⟩,⟨(R u120 Z2859 120),(R (R Z6744 u44 44) u108 108),(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R u65 Z422 65),Z4276,(R (R Z7595 u28 28) u116 116),(R u65 Z422 65)⟩,⟨(R u71 Z1174 71),(R Z5193 u91 91),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2102 57),(R Z5633 u96 96),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3211,Z6892,Z3211,Z3211⟩⟩,⟨⟨Z584,Z4419,(R (R (R Z7763 u28 28) u44 44) u108 108),Z584⟩,⟨Z1475,Z5302,Z1475,Z1475⟩,⟨(R u126 (R u102 Z2388 102) 126),Z5802,(R u126 (R u102 Z2388 102) 126),(R u126 (R u102 Z2388 102) 126)⟩,⟨Z3472,Z7073,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3758,Z7295,(R u65 Z34 65)⟩,⟨(R u65 Z847 65),Z4647,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1765,(R (R Z5433 u91 91) u96 96),Z1765,Z1765⟩,⟨(R (R Z2608 u116 116) u118 118),Z6354,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩⟩,⟨⟨(R u7 Z306 7),Z4004,Z7462,(R u7 Z306 7)⟩,⟨(R u117 Z1062 117),Z4819,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R (R u102 Z1975 102) u118 118),Z5549,(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R u57 Z2947 57),Z6786,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z469,Z4311,Z7634,Z469⟩,⟨(R u57 Z1239 57),(R Z5215 u91 91),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2180,Z5673,Z2180,Z2180⟩,⟨Z3317,Z6937,Z3317,Z3317⟩⟩,⟨⟨Z641,(R Z4445 u96 96),(R (R Z7791 u44 44) u108 108),Z641⟩,⟨Z1553,Z5328,Z1553,Z1553⟩,⟨Z2420,Z5838,Z2420,Z2420⟩,⟨Z3548,(R (R (R Z7133 u28 28) u44 44) u108 108),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3821,(R Z7353 u28 28),(R u65 Z67 65)⟩,⟨(R u84 Z891 84),Z4686,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1813,(R Z5464 u91 91),Z1813,Z1813⟩,⟨Z2656,(R (R Z6518 u44 44) u108 108),Z2656,Z2656⟩⟩,⟨⟨(R u71 Z333 71),Z4046,(R Z7488 u116 116),(R u71 Z333 71)⟩,⟨Z1104,Z4841,Z1104,Z1104⟩,⟨(R u71 Z2013 71),Z5575,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R (R Z6825 u44 44) u108 108),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z499,(R Z4348 u91 91),Z7699,Z499⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5239 u96 96),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2230,Z5697,Z2230,Z2230⟩,⟨Z3353,Z6983,Z3353,Z3353⟩⟩,⟨⟨Z705,Z4475,Z7831,Z705⟩,⟨(R (R Z1600 u91 91) u96 96),(R Z5351 u96 96),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2444,Z5994,Z2444,Z2444⟩,⟨Z3595,(R (R Z7169 u44 44) u108 108),Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z156,Z3863,Z7385,Z156⟩,⟨(R Z940 u20 20),Z4775,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1839 u44 44),(R Z5486 u91 91),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R Z6614 u44 44) u108 108),(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z365 71),Z4245,(R (R Z7548 u44 44) u108 108),(R u71 Z365 71)⟩,⟨(R u7 Z1135 7),Z4871,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u102 Z2067 102),(R Z5611 u96 96),(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R u121 Z3056 121),(R (R Z6865 u44 44) u108 108),(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨Z546,Z4387,(R (R Z7739 u28 28) u116 116),Z546⟩,⟨(R Z1363 u28 28),Z5270,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2319 u46 46) u61 61),Z5772,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3427,(R (R Z7023 u44 44) u108 108),Z3427,Z3427⟩⟩,⟨⟨(R u71 Z745 71),Z4559,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1674 1),Z5382,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2489,Z6070,Z2489,Z2489⟩,⟨Z3644,(R (R Z7223 u44 44) u108 108),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3722,(R Z7276 u116 116),(R u65 Z21 65)⟩,⟨(R (R Z808 u78 78) u96 96),Z4615,(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨Z1746,Z5417,Z1746,Z1746⟩,⟨Z2560,(R Z6226 u116 116),Z2560,Z2560⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3988,(R (R Z7440 u44 44) u108 108),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R u84 Z1021 84) u116 116),(R (R Z4800 u91 91) u96 96),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u117 Z1911 117),(R Z5520 u96 96),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2864 117),Z6758,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u65 Z431 65),Z4284,(R (R Z7601 u44 44) u108 108),(R u65 Z431 65)⟩,⟨Z1196,Z5199,Z1196,Z1196⟩,⟨(R u121 Z2119 121),(R Z5641 u96 96),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6902,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R Z594 u108 108),(R Z4430 u96 96),(R (R Z7772 u44 44) u108 108),(R Z594 u108 108)⟩,⟨Z1484,(R Z5313 u91 91),Z1484,Z1484⟩,⟨Z2403,Z5810,Z2403,Z2403⟩,⟨Z3500,Z7079,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3763,Z7301,(R u1 Z38 1)⟩,⟨(R u65 Z854 65),Z4654,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1773,(R (R Z5437 u91 91) u96 96),Z1773,Z1773⟩,⟨Z2614,Z6390,Z2614,Z2614⟩⟩,⟨⟨(R u71 Z320 71),Z4019,Z7469,(R u71 Z320 71)⟩,⟨Z1076,Z4825,Z1076,Z1076⟩,⟨(R u7 Z1984 7),Z5554,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2952 121),Z6790,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z481,(R Z4316 u91 91),(R Z7646 u28 28),Z481⟩,⟨(R u57 Z1248 57),(R Z5221 u91 91),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2187,Z5679,Z2187,Z2187⟩,⟨Z3322,Z6943,Z3322,Z3322⟩⟩,⟨⟨(R Z649 u78 78),(R Z4450 u96 96),Z7803,(R Z649 u78 78)⟩,⟨Z1557,Z5333,Z1557,Z1557⟩,⟨Z2428,Z5846,Z2428,Z2428⟩,⟨Z3566,(R (R Z7148 u44 44) u108 108),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3830,Z7364,(R u65 Z71 65)⟩,⟨(R u84 Z901 84),Z4703,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1817,(R Z5468 u91 91),Z1817,Z1817⟩,⟨(R Z2661 u116 116),(R Z6542 u28 28),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4195 u91 91),(R Z7499 u116 116),(R u7 Z337 7)⟩,⟨Z1110,Z4847,Z1110,Z1110⟩,⟨(R u71 Z2021 71),Z5586,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3021 57),(R Z6842 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z514,(R Z4362 u91 91),(R (R Z7714 u44 44) u108 108),Z514⟩,⟨Z1326,(R Z5245 u96 96),Z1326,Z1326⟩,⟨Z2235,Z5753,Z2235,Z2235⟩,⟨Z3372,(R Z6995 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u7 Z714 7),Z4484,(R (R (R Z7838 u44 44) u108 108) u116 116),(R u7 Z714 7)⟩,⟨(R (R Z1604 u91 91) u96 96),Z5356,(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨Z2450,Z6010,Z2450,Z2450⟩,⟨Z3610,Z7185,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3875,(R Z7390 u116 116),(R Z165 u20 20)⟩,⟨(R u84 Z947 84),Z4779,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1848,(R Z5492 u91 91),Z1848,Z1848⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z6646 u116 116),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u71 Z369 71),Z4251,Z7554,(R u71 Z369 71)⟩,⟨(R u7 Z1143 7),Z4877,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u120 (R u102 Z2072 102) 120),(R Z5617 u96 96),(R u120 (R u102 Z2072 102) 120),(R u120 (R u102 Z2072 102) 120)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R Z6870 u44 44) u108 108),(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z557,Z4395,(R (R Z7746 u28 28) u116 116),Z557⟩,⟨(R u84 Z1434 84),Z5279,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2325,Z5778,Z2325,Z2325⟩,⟨Z3434,(R (R Z7033 u44 44) u108 108),Z3434,Z3434⟩⟩,⟨⟨(R u71 Z751 71),Z4568,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1694 65),Z5388,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2504 u128 128),(R Z6094 u116 116),(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3651,Z7242,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3737,Z7280,(R u65 Z26 65)⟩,⟨(R u1 Z817 1),Z4623,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1752,(R Z5422 u91 91),Z1752,Z1752⟩,⟨(R u54 Z2567 54),Z6270,(R u54 Z2567 54),(R u54 Z2567 54)⟩⟩,⟨⟨(R u102 Z286 102),Z3994,(R (R (R Z7449 u28 28) u44 44) u108 108),(R u102 Z286 102)⟩,⟨(R Z1046 u53 53),(R Z4807 u91 91),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u102 Z1954 102),Z5525,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128),Z6770,(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128),(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u14 Z446 14),Z4291,Z7615,(R u14 Z446 14)⟩,⟨(R (R Z1207 u20 20) u56 56),Z5206,(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R u121 Z2126 121),(R Z5652 u96 96),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3254,Z6917,Z3254,Z3254⟩⟩,⟨⟨Z599,(R Z4435 u96 96),(R Z7780 u116 116),Z599⟩,⟨(R Z1496 u125 125),(R Z5318 u91 91),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2407,Z5821,Z2407,Z2407⟩,⟨Z3517,Z7101,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3780,(R (R Z7316 u44 44) u108 108),(R u1 Z43 1)⟩,⟨Z869,Z4666,Z869,Z869⟩,⟨Z1782,(R Z5444 u91 91),Z1782,Z1782⟩,⟨Z2626,(R (R Z6434 u44 44) u108 108),Z2626,Z2626⟩⟩,⟨⟨(R u71 Z325 71),Z4024,(R (R Z7475 u44 44) u108 108),(R u71 Z325 71)⟩,⟨Z1082,(R Z4830 u96 96),Z1082,Z1082⟩,⟨(R u7 Z1992 7),Z5560,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2957 121),Z6806,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z488 u78 78),(R Z4322 u91 91),Z7667,(R Z488 u78 78)⟩,⟨(R u121 Z1271 121),Z5226,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2204,Z5685,Z2204,Z2204⟩,⟨Z3327,Z6962,Z3327,Z3327⟩⟩,⟨⟨(R u14 Z654 14),(R Z4462 u96 96),(R (R (R Z7813 u44 44) u108 108) u116 116),(R u14 Z654 14)⟩,⟨Z1562,(R Z5340 u96 96),Z1562,Z1562⟩,⟨Z2434,Z5862,Z2434,Z2434⟩,⟨Z3572,Z7158,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3840,Z7371,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z905 84),Z4708,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1822,(R Z5474 u91 91),Z1822,Z1822⟩,⟨Z2668,(R Z6558 u28 28),Z2668,Z2668⟩⟩,⟨⟨(R u7 Z341 7),Z4208,(R (R Z7518 u44 44) u108 108),(R u7 Z341 7)⟩,⟨Z1119,Z4861,Z1119,Z1119⟩,⟨Z2035,(R Z5591 u96 96),Z2035,Z2035⟩,⟨(R u57 Z3031 57),(R (R Z6846 u28 28) u116 116),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z523,(R Z4367 u91 91),(R Z7721 u116 116),Z523⟩,⟨Z1337,Z5250,Z1337,Z1337⟩,⟨(R Z2239 u108 108),Z5759,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3384,(R Z7007 u116 116),Z3384,Z3384⟩⟩,⟨⟨(R u7 Z722 7),Z4492,(R (R (R Z7849 u44 44) u108 108) u116 116),(R u7 Z722 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5362,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2454,Z6026,Z2454,Z2454⟩,⟨Z3615,(R (R Z7198 u44 44) u108 108),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3883,Z7402,(R u84 Z184 84)⟩,⟨(R u84 Z999 84),Z4785,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R Z1866 u108 108),(R Z5498 u91 91),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2843,(R (R Z6690 u44 44) u108 108),Z2843,Z2843⟩⟩,⟨⟨(R u1 Z392 1),Z4260,(R (R (R Z7562 u44 44) u108 108) u116 116),(R u1 Z392 1)⟩,⟨(R u71 Z1158 71),Z4884,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u120 Z2076 120),(R Z5623 u96 96),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R (R (R Z3118 u108 108) u116 116) u128 128),(R (R Z6874 u44 44) u108 108),(R (R (R Z3118 u108 108) u116 116) u128 128),(R (R (R Z3118 u108 108) u116 116) u128 128)⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4403,(R (R Z7752 u28 28) u116 116),(R (R Z572 u28 28) u44 44)⟩,⟨(R (R Z1443 u91 91) u96 96),Z5285,(R (R Z1443 u91 91) u96 96),(R (R Z1443 u91 91) u96 96)⟩,⟨(R Z2344 u125 125),Z5790,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3446,(R Z7051 u116 116),Z3446,Z3446⟩⟩,⟨⟨(R u14 Z761 14),Z4583,(R u14 Z761 14),(R u14 Z761 14)⟩,⟨(R u65 Z1701 65),Z5392,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2509 57),Z6134,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3670,(R (R (R Z7253 u28 28) u44 44) u108 108),Z3670,Z3670⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35788 ok35788)
