import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1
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
private def s41633 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3260743) (lf 8781415875692177211418) (lf 90117)) (node (lf 87046200935750735069642768) (lf 1008911876090232839) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 106115691323553) (lf 8486367059599694495788) (lf 106115691323553) (lf 106115691323553)) (node (lf 123709890961617) (lf 7453115184498247565320) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 1155211) (lf 3375485) (lf 891803992664358950) (lf 1155211)) (node (lf 127005875298467) (lf 1117019160485757030) (lf 127005875298467) (lf 127005875298467)) (node (lf 12175328513094792527882) (lf 8855355988668131672116) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7584194605) (lf 891787499989942280) (lf 7584194605) (lf 7584194605))) (node (node (lf 10403094675) (lf 954848891969896476) (lf 999907975907491910) (lf 10403094675)) (node (lf 12819243183) (lf 7527136356769936703512) (lf 12819243183) (lf 12819243183)) (node (lf 6510223377) (lf 1116992771199942710) (lf 6510223377) (lf 6510223377)) (node (lf 1859763) (lf 972874285930905612) (lf 1859763) (lf 1859763))) (node (node (lf 88520954929301) (lf 1035926879670681652) (lf 88520954929301) (lf 88520954929301)) (node (lf 105015642742935) (lf 85769020981276) (lf 105015642742935) (lf 105015642742935)) (node (lf 9076798002144061571222) (lf 8855446073854818779212) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3227927) (lf 936830093333495828) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1204359) (lf 3473749) (lf 7010528447911373914144) (lf 1204359)) (node (lf 1008911880453062800) (lf 1008918476045942860) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 15235375299) (lf 9150539918246993887276) (lf 15235375299) (lf 15235375299)) (node (lf 15504007331) (lf 7010438362724686807048) (lf 15504007331) (lf 15504007331))) (node (node (lf 7527046280383705464964) (lf 136348770959367) (lf 8191210146121038413866) (lf 7527046280383705464964)) (node (lf 32438613270563) (lf 7084252369413516525592) (lf 32438613270563) (lf 32438613270563)) (node (lf 12249124497688531337228) (lf 9150593965840568942644) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 61030076833871) (lf 6124985642184786214924) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 86321931657363) (lf 810742494416699399) (lf 86321931657363) (lf 86321931657363)) (node (lf 11879702701) (lf 9150539907251877609496) (lf 11879702701) (lf 11879702701)) (node (lf 1728595) (lf 1080980466318344250) (lf 1728595) (lf 1728595)) (node (lf 7986667575) (lf 8781650055176219508748) (lf 7986667575) (lf 7986667575))) (node (node (lf 85231410240267290920763402) (lf 864791193341919286) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 8120606745) (lf 9150539909450900865052) (lf 8120606745) (lf 8120606745)) (node (lf 1117012018962530456) (lf 1117009263874359380) (lf 1117012018962530456) (lf 1117012018962530456)) (node (lf 3293473) (lf 8781370837496880168982) (lf 3293473) (lf 3293473)))) (node (node (node (lf 2483134469) (lf 3359079) (lf 999917875270238240) (lf 2483134469)) (node (lf 8338730055520019054755) (lf 1117009264881107028) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 6912794691) (lf 819754092120686644) (lf 6912794691) (lf 6912794691)) (node (lf 108203214782563847118798886) (lf 972865489569316872) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1695883) (lf 864774695634010123) (lf 1071975470382039088) (lf 1695883)) (node (lf 33538124898341) (lf 8855211858086892765208) (lf 33538124898341) (lf 33538124898341)) (node (lf 8707854109071898132620) (lf 7822284278442500816950) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 62129856946257) (lf 7674521151578461880332) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 6641530511650192507012) (lf 1008900880973791243) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3691421747) (lf 7084324429206577840156) (lf 3691421747) (lf 3691421747)) (node (lf 1531287650685190164) (lf 8486421113790339317824) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 1941725) (lf 8781343814799604269076) (lf 1941725) (lf 1941725))) (node (node (lf 10478020867438799912972) (lf 1080963975456096310) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 4362575925) (lf 7084360466799689891884) (lf 4362575925) (lf 4362575925)) (node (lf 1810589) (lf 9150666047623862812768) (lf 1810589) (lf 1810589)) (node (lf 3506479) (lf 8781505945485701529622) (lf 3506479) (lf 3506479)))) (node (node (node (lf 581639) (lf 3482023) (lf 8781541981979301953572) (lf 581639)) (node (lf 1351813) (lf 1035951066443415563) (lf 1351813) (lf 1351813)) (node (lf 4765294601) (lf 98963160514612) (lf 4765294601) (lf 4765294601)) (node (lf 7584161895) (lf 7305766411889671651336) (lf 7584161895) (lf 7584161895))) (node (node (lf 9731940489) (lf 1116976278524854283) (lf 7674737355146901635140) (lf 9731940489)) (node (lf 1062944631225090188) (lf 7822239225953552613400) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14966989007) (lf 954863183674900534) (lf 14966989007) (lf 14966989007)) (node (lf 1085498367919390896) (lf 972865489837752332) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 118209782161559) (lf 864790093561856052) (lf 118209782161559) (lf 118209782161559)) (node (lf 3557072917) (lf 8486313007608072929308) (lf 3557072917) (lf 3557072917)) (node (lf 12618104422856248672278) (lf 1008911876761583680) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3514795) (lf 7674611227969055965204) (lf 3514795) (lf 3514795))) (node (node (lf 6375612447) (lf 7114014731) (lf 6375612447) (lf 6375612447)) (node (lf 105565935550638) (lf 819749697295401004) (lf 105565935550638) (lf 105565935550638)) (node (lf 15101321423) (lf 1071950177655177258) (lf 15101321423) (lf 15101321423)) (node (lf 3309881) (lf 1071975468637208598) (lf 3309881) (lf 3309881))))) (node (node (node (node (lf 286731) (lf 3424585) (lf 8781505947684724785178) (lf 286731)) (node (lf 88521223381137) (lf 1035933476472012864) (lf 88521223381137) (lf 88521223381137)) (node (lf 106115624206496) (lf 7822338316140471222316) (lf 106115624206496) (lf 106115624206496)) (node (lf 1013431976714764496) (lf 5534689829625983565832) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 1155085) (lf 3473789) (lf 8781587019075087368230) (lf 1155085)) (node (lf 11208532105) (lf 131950724382826) (lf 11208532105) (lf 11208532105)) (node (lf 927853687049044106) (lf 8486457135990288580660) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16175177901) (lf 8191291192222633558024) (lf 16175177901) (lf 16175177901))) (node (node (lf 12013723795) (lf 1008892084880637963) (lf 118760812642378) (lf 12013723795)) (node (lf 16040452267) (lf 8486367048604578218008) (lf 16040452267) (lf 16040452267)) (node (lf 132505178595533) (lf 1008911876090232890) (lf 132505178595533) (lf 132505178595533)) (node (lf 958549) (lf 7453340366678639755276) (lf 958549) (lf 958549))) (node (node (lf 119307817394327) (lf 98965375500340) (lf 119307817394327) (lf 119307817394327)) (node (lf 1107989974220161190) (lf 7822284264148849655836) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 123709622509781) (lf 1080976068272013388) (lf 123709622509781) (lf 123709622509781)) (node (lf 3244315) (lf 1071975468502990868) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1335435) (lf 3408215) (lf 7453340377673756033056) (lf 1335435)) (node (lf 2885984291) (lf 1080976068271767563) (lf 2885984291) (lf 2885984291)) (node (lf 5704884293) (lf 8855401020266358947884) (lf 5704884293) (lf 5704884293)) (node (lf 15839543460) (lf 7674521149379438624776) (lf 15839543460) (lf 15839543460))) (node (node (lf 385041) (lf 774702701744422923) (lf 972886382572257322) (lf 385041)) (node (lf 90067113590792198824411146) (lf 8264843990133075312664) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 130305886871749) (lf 1080962874132480052) (lf 130305886871749) (lf 130305886871749)) (node (lf 7449927727) (lf 7231790286609372577804) (lf 7449927727) (lf 7449927727))) (node (node (lf 117108525670547) (lf 819749699509993516) (lf 117108525670547) (lf 117108525670547)) (node (lf 16174686383) (lf 9150548914451132366872) (lf 16174686383) (lf 16174686383)) (node (lf 1745107) (lf 1080981565829988410) (lf 1745107) (lf 1745107)) (node (lf 16577781975) (lf 7010438369321756573716) (lf 16577781975) (lf 16577781975))) (node (node (lf 85772310036618) (lf 963870384875814966) (lf 85772310036618) (lf 85772310036618)) (node (lf 11511308769138041061400) (lf 9150548916650155622428) (lf 11511308769138041061400) (lf 11511308769138041061400)) (node (lf 14832722075) (lf 9150593984532266614870) (lf 14832722075) (lf 14832722075)) (node (lf 3211559) (lf 972868789043773462) (lf 3211559) (lf 3211559)))) (node (node (node (lf 10000343173) (lf 3359083) (lf 8191102056431446442020) (lf 10000343173)) (node (lf 1315079681447600162) (lf 1008923973604081750) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 98531217821735768159698950) (lf 7896026217641687826484) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 127008828350631) (lf 7305658325498614562824) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 927837190414745734) (lf 963853892201398296) (lf 7674737351848366751806) (lf 927837190414745734)) (node (lf 90673421238059478307651620) (lf 7084360455804573614104) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 5436465227) (lf 864791191127326774) (lf 5436465227) (lf 5436465227)) (node (lf 62129856716849) (lf 6272586616372495335436) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 7822230220957683957892) (lf 94565113888779) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12282405043) (lf 8264916049926136627228) (lf 12282405043) (lf 12282405043)) (node (lf 121510599237781) (lf 7896161332227578953792) (lf 121510599237781) (lf 121510599237781)) (node (lf 210014640652382) (lf 7453205263087864905748) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 121506572230797) (lf 105557411708939) (lf 121506572230797) (lf 121506572230797)) (node (lf 4094074909) (lf 8264952087519248678956) (lf 4094074909) (lf 4094074909)) (node (lf 14832804045) (lf 1117024657037197418) (lf 14832804045) (lf 14832804045)) (node (lf 3260721) (lf 972885281718435862) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1630343) (lf 3473779) (lf 1071975469576732708) (lf 1630343)) (node (lf 12148056197) (lf 1080987063388209163) (lf 12148056197) (lf 12148056197)) (node (lf 7047094341) (lf 7822284277342989189172) (lf 7047094341) (lf 7047094341)) (node (lf 59930564976683) (lf 855758702970912776) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 10805715081) (lf 810733703893778460) (lf 972891881875308612) (lf 10805715081)) (node (lf 3288719399) (lf 819738702179123224) (lf 3288719399) (lf 3288719399)) (node (lf 16040714443) (lf 8486466144289054965814) (lf 16040714443) (lf 16040714443)) (node (lf 958563) (lf 6272640659568023879692) (lf 958563) (lf 958563))) (node (node (lf 7896026202252887867526) (lf 918833285130780683) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12148162708) (lf 819740897981153308) (lf 12148162708) (lf 12148162708)) (node (lf 135804653084887) (lf 8855473088855513284672) (lf 135804653084887) (lf 135804653084887)) (node (lf 3293449) (lf 7305703368091958116372) (lf 3293449) (lf 3293449))) (node (node (lf 4228112407) (lf 136347495383047) (lf 4228112407) (lf 4228112407)) (node (lf 12819284142) (lf 918828887084318764) (lf 12819284142) (lf 12819284142)) (node (lf 1843297) (lf 1071965570817966150) (lf 1843297) (lf 1843297)) (node (lf 3506491) (lf 7305631313796454940698) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 548899) (lf 3375437) (lf 972888580521803802) (lf 548899)) (node (lf 123705863938193) (lf 105562445267008) (lf 123705863938193) (lf 123705863938193)) (node (lf 13356277955) (lf 918828889097732140) (lf 13356277955) (lf 13356277955)) (node (lf 1013430876934635680) (lf 7010429355525432049672) (lf 1013430876934635680) (lf 1013430876934635680))) (node (node (lf 81000833945388945089052676) (lf 3383707) (lf 7305703380186586021930) (lf 81000833945388945089052676)) (node (lf 11812520100) (lf 1117024657037197319) (lf 11812520100) (lf 11812520100)) (node (lf 44535388921869) (lf 8265105214304626065460) (lf 44535388921869) (lf 44535388921869)) (node (lf 1957999) (lf 118756383457288) (lf 1957999) (lf 1957999))) (node (node (lf 1220629) (lf 1035913685531148316) (lf 999913473465630800) (lf 1220629)) (node (lf 1450033) (lf 7822338305145354944536) (lf 1450033) (lf 1450033)) (node (lf 132505178579089) (lf 1116998268757737530) (lf 132505178579089) (lf 132505178579089)) (node (lf 8121147495) (lf 972885281047347212) (lf 8121147495) (lf 8121147495))) (node (node (lf 119307280490633) (lf 1116991672695062580) (lf 119307280490633) (lf 119307280490633)) (node (lf 4362526773) (lf 8855301932278463594524) (lf 4362526773) (lf 4362526773)) (node (lf 123709622509721) (lf 8855401042256591503444) (lf 123709622509721) (lf 123709622509721)) (node (lf 3440925) (lf 8781343815899115896854) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1597603) (lf 3318163) (lf 7305793446681575456800) (lf 1597603)) (node (lf 11476967587) (lf 1117004867103031372) (lf 11476967587) (lf 11476967587)) (node (lf 13758931139) (lf 8855446056262632734764) (lf 13758931139) (lf 13758931139)) (node (lf 1892455) (lf 8781325793804024987656) (lf 1892455) (lf 1892455))) (node (node (lf 647199) (lf 810731505138958360) (lf 909820590197129258) (lf 647199)) (node (lf 783720904639398026) (lf 6641602569237720039448) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 130306155323589) (lf 954863182198292534) (lf 130306155323589) (lf 130306155323589)) (node (lf 131957436235982) (lf 972858892767887372) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 117108525703317) (lf 864785690750451723) (lf 117108525703317) (lf 117108525703317)) (node (lf 132504104607917) (lf 9150593950447406153752) (lf 132504104607917) (lf 132504104607917)) (node (lf 14430134467) (lf 1080987063388209210) (lf 14430134467) (lf 14430134467)) (node (lf 2039929) (lf 972859992816402452) (lf 2039929) (lf 2039929))) (node (node (lf 15944730714125) (lf 1008906381418037302) (lf 15944730714125) (lf 15944730714125)) (node (lf 11584834534455804051482) (lf 9150593952646429409308) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 122060556353738) (lf 1080981565830152278) (lf 122060556353738) (lf 122060556353738)) (node (lf 3326247) (lf 7010528442413815775254) (lf 3326247) (lf 3326247)))) (node (node (node (lf 11074117765) (lf 3506539) (lf 8781415881189735350308) (lf 11074117765)) (node (lf 12148056227) (lf 117654858416139) (lf 12148056227) (lf 12148056227)) (node (lf 127008023109831) (lf 8855256909476329340980) (lf 127008023109831) (lf 127008023109831)) (node (lf 135805189808295) (lf 8781397851398063046664) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 3288473613) (lf 1035911484024225803) (lf 972888582937722942) (lf 3288473613)) (node (lf 97318390292645) (lf 8264952076524132401176) (lf 97318390292645) (lf 97318390292645)) (node (lf 5302214727) (lf 8265060179407863906358) (lf 5302214727) (lf 5302214727)) (node (lf 13577312605488510992432) (lf 7674539165976971395084) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 47832447000599) (lf 1116987274648551468) (lf 47832447000599) (lf 47832447000599)) (node (lf 12282388627) (lf 9150359765465805717532) (lf 12282388627) (lf 12282388627)) (node (lf 990910679573217428) (lf 8855392024062220468288) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 3162371) (lf 7231862348601457147924) (lf 3162371) (lf 3162371))) (node (node (lf 720662262378037388) (lf 116553870163979) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 35738356244527) (lf 9150395803058917769260) (lf 35738356244527) (lf 35738356244527)) (node (lf 53332690001999) (lf 855760902866583564) (lf 53332690001999) (lf 53332690001999)) (node (lf 3424565) (lf 8191246163922941165590) (lf 3424565) (lf 3424565)))) (node (node (node (lf 10268778629) (lf 3408249) (lf 8781415882289246978086) (lf 10268778629)) (node (lf 10847144907794593103878) (lf 1117015860944044043) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1477237857751449668) (lf 864790091615698996) (lf 1477237857751449668) (lf 1477237857751449668)) (node (lf 13355938164705535279146) (lf 7674728314962298044424) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 14027071633) (lf 819740897712504843) (lf 8781560015069509140550) (lf 14027071633)) (node (lf 4228243499) (lf 918817891968040984) (lf 4228243499) (lf 4228243499)) (node (lf 1712209) (lf 8486511180285328752694) (lf 1712209) (lf 1712209)) (node (lf 974899) (lf 6494019602851450667020) (lf 974899) (lf 974899))) (node (node (lf 1677910037) (lf 954862086377865268) (lf 1677910037) (lf 1677910037)) (node (lf 4228309043) (lf 8264961085922410414108) (lf 4228309043) (lf 4228309043)) (node (lf 122609976631495) (lf 9150666030031676768320) (lf 122609976631495) (lf 122609976631495)) (node (lf 3211535) (lf 7305793440084505690132) (lf 3211535) (lf 3211535))) (node (node (lf 53330676293663) (lf 918839882200645643) (lf 53330676293663) (lf 53330676293663)) (node (lf 4362592305) (lf 1035922479140782124) (lf 4362592305) (lf 4362592305)) (node (lf 1585320401457250336) (lf 1071971068376105040) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3277119) (lf 8781370839695903424538) (lf 3277119) (lf 3277119))))) (node (node (node (node (lf 1204357) (lf 3490125) (lf 1071975468905644058) (lf 1204357)) (node (lf 123708011454609) (lf 1116998269764829248) (lf 123708011454609) (lf 123708011454609)) (node (lf 13624729795) (lf 8265096202707324796972) (lf 13624729795) (lf 13624729795)) (node (lf 1892579) (lf 972858892499451912) (lf 1892579) (lf 1892579))) (node (node (lf 112711552835717) (lf 3506559) (lf 7305766430581369323562) (lf 112711552835717)) (node (lf 11812503688) (lf 6346382606463792283672) (lf 11812503688) (lf 11812503688)) (node (lf 12249124497688531386436) (lf 9150548929844295155764) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 62129856897103) (lf 5534689831825006821388) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 46731190542357) (lf 1080949681804935196) (lf 46731190542357) (lf 46731190542357)) (node (lf 11215908654132681342992) (lf 9150503878454858579992) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1080978823360118928) (lf 1080976068271767610) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 974935) (lf 8781541968785162420236) (lf 974935) (lf 974935))) (node (node (lf 972861642219094152) (lf 100064886734902) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 8120705079) (lf 9150503880653881835548) (lf 8120705079) (lf 8120705079)) (node (lf 136903762026649) (lf 9150593983432754987092) (lf 136903762026649) (lf 136903762026649)) (node (lf 3178785) (lf 7305631311597431685142) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1409359877) (lf 3473761) (lf 891800694129475616) (lf 1409359877)) (node (lf 12013854883) (lf 1035944469373550603) (lf 12013854883) (lf 12013854883)) (node (lf 13758931077) (lf 9150620983040286703660) (lf 13758931077) (lf 13758931077)) (node (lf 61029942616103) (lf 7010483398720960593928) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1187975) (lf 83571943882776) (lf 8781505959779352690736) (lf 1187975)) (node (lf 1417261) (lf 7527046284777389129752) (lf 1417261) (lf 1417261)) (node (lf 130305886822541) (lf 100062672142390) (lf 130305886822541) (lf 130305886822541)) (node (lf 1080995317645164718) (lf 6272568601973985820684) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 99516339626117) (lf 918828891312324652) (lf 99516339626117) (lf 99516339626117)) (node (lf 16174686353) (lf 9150666008041444212760) (lf 16174686353) (lf 16174686353)) (node (lf 1744981) (lf 131948912394298) (lf 1744981) (lf 1744981)) (node (lf 16712122584) (lf 7305604288900155785236) (lf 16712122584) (lf 16712122584))) (node (node (lf 10477894764999764770828) (lf 100062672109579) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 4362575931) (lf 1116978477548781596) (lf 4362575931) (lf 4362575931)) (node (lf 122059885199514) (lf 8855473106447699329120) (lf 122059885199514) (lf 122059885199514)) (node (lf 3391789) (lf 7674701301061115166742) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13221798021) (lf 3375473) (lf 7674701308757696561188) (lf 13221798021)) (node (lf 12148121765) (lf 1117010364392734806) (lf 12148121765) (lf 12148121765)) (node (lf 1035945575865442438) (lf 954862082686664756) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1108012517094375590) (lf 7010555456314998652936) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 5435957257) (lf 1080947482513244184) (lf 8781587032269226901566) (lf 5435957257)) (node (lf 130303739076749) (lf 9150395792063801491480) (lf 130303739076749) (lf 130303739076749)) (node (lf 7449731143) (lf 9150503894947532996662) (lf 7449731143) (lf 7449731143)) (node (lf 132507191877809) (lf 7010483400919983849484) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 84023517546408279848181766) (lf 819754091852234763) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 3557187621) (lf 7527082315773431414812) (lf 3557187621) (lf 3557187621)) (node (lf 1761367) (lf 963875880487796800) (lf 1761367) (lf 1761367)) (node (lf 3293443) (lf 7674593213570546450452) (lf 3293443) (lf 3293443))) (node (node (lf 990879889489035404) (lf 123154631229498) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 4228341815) (lf 7822239236948668891180) (lf 4228341815) (lf 4228341815)) (node (lf 6376054863) (lf 855768599447978010) (lf 6376054863) (lf 6376054863)) (node (lf 3178809) (lf 8191291199919214952470) (lf 3178809) (lf 3178809)))) (node (node (node (lf 106507) (lf 3506553) (lf 855775195645329446) (lf 106507)) (node (lf 15503515811) (lf 1080990363466727526) (lf 15503515811) (lf 15503515811)) (node (lf 1477237857751449608) (lf 7896125296833490157620) (lf 1477237857751449608) (lf 1477237857751449608)) (node (lf 7584194667) (lf 7453376393276635529224) (lf 7584194667) (lf 7584194667))) (node (node (lf 1543675923) (lf 864776894657298443) (lf 8781587036667273412678) (lf 1543675923)) (node (lf 7449600047) (lf 1035911484024504344) (lf 7449600047) (lf 7449600047)) (node (lf 6510223437) (lf 1035927976967716918) (lf 6510223437) (lf 6510223437)) (node (lf 2023651) (lf 972870987395973132) (lf 2023651) (lf 2023651))) (node (node (lf 18143619751945) (lf 1008905281637974068) (lf 18143619751945) (lf 18143619751945)) (node (lf 34638307581975) (lf 9150404801462079504412) (lf 34638307581975) (lf 34638307581975)) (node (lf 135804653068439) (lf 8855401037858544992332) (lf 135804653068439) (lf 135804653068439)) (node (lf 3326223) (lf 972886381095862292) (lf 3326223) (lf 3326223))) (node (node (lf 53328528744465) (lf 954868683447631936) (lf 53328528744465) (lf 53328528744465)) (node (lf 4362575905) (lf 7527136367765052981292) (lf 4362575905) (lf 4362575905)) (node (lf 123710025212065) (lf 5903588682303826657288) (lf 123710025212065) (lf 123710025212065)) (node (lf 3522881) (lf 7305676349792728727578) (lf 3522881) (lf 3522881)))))) (node (node (node (node (node (lf 155653) (lf 3293511) (lf 7453340374375221149722) (lf 155653)) (node (lf 87046201075363972919820312) (lf 1008911878707740736) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 106115624206496) (lf 864785693569187884) (lf 106115624206496) (lf 106115624206496)) (node (lf 123709890961569) (lf 7674476113383164837896) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 1269899) (lf 3391869) (lf 8781559997477323096102) (lf 1269899)) (node (lf 127005875364007) (lf 1117019159478976523) (lf 127005875364007) (lf 127005875364007)) (node (lf 13893214411) (lf 9150503893848021368884) (lf 13893214411) (lf 13893214411)) (node (lf 7315497005) (lf 8781541966586139164680) (lf 7315497005) (lf 7315497005))) (node (node (lf 12013707411) (lf 954848892238331932) (lf 8781650087062056714310) (lf 12013707411)) (node (lf 16040468655) (lf 7822284261949826400280) (lf 16040468655) (lf 16040468655)) (node (lf 7583965201) (lf 9150666024534118629430) (lf 7583965201) (lf 7583965201)) (node (lf 1728691) (lf 792710507210866700) (lf 1728691) (lf 1728691))) (node (node (lf 84122774184073) (lf 98963160465415) (lf 84122774184073) (lf 84122774184073)) (node (lf 135802505322663) (lf 1080949679992553500) (lf 135802505322663) (lf 135802505322663)) (node (lf 9076770979996205891734) (lf 9150593979034708475980) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3277079) (lf 8781587009179482718228) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1335431) (lf 3490133) (lf 7453250305681208459296) (lf 1335431)) (node (lf 1008911880453030032) (lf 1035940071326973963) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 8338874188302428700867) (lf 8265105209906579554348) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15906660517) (lf 7231799291609604079624) (lf 15906660517) (lf 15906660517))) (node (node (lf 7527046286980976582794) (lf 702645113813434392) (lf 855777394668585002) (lf 7527046286980976582794)) (node (lf 58827831877675) (lf 7526974227183351070744) (lf 58827831877675) (lf 58827831877675)) (node (lf 114912724082885) (lf 1035926877456089140) (lf 114912724082885) (lf 114912724082885)) (node (lf 61030076833839) (lf 6272559594774731063308) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 99516071190675) (lf 810742494416699403) (lf 99516071190675) (lf 99516071190675)) (node (lf 106114751783085) (lf 8265105198911463276568) (lf 106114751783085) (lf 106114751783085)) (node (lf 5839167571) (lf 1117009263874179130) (lf 5839167571) (lf 5839167571)) (node (lf 16712130791) (lf 5682272796012252938260) (lf 16712130791) (lf 16712130791))) (node (node (lf 10404098780955983101962) (lf 918834388870463542) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 8120705049) (lf 8265105201110486532124) (lf 8120705049) (lf 8120705049)) (node (lf 1117015867454570648) (lf 9150666041026793046100) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 3195173) (lf 8191093041535610290198) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4630618117) (lf 3424615) (lf 118757994070048) (lf 4630618117)) (node (lf 1351717) (lf 1117009263874179083) (lf 1351717) (lf 1351717)) (node (lf 5839118407) (lf 7084369478396991160372) (lf 5839118407) (lf 5839118407)) (node (lf 108203214782563847118569510) (lf 720650714149552136) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 1433735) (lf 864774700667502616) (lf 7305793463174249873470) (lf 1433735)) (node (lf 24741897609229) (lf 9150359763266782461976) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707854107422429315212) (lf 7896071254737473241142) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129856946225) (lf 972859992279531532) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 7822122132367603810436) (lf 1008900883859898412) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 3959857203) (lf 7527046286976412385308) (lf 3959857203) (lf 3959857203)) (node (lf 119311307530389) (lf 918839884214009920) (lf 119311307530389) (lf 119311307530389)) (node (lf 1933532) (lf 6272613642368306118676) (lf 1933532) (lf 1933532))) (node (node (lf 88521223397525) (lf 1116992772206690358) (lf 88521223397525) (lf 88521223397525)) (node (lf 4362575917) (lf 7527082324569524437036) (lf 4362575917) (lf 4362575917)) (node (lf 15101305045) (lf 1080990361923174502) (lf 15101305045) (lf 15101305045)) (node (lf 3178801) (lf 7305793441184017317910) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1122439) (lf 3506545) (lf 972891879727824932) (lf 1122439)) (node (lf 99517413499013) (lf 123152416636939) (lf 99517413499013) (lf 99517413499013)) (node (lf 7047094343) (lf 1080962874132086836) (lf 7047094343) (lf 7047094343)) (node (lf 8121032807) (lf 7453340364479616499720) (lf 8121032807) (lf 8121032807))) (node (node (lf 10805715085) (lf 1116976279800709144) (lf 972886384317087812) (lf 10805715085)) (node (lf 1062946280693858444) (lf 7896026202248525037592) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 16040730831) (lf 8855392018564662329398) (lf 16040730831) (lf 16040730831)) (node (lf 132507124760752) (lf 7305649320498383061004) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 118209782145171) (lf 864790088797028363) (lf 118209782145171) (lf 118209782145171)) (node (lf 93091568025196665124454420) (lf 810733701947621404) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 12618104419007622332438) (lf 8855446067257749012544) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3178761) (lf 972870987932844052) (lf 3178761) (lf 3178761))) (node (node (lf 2080595991) (lf 9329000506) (lf 2080595991) (lf 2080595991)) (node (lf 12886466742) (lf 8855256905078282829868) (lf 12886466742) (lf 12886466742)) (node (lf 123710025162959) (lf 909831586185822270) (lf 123710025162959) (lf 123710025162959)) (node (lf 3359035) (lf 1071939182069088278) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 548875) (lf 3457353) (lf 972885281986871322) (lf 548875)) (node (lf 106113677893785) (lf 1035933474257109003) (lf 106113677893785) (lf 106113677893785)) (node (lf 12953452704) (lf 7896125292435443646508) (lf 12953452704) (lf 12953452704)) (node (lf 1013431976714764448) (lf 5903624711100845686792) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 42333143932933) (lf 3506557) (lf 999917875672891430) (lf 42333143932933)) (node (lf 11879637129) (lf 136348502524010) (lf 11879637129) (lf 11879637129)) (node (lf 1679437) (lf 954862084163272756) (lf 1679437) (lf 1679437)) (node (lf 1941709) (lf 936823496263729160) (lf 1941709) (lf 1941709))) (node (node (lf 14161207443) (lf 1008892087766876188) (lf 999917878491463760) (lf 14161207443)) (node (lf 12819226791) (lf 864774698452910104) (lf 12819226791) (lf 12819226791)) (node (lf 132506252353743) (lf 1035933474257109050) (lf 132506252353743) (lf 132506252353743)) (node (lf 958517) (lf 7674701295563557027852) (lf 958517) (lf 958517))) (node (node (lf 119307280507017) (lf 1080962875676033076) (lf 119307280507017) (lf 119307280507017)) (node (lf 1107989974220161174) (lf 8265006121918684200988) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 136903762043093) (lf 1117004865827848268) (lf 136903762043093) (lf 136903762043093)) (node (lf 3277083) (lf 1071938082557460500) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1597579) (lf 3424599) (lf 7674701306558673305632) (lf 1597579)) (node (lf 2886000675) (lf 1080976070084001868) (lf 2886000675) (lf 2886000675)) (node (lf 5167947781) (lf 9150548925446248644652) (lf 5167947781) (lf 5167947781)) (node (lf 15168209060) (lf 972859992011096072) (lf 15168209060) (lf 15168209060))) (node (node (lf 647185) (lf 774702708119928856) (lf 8191246174918057443370) (lf 647185)) (node (lf 90068884478223274941366282) (lf 8486204919017992585240) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 112713566560397) (lf 1116991671688314932) (lf 112713566560397) (lf 112713566560397)) (node (lf 110620845065368920025317422) (lf 7305577262904345001996) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 117110136283283) (lf 94561892663307) (lf 117110136283283) (lf 117110136283283)) (node (lf 132504104607919) (lf 8486511163792654336024) (lf 132504104607919) (lf 132504104607919)) (node (lf 14295916739) (lf 1117010363385823290) (lf 14295916739) (lf 14295916739)) (node (lf 16577781943) (lf 7231799298206673846292) (lf 16577781943) (lf 16577781943))) (node (node (lf 1286173) (lf 963870385144250422) (lf 1286173) (lf 1286173)) (node (lf 1405189058732671000) (lf 8486511165991677591580) (lf 1405189058732671000) (lf 1405189058732671000)) (node (lf 14967005339) (lf 1035945569153761366) (lf 14967005339) (lf 14967005339)) (node (lf 3227943) (lf 8191102048734865047574) (lf 3227943) (lf 3227943)))) (node (node (node (lf 11074084997) (lf 3391851) (lf 7305676355290286866468) (lf 11074084997)) (node (lf 1315075282931302404) (lf 1035945568885194759) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 118211393151171) (lf 8264961099116549947444) (lf 118211393151171) (lf 118211393151171)) (node (lf 135805726941383) (lf 7453232278088559411208) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1187857) (lf 1008889888475185176) (lf 972886383914434622) (lf 1187857)) (node (lf 90673421238059478307651596) (lf 7527082313574408159256) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5436465223) (lf 8855301946572114755638) (lf 5436465223) (lf 5436465223)) (node (lf 62129722695761) (lf 7010456379322219577356) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 7822230220957885309060) (lf 94567328989228) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12148170915) (lf 8486276978811053899804) (lf 12148170915) (lf 12148170915)) (node (lf 119311307415701) (lf 8265096213702441074752) (lf 119311307415701) (lf 119311307415701)) (node (lf 210014640652350) (lf 7674566191972782178324) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 88521223348365) (lf 105562444922938) (lf 88521223348365) (lf 88521223348365)) (node (lf 4094009373) (lf 8486313016404165951532) (lf 4094009373) (lf 4094009373)) (node (lf 14832803997) (lf 666609718516678668) (lf 14832803997) (lf 14832803997)) (node (lf 3309873) (lf 882787997316579350) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1122313) (lf 3506547) (lf 1071946878650482724) (lf 1122313)) (node (lf 1368103) (lf 1080987065200279648) (lf 1368103) (lf 1368103)) (node (lf 5436383241) (lf 7896071253637961613364) (lf 5436383241) (lf 5436383241)) (node (lf 61030076604459) (lf 8781505937789120135176) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 11879456905) (lf 810733698323546123) (lf 936856481612562500) (lf 11879456905)) (node (lf 4228259887) (lf 8855256894083166552088) (lf 4228259887) (lf 4228259887)) (node (lf 14966972615) (lf 963870382929657910) (lf 14966972615) (lf 14966972615)) (node (lf 958547) (lf 7010510422517748121612) (lf 958547) (lf 958547))) (node (node (lf 963870386017198214) (lf 918833289358835764) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 99517749035156) (lf 7084369465202851627036) (lf 99517749035156) (lf 99517749035156)) (node (lf 122610110881943) (lf 9150620994035402981440) (lf 122610110881943) (lf 122610110881943)) (node (lf 3178765) (lf 7674638249566820237332) (lf 3178765) (lf 3178765))) (node (node (lf 6375596055) (lf 136348502523962) (lf 6375596055) (lf 6375596055)) (node (lf 1581121) (lf 954857684640153644) (lf 1581121) (lf 1581121)) (node (lf 53332689952801) (lf 118761215402064) (lf 53332689952801) (lf 53332689952801)) (node (lf 3522875) (lf 7453205266386399789082) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391821) (lf 972891879056736282) (lf 77978150488493595035746308)) (node (lf 123708011454621) (lf 1080969471201902603) (lf 123708011454621) (lf 123708011454621)) (node (lf 13624713411) (lf 8855355984270085161004) (lf 13624713411) (lf 13624713411)) (node (lf 1859683) (lf 7231790284410349322248) (lf 1859683) (lf 1859683))) (node (node (lf 95118293082253) (lf 3408255) (lf 972874287944171562) (lf 95118293082253)) (node (lf 96768164659336) (lf 1117024658043895920) (lf 96768164659336) (lf 96768164659336)) (node (lf 42336231399437) (lf 8486466143189543338036) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129856929895) (lf 1071975467697684488) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 46731190509587) (lf 85769020735499) (lf 1071971067906293840) (lf 46731190509587)) (node (lf 62125695688749) (lf 7896125281440327368728) (lf 62125695688749) (lf 62125695688749)) (node (lf 132506252353681) (lf 1008918473160097850) (lf 132506252353681) (lf 132506252353681)) (node (lf 8121147479) (lf 972886380558991372) (lf 8121147479) (lf 8121147479))) (node (node (lf 119307817394313) (lf 1116991671687872523) (lf 119307817394313) (lf 119307817394313)) (node (lf 3691421721) (lf 9150449837458353291292) (lf 3691421721) (lf 3691421721)) (node (lf 136903762043033) (lf 9150548947436481200212) (lf 136903762043033) (lf 136903762043033)) (node (lf 3473693) (lf 6272613643467817746454) (lf 3473693) (lf 3473693)))) (node (node (node (lf 7158066364012550996100) (lf 3375457) (lf 7674737335355692335136) (lf 7158066364012550996100)) (node (lf 12013838499) (lf 963886877818667092) (lf 12013838499) (lf 12013838499)) (node (lf 14295802051) (lf 9150593961442522431532) (lf 14295802051) (lf 14295802051)) (node (lf 61029942616163) (lf 5903651732698609958920) (lf 61029942616163) (lf 61029942616163))) (node (node (lf 647215) (lf 819738704125280280) (lf 118758665158698) (lf 647215)) (node (lf 95669055742090) (lf 6715389545532692463640) (lf 95669055742090) (lf 95669055742090)) (node (lf 114912724033677) (lf 963870381587251254) (lf 114912724033677) (lf 114912724033677)) (node (lf 131957436235950) (lf 8191020978444014092300) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 99516071190661) (lf 864785695783780396) (lf 99516071190661) (lf 99516071190661)) (node (lf 132503030833297) (lf 8855473066865280729112) (lf 132503030833297) (lf 132503030833297)) (node (lf 14430134419) (lf 1117015860944044090) (lf 14430134419) (lf 14430134419)) (node (lf 1693419988264583272) (lf 675621314945531924) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 18143888187405) (lf 1035927978913873974) (lf 18143888187405) (lf 18143888187405)) (node (lf 11584834534455803985946) (lf 8855473069064303984668) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 122060556353690) (lf 1117010363385987158) (lf 122060556353690) (lf 122060556353690)) (node (lf 3195179) (lf 7305676347593705472022) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13221601413) (lf 3539307) (lf 972874287541518372) (lf 13221601413)) (node (lf 1351843) (lf 117657073172566) (lf 1351843) (lf 1351843)) (node (lf 963883583311200390) (lf 9150404814656219037748) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1108016365720846534) (lf 7010528434717234380808) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 5435957261) (lf 1035911486507892760) (lf 909831585313407038) (lf 5435957261)) (node (lf 130303739125901) (lf 8486313005409049673752) (lf 130303739125901) (lf 130303739125901)) (node (lf 6375989323) (lf 8486421108292781178934) (lf 6375989323) (lf 6375989323)) (node (lf 13577312605488510795824) (lf 972862191302819852) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 84022336846697872777953286) (lf 1116987273641295883) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 819754100241744018) (lf 6715425576528734748700) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 972894631594852500) (lf 9150539929242110165056) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3187075) (lf 7674584206371291693076) (lf 3187075) (lf 3187075))) (node (node (lf 990879889489084564) (lf 116557561364538) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 4362592315) (lf 819749694074175532) (lf 4362592315) (lf 4362592315)) (node (lf 6510338135) (lf 891789699885613068) (lf 6510338135) (lf 6510338135)) (node (lf 3473717) (lf 891795196571336726) (lf 3473717) (lf 3473717)))) (node (node (node (lf 10268844169) (lf 3424633) (lf 7305766428382346068006) (lf 10268844169)) (node (lf 10847144912193109417990) (lf 1117015862219309152) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1477224662940811272) (lf 8855301945472603127860) (lf 1477224662940811272) (lf 1477224662940811272)) (node (lf 13355929156955920744490) (lf 972885280778911752) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 14027202705) (lf 819740903416971292) (lf 972891882009526342) (lf 14027202705)) (node (lf 7449468971) (lf 954846689523875864) (lf 7449468971) (lf 7449468971)) (node (lf 6510223439) (lf 1008906379203444790) (lf 6510223439) (lf 6510223439)) (node (lf 811091) (lf 7010528436916257636364) (lf 811091) (lf 811091))) (node (node (lf 18143619768329) (lf 963869285364187188) (lf 18143619768329) (lf 18143619768329)) (node (lf 4228309031) (lf 8486322014807327686684) (lf 4228309031) (lf 4228309031)) (node (lf 118211661586583) (lf 954875278302806092) (lf 118211661586583) (lf 118211661586583)) (node (lf 3244303) (lf 7453367392674450538516) (lf 3244303) (lf 3244303))) (node (node (lf 35736342732825) (lf 918839886428602432) (lf 35736342732825) (lf 35736342732825)) (node (lf 4362592289) (lf 94565114003500) (lf 4362592289) (lf 4362592289)) (node (lf 1585320401457250336) (lf 130849736343656) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3309887) (lf 7010510430214329516058) (lf 3309887) (lf 3309887))))) (node (node (node (node (lf 1335429) (lf 3375445) (lf 8781650062872800903194) (lf 1335429)) (node (lf 864779649611399312) (lf 1116998268757737483) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 14161600707) (lf 8486457131592242069548) (lf 14161600707) (lf 14161600707)) (node (lf 1859779) (lf 666607518621007880) (lf 1859779) (lf 1859779))) (node (node (lf 112711552966797) (lf 3539327) (lf 7453340383171314171946) (lf 112711552966797)) (node (lf 1400875) (lf 6641530511643681980440) (lf 1400875) (lf 1400875)) (node (lf 12248998395249496195084) (lf 8486511179185817124916) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 62129856897071) (lf 5682263784414951669772) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 46732801155093) (lf 1116978478555529244) (lf 46732801155093) (lf 46732801155093)) (node (lf 11216124826914795126800) (lf 7896161310237346398232) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 8855446076609906966672) (lf 1117004865827602490) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 974903) (lf 972891878117212172) (lf 974903) (lf 974903))) (node (node (lf 972865490711134344) (lf 864791188308672519) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 8120623129) (lf 8265096193911231774748) (lf 8120623129) (lf 8120623129)) (node (lf 136904298930329) (lf 8855473099850629562452) (lf 136904298930329) (lf 136904298930329)) (node (lf 3211553) (lf 7674566193072293806102) (lf 3211553) (lf 3211553)))) (node (node (node (lf 2483101701) (lf 3490145) (lf 8781541979780278698016) (lf 2483101701)) (node (lf 15235080355) (lf 116555346771979) (lf 15235080355) (lf 15235080355)) (node (lf 14295801989) (lf 1080958476085968940) (lf 14295801989) (lf 14295801989)) (node (lf 57731273252903) (lf 7231844327605877866504) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1433745) (lf 83566776221707) (lf 891809490222497840) (lf 1433745)) (node (lf 26941055131685) (lf 7822194189957278826520) (lf 26941055131685) (lf 26941055131685)) (node (lf 8707854109071898132676) (lf 1080963973643714614) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 131407076245678) (lf 7231799293808627335180) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 117108525670533) (lf 954857688331354156) (lf 117108525670533) (lf 117108525670533)) (node (lf 132504104607889) (lf 6641602571436743295004) (lf 132504104607889) (lf 132504104607889)) (node (lf 1531287650685304900) (lf 136347495776314) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 2040024) (lf 7453178241490100633620) (lf 2040024) (lf 2040024))) (node (node (lf 10478020867438799962132) (lf 100064887128118) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 4094124085) (lf 9150666010240467468316) (lf 4094124085) (lf 4094124085)) (node (lf 1843421) (lf 9150621011627589025888) (lf 1843421) (lf 1843421)) (node (lf 3457325) (lf 972881983183503382) (lf 3457325) (lf 3457325)))) (node (node (node (lf 73735) (lf 3408241) (lf 8781505953182282924068) (lf 73735)) (node (lf 1417381) (lf 1117010364661170262) (lf 1417381) (lf 1417381)) (node (lf 8486466157489704943750) (lf 963869282075623476) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1108016365720617126) (lf 7305703361494888349704) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 3288604689) (lf 1080947480969019403) (lf 118760007335998) (lf 3288604689)) (node (lf 792728653582860428) (lf 819738698957897752) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 7449862223) (lf 7896161326730020814902) (lf 7449862223) (lf 7449862223)) (node (lf 132507057660081) (lf 7305631306099873546252) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 84023517546408279781031942) (lf 819754097556504628) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 3557187605) (lf 7822230220953321111580) (lf 3557187605) (lf 3557187605)) (node (lf 47834326425623) (lf 8855401031261475225664) (lf 47834326425623) (lf 47834326425623)) (node (lf 3318163) (lf 7010528441314304147476) (lf 3318163) (lf 3318163))) (node (node (lf 2214846491) (lf 126452897726522) (lf 2214846491) (lf 2214846491)) (node (lf 4228309023) (lf 7896026213243641315372) (lf 4228309023) (lf 4228309023)) (node (lf 6376054815) (lf 936836691275677728) (lf 6376054815) (lf 6376054815)) (node (lf 3211577) (lf 936831192845123606) (lf 3211577) (lf 3211577)))) (node (node (node (lf 221195) (lf 3539321) (lf 8781505954281794551846) (lf 221195)) (node (lf 12282355879) (lf 1080990361923141643) (lf 12282355879) (lf 12282355879)) (node (lf 1477237857751433224) (lf 8265060178308352278580) (lf 1477237857751433224) (lf 1477237857751433224)) (node (lf 7315742797) (lf 7674737322161552801800) (lf 7315742797) (lf 7315742797))) (node (node (lf 1812127763) (lf 864776899690758172) (lf 999917877820375110) (lf 1812127763)) (node (lf 91277957943850287122169894) (lf 83569997725720) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 7583965261) (lf 8855473083357955145782) (lf 7583965261) (lf 7583965261)) (node (lf 2023635) (lf 8191120057635816423436) (lf 2023635) (lf 2023635))) (node (node (lf 2214797333) (lf 1008905281906409524) (lf 2214797333) (lf 2214797333)) (node (lf 105015642841255) (lf 864776894657544220) (lf 105015642841255) (lf 105015642841255)) (node (lf 135804116066455) (lf 9150548943038434689100) (lf 135804116066455) (lf 135804116066455)) (node (lf 3227925) (lf 891794097059708948) (lf 3227925) (lf 3227925))) (node (node (lf 53330676293657) (lf 963875882433953856) (lf 53330676293657) (lf 53330676293657)) (node (lf 35738221944865) (lf 7822284272944942678060) (lf 35738221944865) (lf 35738221944865)) (node (lf 123710025179345) (lf 7010393326728413020168) (lf 123710025179345) (lf 123710025179345)) (node (lf 3547567) (lf 7674611231267590848538) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 286725) (lf 3342663) (lf 972881983451938842) (lf 286725)) (node (lf 87046201075363972919787536) (lf 1008911876090232843) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 12953567408) (lf 8855301941074556616748) (lf 12953567408) (lf 12953567408)) (node (lf 123709890896033) (lf 972854494452875272) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 1400971) (lf 3416479) (lf 8191291208715307974694) (lf 1400971)) (node (lf 8486322024707295297670) (lf 1117019160754192486) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13758980291) (lf 7896161325630509187124) (lf 13758980291) (lf 13758980291)) (node (lf 1974509) (lf 7674755336560062316552) (lf 1974509) (lf 1974509))) (node (node (lf 14161191059) (lf 963856091224653852) (lf 1071965570348154950) (lf 14161191059)) (node (lf 11745452199) (lf 7896071238244798824472) (lf 11745452199) (lf 11745452199)) (node (lf 62128917192721) (lf 954868679756480570) (lf 62128917192721) (lf 62128917192721)) (node (lf 135255098540210) (lf 8781442889593360089100) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 119307280507029) (lf 98965107064884) (lf 119307280507029) (lf 119307280507029)) (node (lf 135801968320663) (lf 1116978477548388380) (lf 135801968320663) (lf 135801968320663)) (node (lf 9076798002144061472918) (lf 8855473095452583051340) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3293463) (lf 999917874464931860) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1597575) (lf 3539285) (lf 7305703374689027883040) (lf 1597575)) (node (lf 1335331) (lf 112157300195339) (lf 1335331) (lf 1335331)) (node (lf 1613893) (lf 8486466138791496826924) (lf 1613893) (lf 1613893)) (node (lf 15906414757) (lf 7305586267904576503816) (lf 15906414757) (lf 15906414757))) (node (node (lf 7527046286980775231620) (lf 702645114081869848) (lf 8781505956480817807402) (lf 7527046286980775231620)) (node (lf 58827831894059) (lf 7822122132363240767512) (lf 58827831894059) (lf 58827831894059)) (node (lf 121510062301387) (lf 8855473082258443518004) (lf 121510062301387) (lf 121510062301387)) (node (lf 7449960527) (lf 6493920523659648335884) (lf 7449960527) (lf 7449960527))) (node (node (lf 117108257235091) (lf 810742500255236140) (lf 117108257235091) (lf 117108257235091)) (node (lf 132503030849709) (lf 8486466127796380549144) (lf 132503030849709) (lf 132503030849709)) (node (lf 5704933395) (lf 1008923970718318650) (lf 5704933395) (lf 5704933395)) (node (lf 16712130775) (lf 5903633724897170210836) (lf 16712130775) (lf 16712130775))) (node (node (lf 10404224882845061103626) (lf 954863185621057590) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 1405158271735988248) (lf 8486466129995403804700) (lf 1405158271735988248) (lf 1405158271735988248)) (node (lf 1117015867454554264) (lf 8486511197877514797142) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3309861) (lf 7010510428015306260502) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4630683653) (lf 3457383) (lf 1071975469308297248) (lf 4630683653)) (node (lf 29140078338083) (lf 1117009265149542484) (lf 29140078338083) (lf 29140078338083)) (node (lf 6912860231) (lf 7527091336166825705524) (lf 6912860231) (lf 6912860231)) (node (lf 131407143526599) (lf 6272640657369000624136) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1695879) (lf 954846692946640920) (lf 7674728344649111994430) (lf 1695879)) (node (lf 26941055082509) (lf 6715425574329711493144) (lf 26941055082509) (lf 26941055082509)) (node (lf 8707854109071898083468) (lf 8265006136212335362102) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 62129856913489) (lf 8781325796003048243212) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 7822230220957885309074) (lf 1035922479140667403) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 3959873587) (lf 7822194192156302082076) (lf 3959873587) (lf 3959873587)) (node (lf 117112149942421) (lf 8855355995265201438784) (lf 117112149942421) (lf 117112149942421)) (node (lf 7986864223) (lf 7010483405318030360596) (lf 7986864223) (lf 7986864223))) (node (node (lf 88521223397517) (lf 1116992771199516683) (lf 88521223397517) (lf 88521223397517)) (node (lf 4362575901) (lf 7822230229749414133804) (lf 4362575901) (lf 4362575901)) (node (lf 15101305037) (lf 1117019159479009382) (lf 15101305037) (lf 15101305037)) (node (lf 3211569) (lf 7453367393773962166294) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1237127) (lf 3359091) (lf 8781587017975575740452) (lf 1237127)) (node (lf 12148121765) (lf 123154631311456) (lf 12148121765) (lf 12148121765)) (node (lf 5436399625) (lf 1116991671687921716) (lf 5436399625) (lf 5436399625)) (node (lf 8121098345) (lf 7674701293364533772296) (lf 8121098345) (lf 8121098345))) (node (node (lf 11879456909) (lf 774704900767711243) (lf 891820485338775620) (lf 11879456909)) (node (lf 1433647) (lf 8264961083723387158552) (lf 1433647) (lf 1433647)) (node (lf 13893198023) (lf 9150539923744552026166) (lf 13893198023) (lf 13893198023)) (node (lf 132506990543024) (lf 972867688861040652) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 819738705199775878) (lf 864790093830291508) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 99517816152213) (lf 8855247889082935050268) (lf 99517816152213) (lf 99517816152213)) (node (lf 12618104422856248573974) (lf 9150593972437638709312) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3227913) (lf 8191120062033862934548) (lf 3227913) (lf 3227913))) (node (node (lf 4228112411) (lf 131948912001035) (lf 4228112411) (lf 4228112411)) (node (lf 12886466734) (lf 9150404810258172526636) (lf 12886466734) (lf 12886466734)) (node (lf 14967038159) (lf 118760007442494) (lf 14967038159) (lf 14967038159)) (node (lf 3391803) (lf 6272613645666841002010) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 286739) (lf 3195211) (lf 8191246166121964421146) (lf 286739)) (node (lf 123705863938201) (lf 1035933476740448320) (lf 123705863938201) (lf 123705863938201)) (node (lf 5033730115) (lf 8265060173910305767468) (lf 5033730115) (lf 5033730115)) (node (lf 1013431976714698912) (lf 6124985639985762959368) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 42334217805837) (lf 3539325) (lf 999890383721447462) (lf 42334217805837)) (node (lf 11879620745) (lf 136347495776267) (lf 11879620745) (lf 11879620745)) (node (lf 44535388921925) (lf 8855392017465150701620) (lf 44535388921925) (lf 44535388921925)) (node (lf 1941677) (lf 8781587002582412951560) (lf 1941677) (lf 1941677))) (node (node (lf 12013756563) (lf 1035913685262712860) (lf 118761215295568) (lf 12013756563)) (node (lf 16040452263) (lf 8855301930079440338968) (lf 16040452263) (lf 16040452263)) (node (lf 132506252353741) (lf 105560230330426) (lf 132506252353741) (lf 132506252353741)) (node (lf 2023543) (lf 972881982512414732) (lf 2023543) (lf 2023543))) (node (node (lf 88520954912905) (lf 1080962874132037643) (lf 88520954912905) (lf 88520954912905)) (node (lf 1107986125593821334) (lf 8486367050803601473564) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 119311441764505) (lf 9150666036628746534988) (lf 119311441764505) (lf 119311441764505)) (node (lf 3375389) (lf 7010456384819777716246) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1335443) (lf 3490135) (lf 972881983854592032) (lf 1335443)) (node (lf 6644129827) (lf 1117004866834595916) (lf 6644129827) (lf 6644129827)) (node (lf 5704818693) (lf 8486511174787770613804) (lf 5704818693) (lf 5704818693)) (node (lf 129757540286628) (lf 8191029983444245594120) (lf 129757540286628) (lf 129757540286628))) (node (node (lf 647179) (lf 810731504870522904) (lf 891806191687614506) (lf 647179)) (node (lf 90068884532267569981440010) (lf 8855139800492854706200) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 130305886871693) (lf 9150666023434607001652) (lf 130305886871693) (lf 130305886871693)) (node (lf 132507192058063) (lf 7453151215494289850380) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 86321931657349) (lf 94567328596012) (lf 86321931657349) (lf 86321931657349)) (node (lf 12953460909) (lf 1008889886529028120) (lf 12953460909) (lf 12953460909)) (node (lf 14295916691) (lf 1035951066443415610) (lf 14295916691) (lf 14295916691)) (node (lf 16577650871) (lf 7305586274501646270484) (lf 16577650871) (lf 16577650871))) (node (node (lf 18143888236565) (lf 1008906381149601846) (lf 18143888236565) (lf 18143888236565)) (node (lf 34638576050203) (lf 1008892085552283676) (lf 34638576050203) (lf 34638576050203)) (node (lf 14966939803) (lf 8855473100950141190230) (lf 14966939803) (lf 14966939803)) (node (lf 3260711) (lf 747680008495218710) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13221568645) (lf 3441003) (lf 972870989006585892) (lf 13221568645)) (node (lf 1315079681447600132) (lf 1035945571099918422) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 127007486173379) (lf 8486322028001467220020) (lf 127007486173379) (lf 127007486173379)) (node (lf 135805726941351) (lf 8191102041038283653128) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1140957193) (lf 1008889888743620632) (lf 891817186803892286) (lf 1140957193)) (node (lf 90673421238057828838834188) (lf 7822230218754297856024) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 6376005711) (lf 9150449851752004452406) (lf 6376005711) (lf 6376005711)) (node (lf 62129454063665) (lf 7305604284502109274124) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1237015) (lf 1080958476085461003) (lf 1237015) (lf 1237015)) (node (lf 12148170899) (lf 774704904928591900) (lf 12148170899) (lf 12148170899)) (node (lf 121510330671253) (lf 8486457142587358347328) (lf 121510330671253) (lf 121510330671253)) (node (lf 210014640521278) (lf 972865490374623252) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 121506840682645) (lf 112155286781963) (lf 121506840682645) (lf 121506840682645)) (node (lf 1564735) (lf 810742498040643628) (lf 1564735) (lf 1564735)) (node (lf 14832738461) (lf 720652914045222924) (lf 14832738461) (lf 14832738461)) (node (lf 3375413) (lf 7674737329858134196246) (lf 3375413) (lf 3375413)))) (node (node (node (lf 9739988966106397196292) (lf 3252619) (lf 7010528451209908797478) (lf 9739988966106397196292)) (node (lf 56628540203047) (lf 1117015860944044039) (lf 56628540203047) (lf 56628540203047)) (node (lf 7046995977) (lf 8265006135112823734324) (lf 7046995977) (lf 7046995977)) (node (lf 13355938164705535475786) (lf 7305793433487435923464) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 14026940553) (lf 810733704162213916) (lf 118760409989188) (lf 14026940553)) (node (lf 7449485359) (lf 9150404799263056248856) (lf 7449485359) (lf 7449485359)) (node (lf 16040714439) (lf 8855401025763917086774) (lf 16040714439) (lf 16040714439)) (node (lf 974947) (lf 7305658327697637818380) (lf 974947) (lf 974947))) (node (node (lf 963870385950048390) (lf 954862086109429812) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12148048020) (lf 7822239228152575868956) (lf 12148048020) (lf 12148048020)) (node (lf 135804250415303) (lf 1080969471202246720) (lf 135804250415303) (lf 135804250415303)) (node (lf 3195149) (lf 972874286467776532) (lf 3195149) (lf 3195149))) (node (node (lf 6375858207) (lf 136347495383051) (lf 6375858207) (lf 6375858207)) (node (lf 4362592317) (lf 963864884029112364) (lf 4362592317) (lf 4362592317)) (node (lf 193520556818512) (lf 999913474338046032) (lf 193520556818512) (lf 193520556818512)) (node (lf 3162431) (lf 7674566195271317061658) (lf 3162431) (lf 3162431))))) (node (node (node (node (lf 1106053) (lf 3440973) (lf 999917874867585050) (lf 1106053)) (node (lf 106113677861009) (lf 1080969473014235200) (lf 106113677861009) (lf 106113677861009)) (node (lf 14161584323) (lf 9150503889449974857772) (lf 14161584323) (lf 14161584323)) (node (lf 7181492323) (lf 7305577260705321746440) (lf 7181492323) (lf 7181492323))) (node (node (lf 95118293049477) (lf 3441023) (lf 792726999885283370) (lf 95118293049477)) (node (lf 11141415048) (lf 1117024657037197323) (lf 11141415048) (lf 11141415048)) (node (lf 59928551710733) (lf 963869283418030132) (lf 59928551710733) (lf 59928551710733)) (node (lf 7584211051) (lf 999873891047030792) (lf 7584211051) (lf 7584211051))) (node (node (lf 46732801122323) (lf 85771235967004) (lf 122060287049822) (lf 46732801122323)) (node (lf 62126769446959) (lf 8486421091800106762264) (lf 62126769446959) (lf 62126769446959)) (node (lf 1080987069898670284) (lf 1035940071326974010) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 8121147447) (lf 8191246158425383026700) (lf 8121147447) (lf 8121147447))) (node (node (lf 720660063086346376) (lf 1116991672963498036) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 8120623157) (lf 8265060165114212745244) (lf 8120623157) (lf 8120623157)) (node (lf 136904298930389) (lf 1008922871877861460) (lf 136904298930389) (lf 136904298930389)) (node (lf 3490077) (lf 7010483406417541988374) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1089541) (lf 3408225) (lf 972886381901168672) (lf 1089541)) (node (lf 15235063971) (lf 1008922874092453972) (lf 15235063971) (lf 15235063971)) (node (lf 14295867589) (lf 1035922479409578028) (lf 14295867589) (lf 14295867589)) (node (lf 57731273482279) (lf 7010456377123196321800) (lf 57731273482279) (lf 57731273482279))) (node (node (lf 81605370723245044590002182) (lf 819738698689216523) (lf 7453340386469849055280) (lf 81605370723245044590002182)) (node (lf 94569476931722) (lf 774702702684110872) (lf 94569476931722) (lf 94569476931722)) (node (lf 121510062301325) (lf 1008906378532044854) (lf 121510062301325) (lf 121510062301325)) (node (lf 1080995317645164718) (lf 666609717644263436) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 117108257235077) (lf 918828891043889196) (lf 117108257235077) (lf 117108257235077)) (node (lf 12953460881) (lf 9150620972045170425880) (lf 12953460881) (lf 12953460881)) (node (lf 1728707) (lf 1080990361923141690) (lf 1728707) (lf 1728707)) (node (lf 2040054) (lf 6272586620770541846548) (lf 2040054) (lf 2040054))) (node (node (lf 33537319477269) (lf 1035927976698888203) (lf 33537319477269) (lf 33537319477269)) (node (lf 11584825526706189451290) (lf 9150620974244193681436) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 122060556288154) (lf 9150666042126304673878) (lf 122060556288154) (lf 122060556288154)) (node (lf 3309867) (lf 972870988067061782) (lf 3309867) (lf 3309867)))) (node (node (node (lf 11074183301) (lf 3285391) (lf 792723701350400036) (lf 11074183301)) (node (lf 11611185315) (lf 1080981567373705302) (lf 11611185315) (lf 11611185315)) (node (lf 1035941177349128326) (lf 864790088797077556) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1108016365720846502) (lf 7305676339897124077576) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 2214731785) (lf 83569997447179) (lf 972891881472655422) (lf 2214731785)) (node (lf 97318390243469) (lf 810731502924365848) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449731147) (lf 918834386655871030) (lf 7449731147) (lf 7449731147)) (node (lf 13577312605488242360368) (lf 8781343810401557757964) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 84023517438318590189256710) (lf 1116987274916986924) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1482805) (lf 810733698726395932) (lf 1482805) (lf 1482805)) (node (lf 990909030104334484) (lf 8265105220901695832128) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3195139) (lf 8781388850795878055956) (lf 3195139) (lf 3195139))) (node (node (lf 990879889489084556) (lf 117653516009483) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 4362592311) (lf 7084369473998944649260) (lf 4362592311) (lf 4362592311)) (node (lf 6510338127) (lf 936825696159399948) (lf 6510338127) (lf 6510338127)) (node (lf 3506485) (lf 7674755344256643710998) (lf 3506485) (lf 3506485)))) (node (node (node (lf 684626317392527492) (lf 3449251) (lf 972881984257245222) (lf 684626317392527492)) (node (lf 88859811120685952352403462) (lf 126450951569419) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12101532530699875680264) (lf 9150449850652492824628) (lf 12101532530699875680264) (lf 12101532530699875680264)) (node (lf 13355938164155175485482) (lf 8191237149027105013768) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 7674638256168252833928) (lf 85765799510027) (lf 8191291226307494019142) (lf 7674638256168252833928)) (node (lf 4228243495) (lf 963853888912834584) (lf 4228243495) (lf 4228243495)) (node (lf 7583965263) (lf 8855446061760190873654) (lf 7583965263) (lf 7583965263)) (node (lf 679987) (lf 7305676342096147333132) (lf 679987) (lf 679987))) (node (node (lf 2214797335) (lf 963869282075574283) (lf 2214797335) (lf 2214797335)) (node (lf 4228309015) (lf 819740901202378780) (lf 4228309015) (lf 4228309015)) (node (lf 135804653068487) (lf 8855392030659290234956) (lf 135804653068487) (lf 135804653068487)) (node (lf 3260687) (lf 7674728321559367811092) (lf 3260687) (lf 3260687))) (node (node (lf 53328528777241) (lf 954868679756480519) (lf 53328528777241) (lf 53328528777241)) (node (lf 35738356162593) (lf 1080958476085575724) (lf 35738356162593) (lf 35738356162593)) (node (lf 193520556703776) (lf 5460866824533992112136) (lf 193520556703776) (lf 193520556703776)) (node (lf 3350935) (lf 8191102050933888303130) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1597573) (lf 3391829) (lf 6272631663363885400096) (lf 1597573)) (node (lf 1008894837687255184) (lf 1116998270033264704) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 15235342531) (lf 954857686116761644) (lf 15235342531) (lf 15235342531)) (node (lf 1859747) (lf 5903633718300100444168) (lf 1859747) (lf 1859747))) (node (node (lf 6346382602072256233604) (lf 100064886702087) (lf 7674701312056231444522) (lf 6346382602072256233604)) (node (lf 32438747504683) (lf 6715317487938654404632) (lf 32438747504683) (lf 32438747504683)) (node (lf 12249124497688531386380) (lf 1008905279691817012) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 7584210991) (lf 5903624713299868942348) (lf 7584210991) (lf 7584210991))) (node (node (lf 46732801187861) (lf 1116978477548142603) (lf 46732801187861) (lf 46732801187861)) (node (lf 11216124835161333678096) (lf 8486457120597125791768) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1080987069898670224) (lf 1008922871206674490) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 7986798679) (lf 999917873928060940) (lf 7986798679) (lf 7986798679))) (node (node (lf 972865490711117960) (lf 864791193073483830) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 4362510361) (lf 8486457122796149047324) (lf 4362510361) (lf 4362510361)) (node (lf 1117015867454570708) (lf 9150621005030519259220) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3244321) (lf 972865490508840982) (lf 3244321) (lf 3244321)))) (node (node (node (lf 4630585349) (lf 3514795) (lf 972891879459389472) (lf 4630585349)) (node (lf 12013887651) (lf 116557561544788) (lf 12013887651) (lf 12013887651)) (node (lf 954875284410613892) (lf 1116987273641803820) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 61029808136231) (lf 7305631303900850290696) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1695889) (lf 83572212318232) (lf 8781541988576371720240) (lf 1695889)) (node (lf 33538393350187) (lf 7895981166252251250712) (lf 33538393350187) (lf 33538393350187)) (node (lf 8117504253868195217548) (lf 1116992771199549494) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1974385) (lf 7305586270103599759372) (lf 1974385) (lf 1974385))) (node (node (lf 117110136348821) (lf 963864884028997643) (lf 117110136348821) (lf 117110136348821)) (node (lf 8855301943827497320592) (lf 6715389547731715719196) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1531287650685304852) (lf 1117024657037197370) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 892989) (lf 7674539170375017906196) (lf 892989) (lf 892989))) (node (node (lf 10478020867438799962124) (lf 1080963975187660854) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 4094124077) (lf 6715425585324827770924) (lf 4094124077) (lf 4094124077)) (node (lf 1810645) (lf 1080987063388291168) (lf 1810645) (lf 1810645)) (node (lf 3506477) (lf 8191210135125922136086) (lf 3506477) (lf 3506477)))) (node (node (node (lf 188423) (lf 3441009) (lf 7674737337554715590692) (lf 188423)) (node (lf 12148056197) (lf 1035951066443415559) (lf 12148056197) (lf 12148056197)) (node (lf 5436399685) (lf 1008905279020417076) (lf 5436399685) (lf 5436399685)) (node (lf 9076870067985174806694) (lf 8781442887394336833544) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 5436088337) (lf 1080947482781679640) (lf 1071975471321563198) (lf 5436088337)) (node (lf 1062946280693907620) (lf 7084369463003828371480) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14027448523) (lf 8265096208204882935862) (lf 14027448523) (lf 14027448523)) (node (lf 132507124990160) (lf 7453205258689818394636) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 100615582834835) (lf 98959939239947) (lf 100615582834835) (lf 100615582834835)) (node (lf 4094074917) (lf 7896017197248293535772) (lf 4094074917) (lf 4094074917)) (node (lf 52232641372183) (lf 9150548936441364922432) (lf 52232641372183) (lf 52232641372183)) (node (lf 3326211) (lf 7231889370199221420052) (lf 3326211) (lf 3326211))) (node (node (lf 2214846487) (lf 126450682773515) (lf 2214846487) (lf 2214846487)) (node (lf 96111964126363120197550110) (lf 8264961094718503436332) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 12913153249393488019486) (lf 999887086058979360) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3227961) (lf 8781587010278994346006) (lf 3227961) (lf 3227961)))) (node (node (node (lf 352267) (lf 3187075) (lf 7453376409769309945894) (lf 352267)) (node (lf 15503581351) (lf 1080990363735162982) (lf 15503581351) (lf 15503581351)) (node (lf 1663051) (lf 8486421107193269551156) (lf 1663051) (lf 1663051)) (node (lf 7315742765) (lf 972886380290555912) (lf 7315742765) (lf 7315742765))) (node (node (lf 5570224147) (lf 918820090991050763) (lf 118760544206918) (lf 5570224147)) (node (lf 11879702699) (lf 1080947480969297944) (lf 11879702699) (lf 11879702699)) (node (lf 62128917192781) (lf 9150620988537844842550) (lf 62128917192781) (lf 62128917192781)) (node (lf 2023603) (lf 765688909446594572) (lf 2023603) (lf 2023603))) (node (node (lf 1677893641) (lf 1035926879402246196) (lf 1677893641) (lf 1677893641)) (node (lf 105015642841239) (lf 954848888547131420) (lf 105015642841239) (lf 105015642841239)) (node (lf 9076798002144061571270) (lf 8486511192379956658252) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3162391) (lf 7674755343157132083220) (lf 3162391) (lf 3162391))) (node (node (lf 53330676293649) (lf 963875879145439243) (lf 53330676293649) (lf 53330676293649)) (node (lf 4362477601) (lf 7896071249239915102252) (lf 4362477601) (lf 4362477601)) (node (lf 123710025179297) (lf 7231754255613330292744) (lf 123710025179297) (lf 123710025179297)) (node (lf 3211591) (lf 972870988335497242) (lf 3211591) (lf 3211591)))))) (node (node (node (node (node (lf 155659) (lf 3408201) (lf 8191210137324945391642) (lf 155659)) (node (lf 87046201075363972785569808) (lf 1008911878976176192) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 12953567392) (lf 9150449846254446313516) (lf 12953567392) (lf 12953567392)) (node (lf 123709622460577) (lf 630578721601978376) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 1663115) (lf 3441021) (lf 936839988938145830) (lf 1663115)) (node (lf 11879637157) (lf 131948912394251) (lf 11879637157) (lf 11879637157)) (node (lf 13893198019) (lf 8265096207105371308084) (lf 13893198019) (lf 13893198019)) (node (lf 16175177933) (lf 972891877848776712) (lf 16175177933) (lf 16175177933))) (node (node (lf 10403111059) (lf 963856091493089308) (lf 972891882277961802) (lf 10403111059)) (node (lf 12819226795) (lf 8265006119719660945432) (lf 12819226795) (lf 12819226795)) (node (lf 123709085573325) (lf 963875879145439290) (lf 123709085573325) (lf 123709085573325)) (node (lf 991349) (lf 7305766414088694906892) (lf 991349) (lf 991349))) (node (node (lf 88520954929289) (lf 98963160465419) (lf 88520954929289) (lf 88520954929289)) (node (lf 855784546461073558) (lf 7527136358968959959068) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 9076798001593970114710) (lf 9150621000632472748108) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3195163) (lf 118757188763668) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1204363) (lf 3359063) (lf 972874287273082912) (lf 1204363)) (node (lf 2617548835) (lf 112159515033676) (lf 2617548835) (lf 2617548835)) (node (lf 5704818755) (lf 963864885371519020) (lf 5704818755) (lf 5704818755)) (node (lf 15839543492) (lf 7453160220494521352200) (lf 15839543492) (lf 15839543492))) (node (node (lf 253969) (lf 774702707851493400) (lf 7674737340853250474026) (lf 253969)) (node (lf 58827831861283) (lf 7895909108658213191704) (lf 58827831861283) (lf 58827831861283)) (node (lf 114912724082829) (lf 9150620987438333214772) (lf 114912724082829) (lf 114912724082829)) (node (lf 7449927759) (lf 7010429357724455305228) (lf 7449927759) (lf 7449927759))) (node (node (lf 99516339626131) (lf 819749693805658123) (lf 99516339626131) (lf 99516339626131)) (node (lf 12953460911) (lf 8855401009271242670104) (lf 12953460911) (lf 12953460911)) (node (lf 14430150867) (lf 1035945568885194810) (lf 14430150867) (lf 14430150867)) (node (lf 16712130743) (lf 6272568606372032331796) (lf 16712130743) (lf 16712130743))) (node (node (lf 10537361555) (lf 954863185889493046) (lf 10537361555) (lf 10537361555)) (node (lf 1405189058732671028) (lf 8855401011470265925660) (lf 1405189058732671028) (lf 1405189058732671028)) (node (lf 14967087259) (lf 8855446079352376918102) (lf 14967087259) (lf 14967087259)) (node (lf 3162407) (lf 7305658333195195957270) (lf 3162407) (lf 3162407)))) (node (node (node (lf 9463472261) (lf 3342697) (lf 1071944679627227168) (lf 9463472261)) (node (lf 29140078338053) (lf 1008923973335646294) (lf 29140078338053) (lf 29140078338053)) (node (lf 6912925767) (lf 7822239241346715402292) (lf 6912925767) (lf 6912925767)) (node (lf 131407143526567) (lf 7010510420318724866056) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1695919) (lf 954846693215076376) (lf 8781532989073698357310) (lf 1695919)) (node (lf 59926672416781) (lf 810731499703140376) (lf 59926672416781) (lf 59926672416781)) (node (lf 1695823) (lf 8486367065097252634678) (lf 1695823) (lf 1695823)) (node (lf 62129856913457) (lf 5903651734897633214476) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 7822230218758660702340) (lf 1035922481624170540) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 3959840787) (lf 7895981168451274506268) (lf 3959840787) (lf 3959840787)) (node (lf 121510599237829) (lf 9150503900445091135552) (lf 121510599237829) (lf 121510599237829)) (node (lf 7449862207) (lf 7305631310497920057364) (lf 7449862207) (lf 7449862207))) (node (node (lf 86322065875085) (lf 1116992772475125814) (lf 86322065875085) (lf 86322065875085)) (node (lf 4094074925) (lf 7896017206044386557996) (lf 4094074925) (lf 4094074925)) (node (lf 15101304989) (lf 9150666050922397696102) (lf 15101304989) (lf 15101304989)) (node (lf 3244337) (lf 7674728322658879438870) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1368199) (lf 3391859) (lf 118758262505508) (lf 1368199)) (node (lf 11611185285) (lf 1080987064931844192) (lf 11611185285) (lf 11611185285)) (node (lf 7047012361) (lf 7527136372163099492404) (lf 7047012361) (lf 7047012361)) (node (lf 1621361844068098150) (lf 972881982243979272) (lf 1621361844068098150) (lf 1621361844068098150))) (node (node (lf 14026940557) (lf 774704907143184412) (lf 972888583340376132) (lf 14026940557)) (node (lf 3288719403) (lf 8486322012608304431128) (lf 3288719403) (lf 3288719403)) (node (lf 14966972619) (lf 8265105215404137693238) (lf 14966972619) (lf 14966972619)) (node (lf 974965) (lf 738667311682322444) (lf 974965) (lf 974965))) (node (node (lf 963853893275631750) (lf 918833289090400308) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12148162724) (lf 9150395794262824747036) (lf 12148162724) (lf 12148162724)) (node (lf 122610110881991) (lf 1035933474525855808) (lf 122610110881991) (lf 122610110881991)) (node (lf 3260681) (lf 7231916391796985692180) (lf 3260681) (lf 3260681))) (node (node (lf 6375596059) (lf 131950724382778) (lf 6375596059) (lf 6375596059)) (node (lf 105565935550638) (lf 864785690750566444) (lf 105565935550638) (lf 105565935550638)) (node (lf 123160269340878) (lf 1071961172771455038) (lf 123160269340878) (lf 123160269340878)) (node (lf 3473723) (lf 7010483408616565243930) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 548883) (lf 3342667) (lf 891797395594592282) (lf 548883)) (node (lf 106113677893777) (lf 105560230330379) (lf 106113677893777) (lf 106113677893777)) (node (lf 5033746499) (lf 8486421102795223040044) (lf 5033746499) (lf 5033746499)) (node (lf 1013431976446263456) (lf 6272559592575707807752) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 80999653353768227677749252) (lf 3359103) (lf 7010555475006696325162) (lf 80999653353768227677749252)) (node (lf 96768164659336) (lf 136348770959466) (lf 96768164659336) (lf 96768164659336)) (node (lf 59928820162635) (lf 9150539922645040398388) (lf 59928820162635) (lf 59928820162635)) (node (lf 15906480301) (lf 999917873659625480) (lf 15906480301) (lf 15906480301))) (node (node (lf 7748434236364146507923) (lf 1035913683047514123) (lf 1071975472529522768) (lf 7748434236364146507923)) (node (lf 16040583343) (lf 9150449835259330035736) (lf 16040583343) (lf 16040583343)) (node (lf 123709085556881) (lf 1080969471201902650) (lf 123709085556881) (lf 123709085556881)) (node (lf 991351) (lf 8781505939988143390732) (lf 991351) (lf 991351))) (node (node (lf 119307817394325) (lf 1080962875944468532) (lf 119307817394325) (lf 119307817394325)) (node (lf 1107989974220062870) (lf 864776897476165660) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 136904298930391) (lf 8486466160781729382484) (lf 136904298930391) (lf 136904298930391)) (node (lf 3391773) (lf 8191048005539336503318) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1597587) (lf 3277151) (lf 8781505950983259668512) (lf 1597587)) (node (lf 11208532131) (lf 1117004865827602443) (lf 11208532131) (lf 11208532131)) (node (lf 117111747289283) (lf 1008900881645305900) (lf 117111747289283) (lf 117111747289283)) (node (lf 15839297700) (lf 675614717875765256) (lf 15839297700) (lf 15839297700))) (node (node (lf 385055) (lf 810731499300257803) (lf 8781541985277836836906) (lf 385055)) (node (lf 783720904639398026) (lf 9150287705672744402968) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 121510062301381) (lf 864791188308705334) (lf 121510062301381) (lf 121510062301381)) (node (lf 132507192058031) (lf 7674512144379207122956) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 99516339658901) (lf 864785690750451719) (lf 99516339658901) (lf 99516339658901)) (node (lf 16174686381) (lf 8855446045267516456984) (lf 16174686381) (lf 16174686381)) (node (lf 1761491) (lf 123152416636986) (lf 1761491) (lf 1761491)) (node (lf 1117028512710705334) (lf 7674521155976508391444) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 18143888236557) (lf 1008906378532012043) (lf 18143888236557) (lf 18143888236557)) (node (lf 11584834534455804051498) (lf 8855446047466539712540) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 14161633435) (lf 9150621006130030886998) (lf 14161633435) (lf 14161633435)) (node (lf 3309863) (lf 8781397859094644441110) (lf 3309863) (lf 3309863)))) (node (node (node (lf 10000375941) (lf 3457387) (lf 765702103586127908) (lf 10000375941)) (node (lf 11611185315) (lf 1035945568885194763) (lf 11611185315) (lf 11611185315)) (node (lf 127008023044291) (lf 819754095341912116) (lf 127008023044291) (lf 127008023044291)) (node (lf 131407143297191) (lf 747672311913824264) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 2214731789) (lf 1035911486239457304) (lf 8781541996272953114686) (lf 2214731789)) (node (lf 90673421238059478307602444) (lf 7896017195049270280216) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 7449747535) (lf 7896125297933001785398) (lf 7449747535) (lf 7449747535)) (node (lf 13577312605488510992464) (lf 7453178237092054122508) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 47830433718291) (lf 1080958477897957420) (lf 47830433718291) (lf 47830433718291)) (node (lf 12282388643) (lf 8855211860285916020764) (lf 12282388643) (lf 12282388643)) (node (lf 990910679573217476) (lf 954868681233039424) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 210014103650366) (lf 8781370836397368541204) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 121506840682637) (lf 112159514787898) (lf 121506840682637) (lf 121506840682637)) (node (lf 35738356244535) (lf 8855247897879028072492) (lf 35738356244535) (lf 35738356244535)) (node (lf 1826911) (lf 792710508083281932) (lf 1826911) (lf 1826911)) (node (lf 3391797) (lf 972886381230080022) (lf 3391797) (lf 3391797)))) (node (node (node (lf 9731907717) (lf 3375481) (lf 7305676356389798494246) (lf 9731907717)) (node (lf 10846928735012479320070) (lf 1117015861950873696) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 7047094281) (lf 8486367063997741006900) (lf 7047094281) (lf 7047094281)) (node (lf 13355938164705535475754) (lf 7453367386077380771848) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 11879587985) (lf 819740903148535836) (lf 909835983359918150) (lf 11879587985)) (node (lf 3154468903) (lf 864774695634288664) (lf 3154468903) (lf 3154468903)) (node (lf 16040845519) (lf 9150548930943806783542) (lf 16040845519) (lf 16040845519)) (node (lf 974931) (lf 8191102043237306908684) (lf 974931) (lf 974931))) (node (node (lf 1253401) (lf 954862082686615563) (lf 1253401) (lf 1253401)) (node (lf 1499191) (lf 7896026204447548293148) (lf 1499191) (lf 1499191)) (node (lf 119311441649815) (lf 1116998268758081600) (lf 119311441649815) (lf 119311441649815)) (node (lf 3162383) (lf 7453340371076686266388) (lf 3162383) (lf 3162383))) (node (node (lf 1318945) (lf 136348770959418) (lf 1318945) (lf 1318945)) (node (lf 35738356260897) (lf 1008900880973905964) (lf 35738356260897) (lf 35738356260897)) (node (lf 193520556818464) (lf 114357061877840) (lf 193520556818464) (lf 193520556818464)) (node (lf 3244351) (lf 972865490777276442) (lf 3244351) (lf 3244351))))) (node (node (node (node (lf 1138821) (lf 3457357) (lf 118757591416858) (lf 1138821)) (node (lf 123708011454617) (lf 1116998268757737479) (lf 123708011454617) (lf 123708011454617)) (node (lf 15235326147) (lf 7896161321232462676012) (lf 15235326147) (lf 15235326147)) (node (lf 6913024067) (lf 7674512142180183867400) (lf 6913024067) (lf 6913024067))) (node (node (lf 112710479093893) (lf 3473791) (lf 8781442906086034505770) (lf 112710479093893)) (node (lf 11812520072) (lf 1117024658312331376) (lf 11812520072) (lf 11812520072)) (node (lf 44535388872717) (lf 8855401024664405458996) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584211047) (lf 1071931485487693832) (lf 7584211047) (lf 7584211047))) (node (node (lf 29139004497941) (lf 1080949679992307723) (lf 130856380121192) (lf 29139004497941)) (node (lf 62126769446957) (lf 918817893981454360) (lf 62126769446957) (lf 62126769446957)) (node (lf 1008921229322190992) (lf 112157300195386) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 974951) (lf 891789699013197836) (lf 974951) (lf 974951))) (node (node (lf 972865490711134356) (lf 100059450884107) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 4362526745) (lf 8855355975473992138780) (lf 4362526745) (lf 4362526745)) (node (lf 123709622493337) (lf 8855446078252865290324) (lf 123709622493337) (lf 123709622493337)) (node (lf 3522845) (lf 7231844335302459260950) (lf 3522845) (lf 3522845)))) (node (node (node (lf 872488965) (lf 3440993) (lf 8191246169420499304480) (lf 872488965)) (node (lf 11476983971) (lf 1035944471588290644) (lf 11476983971) (lf 11476983971)) (node (lf 117111747289221) (lf 8855473077860397006892) (lf 117111747289221) (lf 117111747289221)) (node (lf 61029942616135) (lf 7305604282303086018568) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1187979) (lf 819738704393715736) (lf 972881984928333872) (lf 1187979)) (node (lf 95668988559498) (lf 7084324427007554584600) (lf 95668988559498) (lf 95668988559498)) (node (lf 130306155323533) (lf 1035927976698921014) (lf 130306155323533) (lf 130306155323533)) (node (lf 131957436039342) (lf 8781316788803793485836) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 117110136316053) (lf 918828887084204043) (lf 117110136316053) (lf 117110136316053)) (node (lf 16174817457) (lf 1116976278525526040) (lf 16174817457) (lf 16174817457)) (node (lf 1728659) (lf 1117019159478976570) (lf 1728659) (lf 1728659)) (node (lf 16712122584) (lf 7010456383720266088468) (lf 16712122584) (lf 16712122584))) (node (node (lf 33537050976269) (lf 1035927979182309430) (lf 33537050976269) (lf 33537050976269)) (node (lf 11584834533905444192282) (lf 1080949679992946716) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 120960373571738) (lf 1035951066711900256) (lf 120960373571738) (lf 120960373571738)) (node (lf 3375405) (lf 7305766419586253045782) (lf 3375405) (lf 3375405)))) (node (node (node (lf 13221666949) (lf 3342703) (lf 8781442902787499622436) (lf 13221666949)) (node (lf 12148056227) (lf 1080981567642140758) (lf 12148056227) (lf 12148056227)) (node (lf 1035945575395639430) (lf 918833285130829876) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1071983720075411622) (lf 8781415865796572561416) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 3288473609) (lf 83572212711448) (lf 936853183077679166) (lf 3288473609)) (node (lf 130304007577741) (lf 8855247886883911794712) (lf 130304007577741) (lf 130304007577741)) (node (lf 6375989319) (lf 8855355989767643299894) (lf 6375989319) (lf 6375989319)) (node (lf 13577312604388730732592) (lf 6272613637970259607564) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 84023517546404981246148614) (lf 819754097288069172) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 4094074931) (lf 7084360458003596869660) (lf 4094074931) (lf 4094074931)) (node (lf 990910679573102740) (lf 8486466149786613104704) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 3252619) (lf 7305658332095684329492) (lf 3252619) (lf 3252619))) (node (node (lf 990878240020267148) (lf 117657073008698) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4362592303) (lf 7527091331768779194412) (lf 4362592303) (lf 4362592303)) (node (lf 6510338079) (lf 855765300913094676) (lf 6510338079) (lf 6510338079)) (node (lf 3522869) (lf 972891878788300822) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1138699) (lf 3473785) (lf 8191210143922015158310) (lf 1138699)) (node (lf 12282290339) (lf 126453166194790) (lf 12282290339) (lf 12282290339)) (node (lf 1477237857080344584) (lf 7822338320538517733428) (lf 1477237857080344584) (lf 1477237857080344584)) (node (lf 1941613) (lf 882780300735184904) (lf 1941613) (lf 1941613))) (node (node (lf 1204243) (lf 85771235573788) (lf 936857581124190278) (lf 1204243)) (node (lf 7449468967) (lf 1008889885857628184) (lf 7449468967) (lf 7449468967)) (node (lf 62128917192783) (lf 9150593966940080570422) (lf 62128917192783) (lf 62128917192783)) (node (lf 13651122103079349665842) (lf 7453250294686092181516) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 1677910025) (lf 963869285632622644) (lf 1677910025) (lf 1677910025)) (node (lf 3691307031) (lf 8855256896282189807644) (lf 3691307031) (lf 3691307031)) (node (lf 122609976533143) (lf 9150539935839179931724) (lf 122609976533143) (lf 122609976533143)) (node (lf 3293455) (lf 7674737328758622568468) (lf 3293455) (lf 3293455))) (node (node (lf 53330676293661) (lf 954868679756480523) (lf 53330676293661) (lf 53330676293661)) (node (lf 4362575921) (lf 1116987273641410604) (lf 4362575921) (lf 4362575921)) (node (lf 123710025212121) (lf 5682227753418909384712) (lf 123710025212121) (lf 123710025212121)) (node (lf 3408193) (lf 7010528444612839030810) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1138823) (lf 3424597) (lf 747685506053357600) (lf 1138823)) (node (lf 1008911880453062808) (lf 963882479772155980) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 14161633475) (lf 8855392013067104190508) (lf 14161633475) (lf 14161633475)) (node (lf 15504007363) (lf 6124994647185017716744) (lf 15504007363) (lf 15504007363))) (node (node (lf 7526974222789667537028) (lf 126452897726475) (lf 972881984525680682) (lf 7526974222789667537028)) (node (lf 58827026571307) (lf 702645108646051864) (lf 58827026571307) (lf 58827026571307)) (node (lf 12249124496039062568972) (lf 8855446060660679245876) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7449960551) (lf 6051198665889813790732) (lf 7449960551) (lf 7449960551))) (node (node (lf 83417800140907063963435012) (lf 1116978478823964700) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11216124835161333661712) (lf 8855392002071987912728) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 1080987069898653840) (lf 1035944469373550650) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 7986798647) (lf 118756651892748) (lf 7986798647) (lf 7986798647))) (node (node (lf 1269787) (lf 864791188308672523) (lf 1269787) (lf 1269787)) (node (lf 8120705077) (lf 8855392004271011168284) (lf 8120705077) (lf 8120705077)) (node (lf 1008925627905638552) (lf 1080980466318524500) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3277089) (lf 720658410730946582) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1409392645) (lf 3539297) (lf 936836690403262496) (lf 1409392645)) (node (lf 15235113123) (lf 1080980468130512980) (lf 15235113123) (lf 15235113123)) (node (lf 1630279) (lf 9150666019036560490540) (lf 1630279) (lf 1630279)) (node (lf 108203214782563847118798918) (lf 7674566185375712411656) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1433739) (lf 864774700399067160) (lf 118759067811888) (lf 1433739)) (node (lf 26941055131661) (lf 8486276976612030644248) (lf 26941055131661) (lf 26941055131661)) (node (lf 8707800064226900869260) (lf 7527136373262611120182) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 62129856946281) (lf 7453160222693544607756) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 117110136283269) (lf 963864887586111532) (lf 117110136283269) (lf 117110136283269)) (node (lf 1466419) (lf 774704901707366428) (lf 1466419) (lf 1466419)) (node (lf 12544308434414017740820) (lf 7822338327135587500096) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 208914994790460) (lf 972862191839690772) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 10478020865789331144716) (lf 1080963973643681803) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4094124061) (lf 810742494819418156) (lf 4094124061) (lf 4094124061)) (node (lf 1810637) (lf 1117015860944126048) (lf 1810637) (lf 1810637)) (node (lf 3522861) (lf 855766399552307222) (lf 3522861) (lf 3522861)))) (node (node (node (lf 319495) (lf 3457393) (lf 891802893152731172) (lf 319495)) (node (lf 1482917) (lf 1035951068658057312) (lf 1482917) (lf 1482917)) (node (lf 7047012421) (lf 1035926877187293236) (lf 7047012421) (lf 7047012421)) (node (lf 66528037642343) (lf 7231979435594699227144) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 5436219409) (lf 1116976279532273688) (lf 1071961172301643838) (lf 5436219409)) (node (lf 1062946280693907596) (lf 7527091320773662916632) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14027448519) (lf 8486457137089800208438) (lf 14027448519) (lf 14027448519)) (node (lf 132507124990128) (lf 7674566187574735667212) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 118207768879251) (lf 98965375107124) (lf 118207768879251) (lf 118207768879251)) (node (lf 4094074901) (lf 8264952078723155656732) (lf 4094074901) (lf 4094074901)) (node (lf 12618104422856248672326) (lf 8486511185782886891584) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3482023) (lf 7305676346494193844244) (lf 3482023) (lf 3482023))) (node (node (lf 4228128799) (lf 126453166161978) (lf 4228128799) (lf 4228128799)) (node (lf 106115691372719) (lf 8486322023603420708908) (lf 106115691372719) (lf 106115691372719)) (node (lf 15101321431) (lf 87968782811168) (lf 15101321431) (lf 15101321431)) (node (lf 3277113) (lf 999917874599149590) (lf 3277113) (lf 3277113)))) (node (node (node (lf 614411) (lf 3219847) (lf 8191246172719034187814) (lf 614411)) (node (lf 15503646887) (lf 1117019159478976519) (lf 15503646887) (lf 15503646887)) (node (lf 12175202411205714526218) (lf 918833287144243252) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 7584194637) (lf 8191246156226359771144) (lf 7584194637) (lf 7584194637))) (node (node (lf 10134659219) (lf 918820095219302428) (lf 1071975471858434118) (lf 10134659219)) (node (lf 11879702695) (lf 1116976278525132824) (lf 11879702695) (lf 11879702695)) (node (lf 7584096337) (lf 1080963973644107830) (lf 7584096337) (lf 7584096337)) (node (lf 1859795) (lf 8781415867995595816972) (lf 1859795) (lf 1859795))) (node (node (lf 2214797321) (lf 1035926877187244043) (lf 2214797321) (lf 2214797321)) (node (lf 100617327796375) (lf 1008892084880883740) (lf 100617327796375) (lf 100617327796375)) (node (lf 8191327264458147414166) (lf 1008918473831350348) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3211543) (lf 972891878654083092) (lf 3211543) (lf 3211543))) (node (node (lf 87045020344130017658339344) (lf 963875882702389312) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 11806208975238779502624) (lf 8265006130714777223212) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 123710025113761) (lf 7305541231908302716936) (lf 123710025113761) (lf 123710025113761)) (node (lf 3227975) (lf 8191120065332397817882) (lf 3227975) (lf 3227975)))))))
set_option maxRecDepth 524288 in
private def p41633 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d23bac661233502d63ba80b4a57f03cc95ec4df01914aee07992b989c2032295bc3290191495e92b87eea56b016c8fb52b387ea07fa958c5fd0b0549b69368204a52f103c94b5223a44602d28fec2ef23f94abe07992ac8ffb1ff4406c87f10194ab604282fd01914aae07780c8a5530dcc13a52a781de0872952c3370dc9489605a922502a9345668b869f1a294a8e03382ff01914a861bc920ca53f0de4923529d86de0fa294dc381052d1de63bc80b4a533016c0b98154a52f19ac24052958826189a937c17324dd1dbe3b780b4a52702d43b7887d0f860ff418e5201a40209c2433c88510ce1bda948c3d519654a3e19b86b6a517016c945528d875a0f723b2c7650f8d4a2e01d806ca51305cc06a82e924194a1e1fa831ca41b016c91888310f5e09bc0068005241948c602d87690f0a48c2911d22304e51fc642a87f0a42302d49088204a50b0f644e4528386020fa290cc013016a48643aa47b590621ed2940c3030d7549fe063851ca4fb01942b58166900b1fd440247718ee202d290dc3ad016a486c0d0527b86061b72933c08524cd49e692581fea4ef0c041f242a980fa0aa293ac3c124e70ee4630527191261f9644287e4a4df016c06a81dd03fe054c936d2290f3949ae18583e4a47b020407282d5247949a610b8610a4cf08dc18282b6a4cb07bc203526390621d62930c73f10e22214441525f879a101a3b0c7611045497628f85ee90e721d443947778eee02d292dc82d107a226240ec885103949660978368a4af21b43d591fca4ab1c642e9874ca4a70d141ec83b0a3eb038c8fa488191021cfa447c891111e47428f6c0e923d9494627180c8a46f038491b524f845618f413a524d90da1eaa925c79d0ecb21b43b2524982e607fa923c05d016a48940ad47e391221f8a18dc7b3245e0c6a3b6c87f0ed949168fc831aa2831bdc39f914110c9490e91f874ca4831c1c8e8923f8e7e45044474887910e1cfa91ec0510139488e91187aaa477084c205523580be48d23c0c6950f0148e612d82dca46f0204023809c8ee71dcc05a47ff90da1ffa91ac22b04e148ce207855d08911e0661b869f18751d5e0bb91f6831b01240c6475380ba035c0bb80b50ede1dcc3a987570ec61e04918c06d0006054a917c87f0f8948b6043922b89ba03223e5c7cb016948a64368780a44f036c1fe91faa44b1e04911c86d0ee51f2e3ba917d02a51d6e3ad87caa3eb02040e591f48efb21f43be520980ba00ec06a817323ef01b405a91f70ec51e2e42a878a8f4f48243d3522183c6054a03ac06300e9487e1fe8318a43b21f43d3478790fe1e1a90dc787243321fc3b852178f32080290ac05f07fa09bc0ff87a710fa1e62909c1ff016a48468fb8798a41f03fc0b247838f0621543d6520d82a601b4905c77d241321f43b151ff810a47fa903c75b0f5d4816185838ca407224c425c885109548063d780b50eb61dda8ffc307056547f6115826ea3f70c648fcc0b50f8647de43e876ea3eb013c04e51f381760fa28f8c89710bf1b443afc75f10bd47be2e7860ca3db02ec075840b07c947ae387874b226344c439951e989e212ea8f3c25f06cd479618783e4a32f13fc3329196a3c717242a751e18b161cda8efc23904761c123b0c76110f147760f785eea3b70cdc8e451d980e6066a8ebc1f50bdd47560b0838ca3a71c443318732a3a31c3c3a651cf8cee1d0a3e7c8850f9d473609791c4a39703c411051c983de102a8e3c71d088e157a8e2c34906d1470e1f291c1818e179a8dfc7270e6d46f68d885eea37708d401951b98bde1c242918837103e14f28dbc7250b261cda8dac71b0e9946ce09e8550a36320744428834a35f149c2c691ad8b9604c42a85179911e22443e647d18e7e45e43e851ab8b7e1d0a87cc697088e43e28d4c791103f21d440f51a78e461cd28d2c2130c21468e2af91a19036209e4488826867721d43e8432b86760cac064519f8e4205442b0519d860a0ac28cdc7490d9e4666447889110b1465e39991958bda147e4398875106d145628a80bd0a3d464e31391918e82153a8c7c7090a4614ea8c6c019005e10f28c5c307056146262bb8571021d461e2e2821ca30b3a1c2318e7ca3070c6c3d3887d0f851fb643e87eca30302f410e517f80d211543948452831b018c074818d00e92006400917d90aa1e0a8bdc0c1018a00ca8bcc875110d08d611982350e0915fe394857f00d2139422a517780d21394229516780c603c48b351758dba1b94181917389de03228b8c5c5098145be37c86ff0b0145b63918738a2d703a40c3821ca2d303a40319167832601d28b2c18101fe050a8b1c5c50989458605c8220a2bf1a3c3a1515d8bfe456e270851ca2b303bc19e45858b0a1bec2bf515784be18ba8aac4df22a701a42088454a2a3137c28e514f80c603b403a514d89be114a8a5c5310a661c0c8a4c367228f09a48a2c2570065450e2e68742a2832244440513f86120aca157c237055d44f6164913b8e7e1eec4308888a2731a3c89bc5c50e8544d638186fb04fe0e32899c64f224544c6437912f9122223a896c52b0a5a00ca895d12b0cfa097c654512b84b6097c5e751298d020c5c36b5127868a0f3c892c3b9075d448e11b83050509448627c9118a23f19fc24c511d862e1a0416447338e0e1cca88dc4fb09fe360a88cc44708e1) (q (ReplayFast.packedGroup 6 0xefc4ee539b93ba0ef41dd894512fe04bc468839b136a4e6612c9332a72f13f451193958b7e49e29c9c4fd272319fc24e53498c3a4d229c7c84711014e3629e853b022210949c5c1d9098a07bc27885f4a71314a42d85387877a27729c2c6850e854e0e18b82caa70304740df537f91a204dc4bf537d8662102a9bdc3b50fc61e329bbd37711014de6440834326ef1f8c1da5261a4c21cca9bac34307694dce3428a7aa6df01fc03c936e909b21cc4265371865a10129b7c4fd09394db60f78408a6d701ec03c83c503ee06f29b4c4e10a2603221dbc72d136a1c3403d807d13ba0d141ec83b70fd6226c3a5869514e94d9e1a283d9076d4d9618383e89007017c40187ff240e1dcc9b1c00904e14d8603f84d50edd4d7e2df85b6a00f21143e0479b83fe1e6c0474f8f80a6027a7c6cf8d03c64d7a7c6cf8f1f1a07ac8034f8f83d207940f68f8ea64f03c4993535f83ce07947de535d81e24ae2400c05d0aba21b4400815aa6b70bac1fa87770fe60f729acc5c703b13dbe8018f6f03623c229abc047013d4d562f2852f0b614d4e08381a8a6a31a3c261534f817a02ec35b534d86ea054a9a5c10d03514d2630d8032a68f14bc2dd85df0b614d1608081c303510aae15d822905554d0e06385188c9719143258704a683172c3a1533f883a106c382521b80fa0bc490d533da50e10f299dc4df08a94ce6293854ea66f1be439a533589da1152999c34906cd4cc62e69278a65f073c3a1532d873e284297ac2ef045601f402f8773249a4bd2995c37323f94ca603280c88db71b6c3a153278bfe0882992c5c90e8506861d681e503414c8e18092baa6431a1c8a1531f8286052c0818366a63b03ac03a531b8d0e1d0a98cc0ff02d94c5e02c843ca62b019496c53138c621152988c167005e114a3cdc76d0f354c3e98083aea5f313bc97c530d8822114a355c2e90c721b1c3555173861e45ca925c78304e508069258200a5db4bb48fe530b86ee4882984c343075d4c1e24b8090a2e31a2c8b853058aee114a981c4df0a2d4c063f18880a5ff10442b38452a5fb104421e518385d218e4363918304e14bee2ae815aa42f1dbc90b52f9861e1ae28a2c12722894bde208845aa5eb09bc1b783e0a5e713b48a952f181fe0592977c7f90e7d4bb63d687df07494bae187831b89da0322155c2e706360aaa974c37725cf47f43c19220a5cb20b437b52e387d60f82970c1db035a00e490752bf81ce12cc050529982fa01b294bc04b25814a261d088aaa50f105c20a8704a49f014416c84b9014148ce16c8742a44701b49059220896b12d43a15215a47e1d22904c86b240320ec2f6518781e2145a88fc81910d544760258074a10b05cc910438f85724b5a1c3c3870dfa0e3a448c4652109223606d92149117017c900488980be488a442c04900e9220e0ee92088aff15fc2c0487f85d64a1a43ec07f252d21d6030924e90db134c91948698b9a461a430c069257d215e0ee929890ab0774944406d80b601b20d0c07b034109be02f826e855701f415541a380f6068a0d2c07b0349023e03c808e88930184224427580be09d2138c05f04e109ce02f827282b701740ad415580ba05520abc05d02ad056602e815882a701740a9447f80fe11fa048c0790121213e27e911e86c71c2c1b1453f8e1214fa2a0c7090a8114f6384853c855b01f4156448180fe120229dc7090a75210e1e1911c907b21d4421482b90ea20aa404c8751011204e44288688ff7221440947b9910a1ee23c7c8850f1d1f7643687dc8ef721b43bd476f90fa1dba3a8c87d0ea11fe63fd87f88fd71fec3f547d78ff61f5a3dfc7fb0f7d1e5e3fd8796907720f441d482d907a20b2411c83d1045206641e88188f2b20f43ca484990c2213a422c8611089205e430881690172184405475d91221d72423c8911091210644888408feb1fd442b48318fea211a3f0c8310fc11e9641887a4905f215441747df90aa1f7a3cfc8550f3d1d5643f87548f4721fc3d1473f911a1cfa435c88b0e7d21a6441873e90cb222439f46f790d61bda3e0c8690ded1d7643286f685f71f0417d40138eba004a3acc75900251d563aa80128ea31d44009520f81aa016c90752df875a079417883dca3fb017c8fe522181f6017491051e18e4a47828cec0852339462e042918aa29b01a48a6515181da45428aec0f122b9029604080a481430204050513380ce44ca244c08709110a160338284856f021415b42b1810a0ac2159c08505650abe04282ae856b021415a445580d211520b2c06502c905ae032816a82db01940b6409f8102027a04ec0810139028e04080a282d301940b4416780ca059a0d4c0830351115e034845688b301a422c445380d2114a8bbc41922ed4b760269168a247019c89152db808e038403a52d9861e494293cc68b0e85483e93c806c9e9301940c0920e8f7721843dd4edd9dba06bc0d68eac9dbb3b740d88f48a5af0bac06d83f5063148be1b992568f6748bc3d952d5804200bc22a52d38c0e1472968c5fd04394b3e2fe821e88b701a422d52cd8bce4b2e29785b6a51b03c428c47f390621fca92bc2f500be079492b928c8fdf0ddc90647ab8f5621b43f7480f8fea203a931c3d317a51ebe00992630f5d4b2604192baa58f0574087513f810a44fa962c04d229d4b0e18486baa553017c95452c181d2) (ReplayFast.packedGroup 6 0x1c9439a4a758e3211742af49458b821d0c9d78a7b00f201f433b868d20162514429884914ea1efc44b869527d24e1c16553e9846a2a0c18883171416101439a83cd0e1a1d2a9e5c5290a9d4ebe2e0938492ff0ee49d7489f8832115224dc89f093616f451c489f913e4f2c530489f913e01dc9f493f7128a25fc1e583c3121e282c10993f98c22182c2059323080d4fde9f493a18d1a1d0a4bfc23515061ce49f4897f0df64e843a1854f201628e442493f58e1221929f4c5c3093628e2946c54f0df61cda4bfc97f251a10d451c528d92fe4a344a2868f27d14a364bf843514724e849c38425251a4fce08893f18e124fbe9ee854094471a14372497f884a288c946897f0a9a4fbc3a1497f94464a34212811100fe01e451c93f112fe127a9f8c815103e15029f7c07f00f219dc80593b5093d4f2e9e58742a7d721943af86d6a51b4a3453093cb27d54fb63dc885aa7d74f6451c93e989361d0a9f3c0e701414f9602984ab27c7104c21e53e18df218a2946d3d91472126c9468742a7bf1c0431653dd904621aa946d3d91472126c03f80790cee1a2c5118429093e205440f918f0d0a293c2ef93470c12182c26e928c8937126c2dd8a60893708d4541807f00f216fc51184f90852126c40a881f231e293c9edc7250e6d4f662de85290aa14ede291881d0a754ea633c93a8a76314a42aa53af87a60eca4dac07900fa4e0a11ac9b510e2212c11a900b80fe01f433b93b0846b08d4805538b84ca0daa4bfc67b14e908d64da88710ff608d49db8a39275e25fc2148a2292ff4ebc21289b5046a4f2c43c883b0b7e25fc9c38945273e026c9c5497f936a21c4383881312fe25149d0c67d14e925fe4da887100f608d43fd93b7147216fc9e58879107620743f2878f00fa25fc487809b27424e324bfc07b00f206fc08e897f278f09941b653afa7964ebc8d58a22a7831a443a453af936a21c43fd807f00f24eba9dbc07f00f214a42de8555084a10d451193af89f2126a9cbc4350aa926d638793c114c21ccc3328a7b0d0a4edc5058337279a1b9427193d504a64ebc02c84f1046a4f144bf8425278e234444f807700fe01e44da8a39086a44b4511939709364f5e3fd8834936b1c3c9e08a610e66199453d8685276e282c19b86e509e24ebc21293d7103620cc8c7853b0bda293c29085cf13694f5e38793c114c21ccc3328a7b0d0a4edc50593cd0d2244bc3a485cf0ba6293c29789b4a7ab0a4418686baa76f08d49db49b58e1e1ccc3328a7b0d0a4ebc9e388d1046a4f1419b897f0dca0e548aa89b527a705849e8c72d0b0d4f3e396838aa79b0cdc36f53cb80fe01f433b868b0d0a288c53d8a7526de4ed49d453afa75e29d29e4c5270aa54f1e11a83a112fe4f1612f836ca787173c3a453c18e1e1ccc3328a7b277f1a144ee53bd90ca212433944158dfe18a43138059082a10f29ddc5270aa14ede1cf839912fe47144da53b386920daa9d7c62f0486189c309807f00f201f48ab825b12fe25141e3867d059a19cc42387b6a6e710d431651458e5a05841c54235846a4dcc8a2870700fe01f49d98881108e4eba9d9c68d270e25129d8c68514f64ebe53a93a98d2a19c28a2c677046b08d4805ca6113bb16ec3a145438426101a11ac111201628e411a88350fca207429e86f513ba1cf42a149dda01628e40888235106a207429e86f3109601fc03e939a846b04448058a3900fe01f411a88710fca2074425853d0de61bd49d4854380f601f44ee4235a01628e42a185ed0ba6293c2e785f503de04449d7870f0e66451446893b30a7a15043798425276e08d409993b112fd0ede3ca886a846b08d4091810102be040c4bf85b3073e0e543a08a0b136a18bc205872d050e0e3211ac89f00ee00cc30e86270c561a1411a83b714f54ede21293b70b621d049dcc61b0c4d4ede03f807900fa121453a8a230cf6127433993b5908e20428a2c89f00ee07d41cd83a1121e26d44bf85c10e5a0d2409c83670b621c142109144a76720943cb870f0e66150c2fa81ef022201ec03c93b112fe04bc487939d037d4ec61cf8a0b0cca4e9453d53af8a4214bc29e8a4f274f20742e993a6a01714a480553a7906a17b2805c543022201ec03c900b275e243c0fa88d1026e25fc1e481bf0f2e20fc9cbc5ed072a173c2e989b5149e4dfe39681610b1a1602805c543022201ec03c93a70f2e20fc2fa4543a72e28e438785430e6621c443c878f10764ec49bf900aa7634e5c51c878f022201ec03c85eb274f06e4805d3af121d150e9cb8a3900f211a49d385cf0bd6150c2de85290b6616c42a5900b268a3b82805c41300ae071c255809f017a12222a1c4f1113e01dc03d807f0b7a402c2a185b30b62040427f84f914f6288c34384c5090a189c02793ad8c3a00ca9d3d3971472044403d8079275e243c9d3937f03724eb441953a78f1a1e5c897883f274d4ebe09e813112fe0e84468537f822201ec03c81bf23ae0f249bf53a7a74e17ba805d0e7201616bc2a753ada25e4e9a9d5c81f0a794ea639e939aa74f07bc387874d079a0fcc2038a0aa73719cc53a5397822201ec03e939b272e21c43f2881d0a7a4e8637a89dd876a27729cbc1110e1e01ec03c8733274206fc48785c1272d4e9619b840aa72f4e5c9b98742a7470c1c1f253a18f22207c2348540a7374e6c9cfc90f273b))) (q (ReplayFast.packedGroup 6 0x3c8c74c81af1e4937463908151023217c62b091a10a79146e3eb8824892b14a42db448f9bae02fca229459092a146c1f4802702ca05b48db891f091e51cc041802702ca3b640c49004891f009c0b28dd1077e271c0b680870102020c297934726be16e453994731462173c7b794470e36490c8da848f113220ec2f84dd78a361254a2c9445004e05940b680bf07c23d148db891f1ba2287448f83bf016e021c041852f268e4d7c6eb85b9044229cc51888931132173c0fb8813107617c424790289baf021c041852f0b72173c8da4dd18102020c384870b1ba237645228995036204dc6eb4f45804e05940b691b7138d146e24a9445004e05940b68f450b26146a7a2d445004e05b424a8f44a8fb0a8c547546f90ca1d7c36742df8d120b7aa29c8490fcd404e42f88649e8b4f6c28dc3d9138d1256a2c9445092a520c28d901328a60f3480894731e89514ea4183bf079a1c1c808947328e23ff4a37873f0fd60ed415183d91251404e24a83cd2026406619b84049e8b009c0b6808701063d1279ac081010a020c7648fe503663cd2809d445202212527f3c8490cdd146e24a8fe7288a146ca3e901187b20f4c4d0451b81023f9c3a0808505be514c28d4ffd87b226ea28dc085010e030405f86b7004e05b404080830a5e4d1c2df85b90a3615ac8088ed31ffa4064809866b0922289aa29c02702da5114a2c849529060f34043808328a651cc7a2cf450a5e15ac2dc54539fce1d04042808128a60b82a42c6190e09514e12c9452a9070f644794f37a71e19ba24acfe728b2511424a8f370e821c1c04080852906239c19682dea90723cc1a29481a8f62452a3fd23f0e9551f63a08081010a0cc416f547b877a4c3a79bc495288a02fc1f48f36a8f321943af86d2a8ef19e433f8a26a8eb249433e8988a8e351c45448681129551c633c867d129d3cde79b9471080a0cb419b9475072a519c4945475931e1a0449254739e92101aa38c3bf0e0e009c0b680870106204c449852f0b72173c8e8546384b20b8224ac0bf07c21254a2c88f3004e05b405b808728c63b649a38220a8c702fc1f0849528b223cc4d0802702ca05b40438f49030a4d1c4d881f720591256a2c9463017e0f847f39445004e05b4043808101060efc29785b90b7e173c2b5839913e63c34868849524813b6604080831d973b64765546f867e0d141a1836912b53f9e013946102d93d160408085075a3be40d88f629db3511c7a281b11db13b2e7658fe6a8db0a34205546ba39e1cfaa34c25f0529519e33e89baa8cb14742605463873223eaa30c08701064b2aa2cd45928ad517e105945d8b820752a2dc20b080d516604080830e8207547a481d6a8af17043a154558102020c2e3820d03a9514ea2989a1073e256aa29c399072a2592a28c9c7143a513e1c88994a89b1d8429e4ed1836606b47685445817e0fa4a22544b86221b4a9d5d3ab110d51269ee853aa88b2664013816d02ca51148db89ef072a257c79bc4071e924f12765cf3703663b2aa23c1ad035e3a9a770c1b11dc15116013816502da51148db89eea88b272c1cc8998a887014c050515382c2149c2a785810b0613ac8a954418cfa1a7c409889328554c3e33e82a3261d08f611e823f0e0950fe41a85eea87b01f417387768ffb134420784490ffa1202a1dc5fd0bcd146e079851aa8731354207863d089150de07d9224a86b1224a19c5bf0f2150c603f84d30edd50be17a81ed0ee550b6099836ca8571c5c3a5542989da1162447c88f10dd509e2988575083a1c12a0fc065283d46ce2e385890a4e46caa12c491091a3aa2a11c6d128431d7c43b4013901e004aa0fc0690b09507607880e31d5d3f262358fc8a83701540a354198c9e0a12a0bc83b10d5505604283070191504e2e081d6a82303e407d8e9aa44b0174912540f80b200ca3d9c72b0e090aa617383190f660aa2a06c6c90639502e083816ca813159ca03c4eb08b1227e272889e85af0b5ca02c0e50141500e1518695214950062e6809b03b14e7e9cf840aa7ff0fe480553fd8b361cea932c3cd24c94fe610b85c327f14e7e9918610a73b085c505539b8b8e4e829c3cb7d078a34127d4c3751f5146f6291853c949f148c52751a98a46174c8de853ca017174c92a8a838bde298641d8898949f495429e881f112928e61058a0b865a102a4a2c5c30e85243e2e1854e91a31c9c39a47918a5e16ca0a5c101035105160a58019028908d64a2890f273a08d224dc6950e9508d624d823510a1126e9cf8791046b126c3ca8079128a243c03d81bd037e20ec4168823046a2a0c5058a6103ea23442cc859327fa28e2505c945121e08d454185950b3628e408c88d08f234e6c51c87090f224e7c4354791a73628e444c849b0e7a25144878235150601ec03c879114c2166c2c788d1149e046429181bf107f46a429e47918e7a25144878235150601ec03c879126d606fc0de8a0b023207bc4688593270d1e464a2890f046a2a0c3c88797103e20ac41f900b03ea23442c993fd949e29d62e98523231e29d42f6500b8f2e20fc11a8a830bde174c805539b928a243c11a8a8300f601e49cd873d093616542c5859914c2293c46885d303ea475c0de93fb8f1e20d29cdd39f10d601fc03e86e927354e7e4a2939ea7ef09941b353e98dfe189a9c3ca4f24be4952805ca4f14f7) (q (ReplayFast.packedGroup 6 0x2a841cf8a9aa97b02f405d86baa427077c1f99212a9770fc418e54b980ba07ac3bb54b788421c120c0c18102cd52d61778274a96707a40ad54b18b7e120c9aa54af87462baa287c2190a1e1832a56c4e908421222a55c19f08fa16d2462c39f192d228e45188c5023a22b2480d4ab11d2046c48054ab8232045c4b654a980ca059c01380c8a94f1c4439954a58a4e528e3968704a9430584396949ca93f171c306549d8a5e16c444f8586a9371c3c3995499879652629f1c6290c4e01649f154998d060234a4bc865102e1282a4ac72d0af9524e1a6812b06d5447e88f884ea9031a4c30a866ca8fb05fc2fa54678b2e4f627d7c0530149375e088836c9ba30c443684a3d808a02040428a3d065a0b6a51ec25b0089275e02289ab8102021434694629277166439b4045808a266449d89ef072a26ac4af49d38102020c10581d09357097c1b387030e02021c04186290e8216da49dc04512761cd41d4c7250751252e40d88270ac124ee4cc848f010e0204013801701063c8ca3988f713ae24ec2ca859b13a6050c6e888bc927751cc4eb89ab1332123c06080bf0e6e1c8c4ef86bb07d2278c34f811302a222f41dac217080d044e7e083731f5d0116247804502263c8c1da9473135628f449f893b0e6e519c4a5493b91ce021c0408027002e020c2ca859b028624ec4558dd18a4604640a88dd11bae173c30185b4a8cf123c06080bf0e46251c35d83e90d3e0f647e0917186ee41ea51ec9ab1e46123c05f8085147a245415183e907b23ec2529c087010245c251ec3d928ce0a8ca3980870106294c24a85bb0b6a16dc51e85cf0a421bec6e887370b36235aa33c9ab091e02fc04283e91f6141b608c91bc9f6341b41bb8fb0876b044c7918045076a030405f808512aa247ca338f6f152e0fa435b9481151d519e518808d28fa123c05f8081010a3ae41ba83e91de5044e24a8112a0ef172493c4fbd8e3e18548a04113876a044c0228a4512aa2a3c760c70911ff0d149524113822623fa75dc4fb0d9d26c64d88ec1091a3aea4d8c49109263f1a4d5c0bf0052469c14249a79f7a0ddc83b48ff87521cd244ec4fd24111d66435883b081b13e42f643a98182021c04186fb0543179c2dc4045876a0fac0438083138e24a41de946711fe26c424a89a70e1221ac4118113135601148de85cf022216d42dc85c10e0623cc1b4811d12b5044e05f80b728c246dc2e083e9043a101a022d467077a1c244358823113a021c04080770106148ca4381ef0a7614f4022811103a223cc0fa811d022606cc0d68f351d9e0ea4150840d0fc21d62a43d4170bdd520e9ee91bc91ff0ed447f89c6a8e7163c9ed48ff818202fc04380830b764d1c2da85b707d21bec39b943b080d0ed604380830e0e51cc1de83b511fe519c4d885bb268e16d42db89ab0b9e148437d86ff0e26521c4408813105a44bc438855f0e921ccc21f86370d22194c4db4f6f8b8a3dbaa2fc3371ffb085c20548ffa8e6517ca3988ff077a021c0419483144e1a0c2da8ffd1f69520e1ca868b2905523e897874aa9030f64a01545f868a1c1c952c3d928f523fea3983b511fe16ec2df890b068a1c1c2478081010a28840468a6505463ae41ba947a91ff517c79188ff13611bde37b88230a7523fe1cd88cc876b51cc1da948f11fe517c95281ef290e20ec2f785cf290152462e684c0a903021c041839b072a22c42da81cd27894a96040808328b923fea479487107623fc95281ef068a1c1c20383cd29014a9604380830bde173c2da48ffa90e20ec1a287410b7e23fc1ca949103de17d427884fd254a2462a48c707080e0f34a3d9482a8bf0204041945e9bb31a0c6ec548f877a1c1ca3388f310d620ec0408083291e07bca2e548f8bde173c7c9c5c1010e020c2da43b59f260ed424a89a6876b3e4ca39848f07693ed62e79240876b17a438380b7010202147da83b514793ed61cd83951f6a262446b948b826e4f127dac5e90e0e02dc040808507693e4ea39848f1f250ed61de867d26020ed27c9d487104614e40d580870102009c00b808501063e4c1aa811d029214f4290839513760a8c9af8ea3011a268a7c9d48710460ef4383948b0e7e1fac7c9895b278a097c08883670a821c04212862a9f27021c04285e90e0e02dc0408083076a2624a41825f0e820d9c38185b6876b0d140d583bd054651ec1da83751d723ed40d781b11f263c9c0c7821ca9072624a41825f291b1c041b3548b8cee1a0ca3894751bb20cdc8ab94898e8612bc3725487877a1c1c043808310d619dca3386830cfa37641ca94830dfe4d7aa41d489131151ce38389290e2a0d1424a893b2906239c1df8395124a51cc49c9487278a044429e881b10461d7443586130cee522612f8628a8e71c1ca2c886b104651cc08893c4a8e714f42a09473084a1d048ab5487810e020c290935ea9070204041839b072a22ac492820b025e0742a39c087010614842db4f6f8d0e3dbaa2cc67b1295511e12d82daa88b0204042833105bd3c8e04080831e4540a62e185892775401639f8797037d3dbe04380810a1a13027a2c2a31e6b021479a8f45035e06c47a14f459e6a02040428ea3035a3b5a791c5c7042607526ecc67d144d240e151866e892b021c04185bd0929231e4818dd9116204744634dd98232045c4b84903914a23b408d89029baf) (ReplayFast.packedGroup 6 0x486aa5dc2eb2975503606f940ca85f017ca1751538b1a454a90fc0db243d20060f58800aa1f13c4a88536f88ce543a983c0d3260d4d360f4934ca5c319fc9b7417982f24b8243fc0db10fd21f6268887c90eb0bcc43a486d80c221b2a9dc03f2a75520633c9480a8330c34a0c54e787aa46d24dac3bb136951662c594e6926f1a0ca2c42d3895a0b4c49b80a10036007415880c7091126d603d807d26e924de05d80bd056200c42444815902a24dc3428a86926f25a440a86850e1624dc4da868d0cee2534432807f00f201f43dd881710920b3424f867304861094309862aa5ff13ac97f49b5878e1a34342894c902b25a4ac495911029252627e85ec902b562403d807f129224dc38587410cee01e49b7849d14c613c440a861103de084cac589130e7e1e5c0de49498d1a5654ac495930e1619dc4a4913b13695656ac48a0eab270f045075591902e19dc4f0958f8e160eec432558d86221022ac5c3c912252056ac489370cee562c51d807f00f213ec214849d102a207c2a0918f023629442c888d4ab1756242ca8597151a0e8446a5589926e19dc03f807900fa4ea4428881909f61272ac3c213293d24de385867700fe01f434686850d1628945148937078e56169c793a8ab0744ec1655581823646f2abfc31108154a363a0928c92d355fc3458968aaff01fc03c86770d0a263427d849d1022211c4c38685131a55f603f807d275155ee1c389c2a5331c0432c40a986ee05dc07c80390152054c05780a70f4f09cc3d3806c815300e43c2917d240e1d9c13980a9253155e6381838ca63305ac98c819caaef039c051557585764b5aa5ac22b296955ce1dd83b9159155c602a8148a70f4e1c1dc83bf171155be1d1839f158d3fbe60e86811b3d3b861e483cb17a13b4e7698ee11fdd55b62e18550aad71cb43958456aa2311948705185aa224612a8bce912a23545ca885569823a293aab3c78302b1559611382f504dd4d5e0709356aac7012407f81830285558629485b2aabf1c14943955d8c4200ca898c70f22621d22aadc4112299556611b919caaaf0bd41b98888aaab05fc06a806caaa7171c74246b3845e0a12358c6b1018e1acaaa8c0530139553e70c81771e6155360268074a98718f4a61554b8b9a0762a97c0652a5e11842328fc6aa9317242aa55478a42161aaa2c227299512a6062802509521222aa1c44714bd505ea0b85f4aa8306ac0d446018c021d0a872c1dd01b648923cdc0cf0f353b4e0d981ad1da505560f5855d02a94386870846b08da43da870d0e108de439232dc1e90cb554fe01280150b7e151c21e553d8b7e1302a9dc1b3019e0242a9cc6272a6f1bfc2aa55358b4a168c2e485270aa954ce71d8e3f08ba38f2a98c06900c654c47368e7b08d23a02a98d50f1cee1174745552f80ca018c711952d88ba38a2a87c4632a1d54aea1086ceaa53008400a81490b2e0502a93c37910a954963458518aa4718643135521903a14faa8fc2a3224d547634b83d528551d863b08732aa371bf42c3551981ae0ba43b792250ec6000c036551788ca119c88655158456222a91ac2ef2469454e39691529d0b1a243a14e039d0a124c7015513804a0054345843c840308049454fd988ca3f62a88d0f308de43f2a87c45f1ce1543630c8628aa171bfc37c8582aa13008400a914302854a8640687a88cb70bd495046578cb61be432b55078b924eeaa82c03723ed3fa6a828fe903623b6aa82c1b3035a3b32a81c77d02a5540629393978b924e5aa1bc70f0e9138ce207847e9bf3078ca1b4df79bee37e40d88e329bef06cc0d68df6a9e353c44d654ff907646f42f781111d1f07bc0ca48b991721cd474794eea9fb1a1431354fb8a46471aa7cc1711c4953d603494f529ef11942358f70a9eb01a403194f39c2a11747094e1d80ca018c70e54f189fe26f2a77c06900c653b4880846f1cfd53b623284631d2953ae034806500c639fc0bb8fd0a9d3232c27f88d8a9cf1c94a72c06900ca149c2c14e8f818a1c942f3490d80c63a3a45cc73b121a22e270ecf251c3a05eca70c1751c1138760328f2500c6382e70e81711c153c960bf817d02ee3c92a69c2750f06056a51bc0c50172145c84691aa921b03142f385690e6922e651b88b9018a02e44868517264a423606280b90a3a1a1c28b490d80ca018c4864a37917205bc53d859e921b3f640bb8e88917322e42c9859911a2469c48694d3136524368d388d1018a164c2f380c300ce0194a71890d07ce269c51b871f088e423251bc3d51411243606285930bce538c2cc87350dfa1c3439194e1211a111c52f8a370bda20d4203881d0416063c8de890d06d204744be508d818a179c0338a47149a17b4419912f0e9218f431b908ca9c30f34a72844729c2291aa72d4e114bd538e034806700ca3f441bb907ea9c31c34a6fc9010e9922e606288cb11a222cc39a87250bce22e41e694de9173019c03289a707b222e2a6fd1b51203480444c48a39202228aa6ec8cf088e2322a6dc68d04ca53669ef8366a9af019c032834907195356032806329aa38a40ba8e3ea9ab05fc0bb8f9aa9a726b44d494cf1349534630c8658a5cb1c7497291c6a99f148c8e385ed299b209c41954cb85d2222a3f7c1770fdd53262b7818b02cd531e2e081d8a98b089ca61c2f704e153068bd845493c719ac4f154bf955e)))) (q (q (ReplayFast.packedGroup 6 0x198465357398cb2194c13e86b6ae6f32ac3879196ae6b2f341e18c70ae67199465457318cca327ab97d40b03295cb634a9130ae571a0c63f5729ae2a16dab93c0bd28855c96041808103ad5c8e38a871319855c8611181d4ae375c6cb8fc3eb2d6a0e441ce8aecae375ad4b8d8cccae3b13fc894571b87262c3a583cb0715ca0e746624b0787220e4c58356c987825b22b8cc9c32e2f0e4c46f5715886a5c4e2098488ae231a54a1b56e9872a5ba2b87c5990e753046608867b0cfa19e4609570d92021d22b85c86b0ba64802a95d52b29355b76b6e867d0cf230fab84d7090cf619f460a5709987a1a0c6c557078ba61c6490a57058e4624eab81c67d0cf22f8ab80c5d3120250dab7fc70f0d2e197c8cd56fd8e5609fcb7dc6190ca95be6393893aadef138c28e56f58cf219f461856f38d2e197c36756f1acbe0e541cf8cc4addf196432a84ed08a55bb61ca8be2add7174c89856e987422b92b73c68b2a451bb634a866d0dda1d2ab72c59322d95b8e33295b8adc313f4046849cadbf108431356dd9b921a0461e4d898ba6475a61dc4f9293130466088d890d0630eab6dc18f080d5b660fa9486982319fc3408c10ac33149cb0c56d78e224982b6ac04f01395b4e0b28586ada30e8458556cf87820f1c60156cd878e2d32b65c3c718015b261e38bfead8f0f5492a56198b165862b62c3c716a15b0e09885a2ad830f041e38c06ad7f1cac3108704acbf597c6b256bd809e039404e56bb87462b4ab5ccc6f07862f2ab5bcbc9078631b2b5ac39f072a0e8456e52618e0e4982b59c39319b15ac608881bea7f3165c9fc56af8c3a094c31456ad8d0a548ab55c39117c95aa63948704ad4f0e6c62155e1abc2322ab37c6852529480e34f966f240650aa8cad195293559a6b348b3b07862d5ab52c3c107920f1c5a055bb841a56ec63856a38c26189ab3cc7492cf217b2b50c11106c55a7e1cf8d5ead3b1a7c38b8748ad370d6c8a05699878621aab23d27b2c8d5a5e27486dcacff1714b3f569587322feab49c5d30e915a461cf8b78ad1f21dc422863e8ebb0d0438f875cad1b1c44626568b8c2a1a7caed53ad8c5e18a421c93aca4f749ec3725281a5021b9253ac83b105a208c53a56898e560e32b43c2430c5152562979494acbb1864395965ca8931c24a2456838e125a0c4355605ac0a0d8ab42c72d02c21602b41c8232b010cae195840aad030e7c5ea567f8a1a1822b3ec50d0db94ade19c92b6acf71cac39a567989e21a4436e567780a20292b3ac2170c1552de37e8734883f107ca5b5673aa1a195c14386e2ace3067c2d9566f8c2a1a7c336566d8cfa19ec5e1566b811a127ab34c3cb078a2f02b33c3c1078e2feab32c08d0599598e39f808d0f2e0702b17c08d10d6206424f561f80a2027aae2d61f191e57146a9561fac5e587ab30c4f10939597e1c88cf6acbb09fc32c565b865e48e2b2cc39119b13d3e9e8949502c216927a0cf411e9e06bc75b5657833e1e42b2ac4dd0911594e1e68404aca304749d5564f89f2505ab26c5d3290d592e20c84e50911592634f942aac8f13a435d55c587223392501d5c51405591618786e0ac8703cc204465d8e521972b20c4dd0c1158fe0fb9040ac7b0e84583563babce47aab14d481109a585228fc5ef0a3e1ccaadad6291add56b6ada95acabbf13fc2fa55a5ab4a31c2ac9d5932bbe58e650c8395133958de383870b132158d61dd8d0eac670f041dd8d10ac630e7c1d08b02ac5f0e7c1ca8cc0ac5b0e841cf8b0cac570cb41715629873a2cdab13c531006558961cc8c6eac47211c42c56218e360f543a5561f98d20e646235601ac0231b29c6c5cd10e221e440e883b2719587644c8748ab770e8c56a5511ab765442b0dc7290af95866392857ca52b108494a56178b2215f2b0ac65f294d584e1cf8d68a2f345e43a556118cca1ccab07c6190ca5583634b865f23d5582e1ea8c4eac130e7c6a65607848618b2b02c6f50a79580e078851cac030e6462555ff87920f045c955fd96ce0f1463a55fb89d21adaafcc6192bd957de12d862eabeb13fca0b55f38e2e1a5c3a455f183260872af7d1a719450b4614b82d1052957b63918652abd70bd43f755e98d2a1a7c6dc55e78d2a1a7c65255178a661c128c2d1852a2d5796299816327a1578e08e811b154157861cf8d4ea6334c640cd537587764dd2aefc39f2bbb0e444e152efa5de0ffaac8d59112c1576e223863e8ceb185434f8674abb3114c32e55d7829a1582aeac8230e2621e439955d38d2a47aaacac39f2b2957461cf8d58ab9f10e4133c2670c59573693895c6ab972eec08e8da2ab931c1c3848c8eab8f1a5ca1555c5873e29baae1c3c907822e2aae0c3bb07922dfaadfc63b226156f60fb9416ab770eec1e48b80ab73204c438949aab6f2d941df8c62a71f4ea433c938eab6b0f241e08b8eab671854569558bab1656c662a83bf16ad56bead783c907822e22ad7cb5b078a31a2ad6cb63078a31c2ad5c331080956a608e81f71e99569e0808148ab4b0e6462755a398e631441cc8cacab430474acfca41072a2692aced2710e95566e56c8ac907322b129bcc3bb26f156661dd83c907822dea9bdc34326f606faacbc709079204748025595872a3322ac9c961132256461cc8956ab170f141dc8b54ab131014110551198c20efc5b1521b83ca) (q (ReplayFast.packedGroup 6 0x102ac53c337306e083c9d2582b887660aac52c61d04aa18a2bffc7010df25ffac51c1d903aa0404a0d58a180ae051ac4fd46130c200cac4ecd9d0d3e3682c4dc0b9018a145abcbc72d2f2d626609092c6864b0b841718325056d625e341984589f25c2a134c269308947be27891ee92071854481537985464de2849c1d903aa049c849589585460b22c49c3b9177d62462ef8790b11f1a14b9a587b886614ac2aa57218d0619f46a155178e52545ab27c5b72127020c01950538d06593a826c0b72e413c06043987a9dcb3b948498f010586414a772cee505760b1477c4ee59dca0afc826526387aa498ac46c3d30761622ec1a94a2b11313842f357f7834e5fdaa51c52f29455d36bf5974cb10f4b342da5885acde1222c41c2a3075d6206c1b94bd0dbd4c1ea5e98368087010c983587f84620ad2aa7d54f02fa05c4715587d820e0592c3dc41300652fbe1e383bb17dd3f767ee85eb1f414c261dd9308b0f30c1c15b5877b08e2f42c3ac70306d161ce2aa90290aae1bec381852d225a165c1178167071961c637f862cab931c2cae457e58e325f92babd7570b6d61be18786bab0db13ac22a586b8ba62fb2c34c3bd24a5619e15182ccb0cb4cec99a86e2b0c3170429b81a730c2618ebbe85b6b0c31704bfe85b30912069c8bd58378dca60dc36f5845a28e60fcc2258278e5660d43825807b00e609ac2fcd330ba634aac2ec683059d616e423866eb0b31044c1f5857868651eac2ac5292ff9614ea208dbeb0a3354c1e98d22b09f0e34c26c10b0e09612e05d83e4b0930f4ca20584798ca0a8c6555845824e0da2888d10129da4442c21c72d2a2d5236a468628b083049c019583f86960d34019582b886660aac1ac34f306960f603380c32ff14afe02992beb077057c0ca58398a5e5ff2c1bc4e30a2d60d61a88032b067138428b58318d761b8ac17ce2f0aba3a02c16c5e709de1384371551980be5462c15c13d304160a60fd9824b04f34441ec8cccb04b13e42fa582387a60ee43a6927107656086a49836b069600cac0fc4f9292d6076396853306a21c12c0dc5cb225a00cc0948550b0330584b4285850a621152c0bc161070d6056097836cb02716949e9859cb0230f4c1dc959d0765603e3859378a5230f4c948580d841a183a813c3f107e6409a892c3d32249602e02b843d028e0d2494358099a0a0f64660580787aa0f4c65e5805820604143824223817a088ac01c7230cb160061a88388a6a317349a857ff87ca0e22bfec5c10b615fee1e995c6afe713e4bf957f980ca0f941c3539189f64e42bfbc5370b655fd633f9260afe710a487457f180a20282bf7c69523355f5ebeb8d50af7f5efc5e357ed95c20e4456657eb8e5219527e1cfc71c4611947e157e982ca160abf3d40b03a55ad61d18c70ad4f5ad4acdc7312b360e8cb5357358b8e1d0ab67d6cf2e695f9638b8daeafc702ec1f357e18822115abefc297223a0a42beec39517855f6e18083e6ab2b56541cc839f189d5656aca8c70afb31c4c93057d7873e3232a11c6952846526abeac6932bb55f4e1ce8c8eaaff55fc36857d18b361cdabe7c5cb0aa1594e19b9652af9b0e7459857cb8e521c14aaec61f2ab95f2631082790cb15f1e1d18ad0af8b10bc2aa57c3a4b61582aafc7292abd5f060f79486af7f0e7c5fe57bd87362b5abddc3a315615ee60a68386ae7b0bac06f91faa0935c6cb9e4fa3a0920ddc7d156abad56301abdbc45f0abd5ed63488656acb359646a357b38e5a4752b64c5310c3e5aa2b2fd65f19415966b2c8c82ad6f1a44337548f90561582417d48f10b1177605a882f0bb9552eb6496b6812f025caa557b18b164eea541ca830e995ebe088824306d55eb627e9416af5704c42cc8550af5301a418d4499a7ae1262bd3c8271101439e99f845a9e2310a487490e709223c42bd2c1d303aa013c0a3494b8a46252a390c7210ac15e8e05e85e6ad3319f4b4c548188fa5202bd0c39919e95e7e1cd8b1ea3d311f48f4579da8421b5aa3cc317078651e2b3cc835112659e2bcdc25f0c555e66a10949aaf2f14c4382579587e6490a809c31720254e9e9d3918eaf271cd439d87250b3d59e638c85d32cf15e462e995f2af1f20ec431578d88525122bc5c43d0c555e2618b86d0af0f1094a245785879a571a420c84110b15e0e1e6945aaf031a5438d8748aeff1a5490a577d89ce12223b0c7130ec2463abbdc429231d5bceb7994212c295de61c88d5caeef1864315577584164e92bb9c6852a195dc6342862eae57205c4104d739ae61a0c33d8be09ae7335433e8bd6983b35cc341867b183935ce6b9867d181159b6b36972b17995dbe0e981d701c60282bb6c01b006210f2bb5c04d05255da637794488f6718643d957678b9e5a726bfcd7f0cf619f46064d7f9afe1a0c617576584c218babb1c4310c595b06b608c7507862f427f7cfef0cf219f460f57618d024982bafc7150e22337abaec61d04a618b2badc71b0e955d661e39440ab375c6cacd575789ce179abaac31727d551960408087016e0304a3257538a465122ba8c39511655d3e0e9940b032d5d362298656ae9701940318198ae93018c0338296ae8f172c09885990aa21bec49d57458e0e204aba1cbc7078631aaba0c6150d2619bab9fc7150e263122b9ecad918a60e5c63a56c38a9e5b0c2aa573b8cca) (ReplayFast.packedGroup 6 0xdcc7d540fd8226019403187250e5a58dc07e89a51322270c1c988df0b1a46bc0cd941f123607bc2e783c90b7a473ca4349a581fa1ca439689a5022601940318395074226cc53788b2934b044c032806312fa2694537c58d283e173c0cd81ef24ba474a4d2c957073622b207ec06500c6008400a80fd134a29bc45681472a9d29be032806314cf008400a8a66934b03f44d28a6f1c193a361ca89b29c1b1cb403280631c1a066cba84e0d8e5a01940318021002a297cba84a6f8742269607e872d0e4a270c4d2974b2e2d26960328063004200540a4814712cf082c0cd40fd8e521cb4392870d0226031406180b900ce03f44c889c3150229041c988df12ce2694537818f274a2a4c35c851d0d2e13fc8444a6f8726237c033806500c60654105891b023a38342328a371eb126964e180c300d2019c0328fa706ea0fa483949679322270c1c988df018601a4032837706e6259c1f48fb692cf29044c880c300ca018c31e874b1126226440e883b12ce0654088854108c20fa4710496783de082c2fa891b08ba15a608e854081fb15a4394872d01fa255c089897d00ca018c0108015073622b48e98879107626940a4819503de60944b385bf03521e424d2c11312fa474c437912f073622b406280c30172019410593a513161ae428e86972c1a57cc1ba8fdc81fb044c394872d07d6031406180b900ca018c1ca83a11366269445991d310e221bc43c881d225e20ec53781ab04164e940ca89bd0d7253c428e81110d2e57cc7ee8e8d0bea14f407e926e94df26940328063004200540a488ef032a04740f785410bea1094a7a4a678336297e0cc820b0291280e39694d6935b0cdc14b49798b9e223a089c113119625e2089ca0314be01a40338113135a600cc554a0380ce018cc7d8a03135a044e089839514dd280e533806700c60a54089825f140625e2c01c06700ca550e38086f90719299e0338065070e0f340318297022629bc19b960d14cd291e1a491e69197019c03194688227044c45c85cf00d2019c032806300420054c019543148e1c94a2c941f0b0e164c38188cb02e205dc70691e7028d600e089806900ce01940318e1f1f4e119c7d65543822622e4061806900ce018c2ae88d1135a0dd4839980314be0a5c84083e70cc20cdc5334113b1ee0ddcc7e98f9119623444d6806700c60a5c06280c3017201a403283732a86147419b86d907ce195c0898fbf0c6e297aaa1c06900c646142c98a473006550ac7ec8d1135a019c0318297018601a40328fd306e63edc1f391a7066e297c3308a66b1f3019c03198f931f751a44bc58f9872663de46889aca89b513439958f585360b72c52c68906621b7ac01c61900d2019cc0157ab86221012affc68d2a6e18b2ab2c23d056d1ebe11387af2ac957f6aff95fca81b0bb4a06535181364d42bb2c5cb2f555a963429764acd35a94b3455cf8d1e573aafbc68d2bed4dce3459372b12316ecc4857f78b825fdabe8c68d31494f2e2de93ca830303fc0c0535b8e4e5f423e5c05d0f9522360ef935a897f0ba4446420181aa080225ec4bf0e8212f2c79c2eb0eee1d6ca5d58f18f5a1d9c036800504e137e603d8df8b1df012c8dd58ed84ca0b8ac75d1cf24c163a634286deb1cf04440ca58e580ae10f2c71c34d06d163860789250b1bf1a1437058dd99920e8c57458db8d0a18a2c6cc5972ad9635e1e1831707fd5fd632f97f4a5570c0c95558d58b2e59d2b51c1f70bdd4a0694086dca283221c40f853d28920d6c21296a32281634ec698dc90cfe362ac69c6790cf63632447c88f29350c8e17182e106460adac56c685315a634612f948ca09b020c040904cb19f020404384c2b19b020c04385b6b197227c99d84bab193058c2c1986d0b0162d6395827f3163058c1c65843b06a610ac56d3210db5629e0ae838cb1031bec37e810eb05b1a1421c9764afff1864b2746db8d0a4d0436d571b91c628741ce8994ade30e8c1cf88b0ac9f1cac13f96ee81c303840505593b07a564aaafc61b0866189a816d16903b11b6e34296af082a1b6cb56950d0c324bf413093e32e6a10f4208802b004a46341a9955f2ffa60b42f382870d5a195a36dd88f0db5409e81390b707fa40b236dc6850db66202b00d6f12c011b6e342964f0652629c2e08415315a60f4bff918d2d5e1b6c780843d0822566c14685b72ffa4b248c2564f8d0a1b6c1948339314e1054b5795930b825c6c313861b31626184b27571ba31a10f4780835300564a1c39793558b824d52acdc62f0c52186c21e5049a0925c6cacd58ad8d0a62042ce86db0d0a5abc19b8329315a189cbff861b2b26627ac58d88530c245eac56c3370652167436d8685082a5abc8c68025087a3c0430d8629050e62d41a992870ad25ff236dd88f0d0a5abc1309765009a0a6414a82ff050a0ce419b86290e02015c029801d002a005c2e098ad31621b6c22b8701230a1694c58859cb18f1a1421d9764ae5f5cbc0e857ff8c5e189c14397feb18b0e1c143862931871c0437c838ab183187412982770481627e2e0989eafcb1c3cbf258bf8c9a1c12c5ec21326b162ee0c88296804b0054012843cb1730f4c56d58b784f61aea97ec6852a1a186413f98ab04c24bf2c5ac5a50b3a62ce1f29816b1630584c57c3e5279d62b6064822303b14d569aa80c8b1571cac32c58a9841e))) (q (ReplayFast.packedGroup 6 0x4f84b5786290c5e184c38086190c36479c5d586b116be197c835839506c22dc47c58057006603fc1c6838b04d60f34320942b1f57211444b4f85879a5eaa7acc61517593c769f087349ceb1a545d64e4d866e5dcc37286df09c64f52716c387080645ac14b4e0da34e234453cd1230521293610584029433037c26691fa94131a543878407079a126c44b875f2afd27ee02c8f00938720d444985ed0d8a1d224d9ccfd1ad60e4465349a9810603c491549a7a26e087223fc40f09a2018403f81e30ef2203c23f49a581da018c95c499d810a0c14064496783d64bea4b0c0ed0bf660ca49dc5bd2ac122fe40e880691671a1c992426d84da0e4c1ce899c84db22cc1c888be815324ec13680a9018a179c011811312ce2584389811300ce01944d28387079a044c39885d324aa226441d85a300ca018c8ee8194934b0e54034806700ca018c4d99089032a07bc2f78837106621cc8978e4d2f6a1d224b0c06700ca018c2e989a912c22694c0189570736269c4568f590329259e49d826d015203142f380230226259c2e989a912c2174c44789a53006255c1cd88ad031e4e944d6c665131526a603380651c592696034806724aa2254439865923a625f24b0c0c300ce25841cc97f912ad259e0618067073e0e544b397f91339259e08983a1072a1c4c2e989672112063c9d291971379259e2e9806900ce01941c39803079a4954447889510e6196433291d300ce233c53c8337317524ee13680a9004625cc39880c50bce019c032859d0b460e7c1ca89fb13520e3492e8703135909b61368a5900461cd2486c393135109b608985d3015209b40b788b90b4524161c989c284db02a406285e70046044c061806700ca09b44828111149a22e448689c3070e0e341e68703149e0f94520925d0a9216ca486c7190222018ca71890d1482152c4d294df08ca117473a490d934a293a482c26d018a179c089806700ca018c0ca81ef120a38342f78833225e49541e689a52af524167ec811284db241408940a9818a179c089806500c609b40cc80a92a9e241646f88919f5622e2054c06500c6066403480672a9e3eac48690fb21163f7c7c290eb0151156e33f911e84db03142f38113004200542ad8149028e09b42e9890d00ca3f7c033908b02de018c0cd83770386072c80a8f1d019a00dc911426d804200542ad81470292044c0118973120a09b4032806311212416032806311722964448c39f12ce27ea2adc113018a179c01080150a5216f42d9855b121a2244482814111d249748b0963f12c124160328fdf235a070c49d88ac9123243445c85290b7a16cc08980651122241448d91ad03863f7c46f893b82e64102482c021002a06ac0a080b900ca018c0cd925d0441224648685290b7a16cc0cf811100ca018c0108015112206ac1e48141033607bc0dd93fb0bdd224629485bd0b66008444891ad035122460328fdf004200540a081c3038e410478e817303ba00dc1cf920e8ab714a406285e70b7a16cc0898023004200542e989730ab606ac0a0893b14b20e7c92e89fa8ab714a42e98905235a3eac1d0826d8e6e3832011c26d004622e4ac9426d804609b42ad8113149a2244393872513660e444b948918046156c4c88a590e5a57722adc113143222e43928a0884db008c2ad896104da044c39888911413174c4fd48918e5a58e22adc39f04da044c01195910e5a174c4b9426d8046019c032855b073e0e644ab872b070e09b44be455b80ce01944b08395133a1cac1c38a0904db0f34331888e81fb09b4320402381fa156c0118891072a03142f381130e624bb4946872ea5db1c3485583cd29de537a946c06900ce018c32b82970d220cdc8988665137949760328063004206a41058131032942ae0338065070d42261ca83a111653a361a183bb076139368e98e8c94ab59c40dd455b81fa156c526c5d30225156e0118891072a156c4d449ad8b7a16ca2adc06700ca0e1c1e680fd0e56293444880632c1a26b452a42d18a46157a011c11301fa25cc06285e70ba6156c01194eb1159008e0b7806700d241fc03180651fa20fac011837712ae4bb41c390ab05a2462a2adc11301fa25cc2e980c50bce2244033806500c6156c7268467111e38b61e689a5070e255a2adc70d00ca018c875897d0e56255c844855b1c5a119c4ab89a5111d43ae31e95bea11326948e883772f85224607e8113112226444b98fd98ba622e252fc37520e52246089889114be03f470680c50bce290452c806900ce0194844908b1fbe43ec87588931fb22074ac088dea1d71c343a6874906f218f44e1872b150142264488a5f01fa16727ecc06500c6224c44c881d29fd297e07e81131172297c03480631fb21d0c84695132a624384a87936f1fbb11848754fd98df21d04a9f862694bf1c9c4d9806500c6008400a83931f56297c98c4fab8ba623227d2c06900ce01947e08fa50c7a3eda7acc401052d224607e86fb022603142f38a6f0e8242344488e0d0e4e26cc1c985d3119216642d884a9251938362e98a58912303142f3811300ce018c45c8a591c1a111c540872b13863d641bb88911c993d6603280631fb238b2706c5d329d6174c1f5806900ce0194a718fd120fe270c1c383ab079a1f6492a89eb0efa4874449922123fa1f949ba4a6f8b7a1d0a4d9c5d313512696033806506ea) (q (ReplayFast.packedGroup 6 0x64bc728863714ed277e24780bf00520a1406080850d76389c83e992f0c7626dc1ec89deb25f39143358e50a0fb394c3358e6a9c4f02fc0148285010e398c7138e4b20fa0de44db592da6e20112c95c391143964a613f86590e020e22c93c94f15120a8c4f35925875a3982c91ca5b324314bc2dc591f9d0618e472455f982ea38f273cc0851caa021c73c8e830cd62a3cafc8a76a75b1a2c9d6591d806200bc1a9591b8d16189ac8cc259302954de2e484352a6e4dcac8bc67b10256456017853503524d7ac89c68f2285120e24185e10b61099e346843b04cd6446170990f81ca027ac86c61d04aa4dcac85c25905b964261e58812b20f2cc427e8b18b20b026c58c59038426182ac80c4b31f1d63fe648839f1aa963f61e99240b1f70e7c4bb58f99742046c5b358f7865209ec14b58e7a5561b72154c0df055162ee38d83d9077e51fac4ac4fb27d5610e2b39176b00b601401957f9871a613ca528166afbb0ef4c4a57d5809e0292be4c25b0d1a0b8abe1c25b0d1a18a2bdac0e904395eae2e484350a9d5d66c218032a55713bc95557518d0a1b72ba5c6612fa95cf602d805d00c23892b8bc74103a91d963b2928aae27149cb7fc72d02c2160ab20c7192f861d32b1fc5230e3249542e997c281c3165c2ab4047808e0382b1cc05127cd4dfe293937eabe340a42e1858900ae153a8d1d18f0a46468aaeec3d9068a0ebaae0c161033156fe384870b15995646345862eaaff040408285b2aaf7172c2aa556185ea09caa9fc7292f922d2401955319a160f64663552186120ada373c6790dce212433686ed0dd248fa373c89710ca1b9c3a554ff89be1162a77c27f052143c630480f10c15420e3848812a0fb43c483e8637210543c631d863921e13ce679c8eaaa57f247c48c96ff12213cfe7588f3f035e3d3279ccf47035e3ce2919d233257d53ae18786b6a9c71e7c3e454e182ea05fc715444580c211143b754d7847a0ac2a5bc4671f0d5036251940c8ecb1d9418c536d879a4db2a0fc10b02d9503626e9712a7c3023456153d588ca3cb297dc34507614bb60bd81ef1e4a53828fcc38108053b2603e807b1d910aa617691f9281908a611482bb05514b96018802f06a64a1a936c1dd24d94ae60ee817524db49b40a9528d80fa0b9c15d91faa4bb0b9c18e4a5f86ee297a915c68d0c4d483e56885d3159d47760838166a2c301240a3514189ca106422d50eb869201541b4508b80160044445504188265df280ac4db099e17b2803c68527993d6696d828e9e3b03fc0b44c138bc259042d84c0f981e32fc1cf8c44981f0e641ca8c6698130c4436b4b7f82c2066a49acc09182a2dfc6048c15126a2e2c5e18663181e1a14b568619072a2f5cb27955f25f924d66048c15126a1cb45eb8b8b2fb924d66048c1517162f0c49a89390cc619946078c132ee609841ca8bd7074209fc55c8e2d969260d4bd94c0b8d5a1952604cb8b17861cd439d872717ae302c604859907262ae2605c7350e4a302c3918c0f0e4e2f5c39d870d0df22e2c5e185231c5a30342cd8ab902a2046c33084471826158c34286271ceb20a421295209c5b1cd43928c0b0a462e2c5e1872717ae0d043918c0f0e1a1c2c2e992e514ea18ccb0e4b8b971630545d6c25f296e0d9a5c5cb8b181e197c6098bab84be1a14a464ba3b07e00cc09183689717097cbb98b7f8cca304a5a4c61f089e196220bc68504be5abc8ab862906d6105c02b812300652aa609e91c48f73090c99944218dfe16cc2db84212ef90b2638186fd0b010af65c587b905922aa415e8bb116fe2d245d74b7f866e4e9439d829901d257c25a4cbab17460cb45a486970cee234439a8b710dfa479c5af870b078e48fca1583d916fd2e8e20587350e760a6437c92dd0c550af65548bab0f7219dc5c587070d0a2ebc34b868d16922eb430a8ba3062210141e695c71126212c33782bd28812e8e32f942295531ee41648b8b15520cdc80c829104fa09fc1f44aa99716469c5d887070f720b24346861916922eb43118b71072a2d7c1b3833f254a2dfa311c27f0e562aa2164cb8b04be2d7c16491a717620e545b8827f0e561a143118aa9b156195427686b706060f7c20242c985921a145d742c99756097c5af870b05920f343468b492eb22eb2164c6971716097c5af8677080a0c441968b4915522ec432f8b7f05920a8c5d64aa9880a19dc80a8b7e8f733c743dc825f16bd1ee678e8b8b16fe57043dc8baf066e2aa45d891a711a22eac39a86e50dbe2dc439284e307b22e8ca14844704b6094c5a48bad30de0ad415190989737401c31f4aa984860e541d08b711552044c48583430e1e0cdc9e686e50d22138c5cd83cd07be1d2cc7080c9112603b43e7829706c60e04c734b9b8806638413d8e2c8f7357043dc8bb10e1e0e545b88e7504b6094c1308b490d0241041e68b9b04d609fc5d5865f0e1e585443b88451eb219025cdcbb107422aa41ca8b710e16242c0898387302e05745d180332abe2e6c835c52322814106387870b28fd40568d38bab0d2e0c444688b7107b2571c7efc8970ebe198436847b98e861ee453d8ba28f731c2c12d87350e762d2437c8681078e189c44384250a8e207c8c78b9a8593090c368885b0f72096c5a483c705913c7678e8b8a9fb313340f6973c9e3b3c745d8870f1216044c7268baf1cea) (ReplayFast.packedGroup 6 0x389c05f83e113be3b6279cc0371342389c79383a311493c9e76e88fb1da63cd276ed1c513ad3b4e4e589ab14220a8c4994ecf81020214a3149458d0a251246ec9cf0546289a46bc3cb077e26ac49648c39da63cfa455c495115522f6043808101063b747938feb03663b3a455c3551342005c013814711ba00dc040808303a2230c1d0937d114a235c4558f4511793c9e043808101063b7479d4f05878e239a46ec8dd006d3bfe2e48435319d237646e8ec78cca00da46ec3a111b93a0e1dd83c71259230e1cf83a1118539e61cf80369cc7037c1144e5dade2230c1d089649cb3376449b89349caf19eca244e5387724bba4d0c0b7134208742dd93a1134202dc10e85bb0e861a1405b89a1043608742dd8083010e16d4013989102ce16dc37d8703008a125437f85ff25a2005c0a1838b071a294c01b83cd004e059c72982890c46553c7264e538056005cbc54e4d91a6583446e49a19ca600dc72682131cae26841d188b69caf0e6c1cc88c29ca7170405f8e4d04260f9404180870b6e1c0c37d802728c2059c1c54e4d8b8238d2713c495003e02040158027002e00a40a181470b82424a707c9ab148e01124e3c393138d00de24a8036946303040158452806f383c7138a73010e020c01b85cf0ba6648a01bce0f151e00dc7138e350b7e291404380831462148429185b91c9a296a71ac0c1010e020cc434a31948a10fc0608a310cf638d42f38e4d8ace28c45228a73016e00ac00b843d26065fca71ac709010e020c2dc8f930a5e247c52d89ef0e320efcbd3855e9c1f00dc0158027002e00a48d394c0854b020404181d1010a0a947074e27806e030401580833122114a045c32f0dbd00de01b8a47011526de04380850106408c1d68fea854f020404280831d8e0eb476b408b817e00dc1538029050a022c0359468854f469c01b808b13de291c4e382a707524fdc0228955326228741e78a8f05460214233909887531bf43808652854f00dc52389ab138e27bc0228955143a0ef43488a8f054657749389620806f38d4b2e83a9006e287406080bf1c4e0ea4153447f865a5f2201bc47f006e0cbcc9941a384fe0a5a01bce352cba022c1d4895508fe02145428e4d006e2a3c4f782a303461b64233846f214d00de1d48a8512aa2a3c7268311050e26dc04583a9132a0f041f58e3506de02140418e53019a00dc233904b21523fe4b8d839d06c2488c7af81851f65394e30a867d010202141658ef50f6e18dcc2d4e4d81160ea45428a8f0c2a19f423f8685132a27bc15186df0d2219bc42987eb26120fc40428467212111fe1f58e350752030405f80b7010a2a5c23f8955067a0c5cb2e8a85151e1ad434989b7212d11fe71a868d04b6543423f4e4b8cf22a3a71ac3a9132a271c51e992a9bf7023425042df8102021416f49df87a6392a3dfc46721c10a960428f351e863c9c0b988a481f71a2ca32408b8116234407d41a3854a18e431b906e81f7068cc9980fb151e2a144aa86150cfa277c50e8e3513de0a8c6fd86850dbe1a4433788530f7e1fac726899526120a441f882432fb9393612f82909c6b277c50e81a33266255407d8a85151e030405f8081010a38d435a8a970d260c5c84b8f051cba0b0c14490569c6b068c07d80c1017e1a1435d86de93bf068cc99895501f62a1454780c1017e02144f782a313be068cc998955151e27bc15180fb150a030405f8081010a38d41448e450d6a2a5c34990971dfe0b148284e458d0a393271ac1a33266255454789ef054603ec06080bf1bf6389e35d90069bf703ec5428a8f018202fc04286b5152e1a4c152c2a5215d068e07d808b018202fc04281a311a20cdc1968a8f150a27bc35a8a9712aa0a8c3498e57215e0a2c152c63b20e1068e07d808b0102020c4688a8f150a11fc342832f12aa068c31487010df24ccc4f782a31bf60a2c1c6971b030e060c1524dfb818202fc04289df9caa18dc35d8e568347022c46880fb08fe0cbc4aa8a85151e0214143828d034626de15189ee914318ec741447f91a20a9e5428661152d0a9679a81d1123d03eeb2e808b811603ec30c82a52f860112152c6192f8602fc05b833d2ee6097c8d394508347395431d8e4481f7068cc98808b01f6030405f86bb1c4e277c73c41a38d1a020404281a281f7020404280fb0d1a068e12d82e081f702fc0148285010a0a3407d8bad138e2a3c4aa89ef091e64c402282a3143a0f3c7d840fb817e02dc022833d0d0a18a437c873528a103467f48f388117022cc9999308117021c0408077010a020ca23908f136e22844e38a8f143a123c4f7944f079e38d47298dfb1cc6396471082a5054e0344268840f03c603ec23f80b524321e2c04581a2936f423ca2389b7234e389c50649b7a11e030405f91a70d76389cc7489b69c4f02fc06086bb00520a14713991e936f02fc06086bb14fa26dc53b869507aa39aa4efc9df1c4e29daa27c08501063954c928e369c4f18ec713508fa11e0ea61d48734a88f020404294470089423e54789c7017e0214014992d143a64cc4aa944f050a0a24bb98a97062e27bc1e782a3211d513ec9689c70522287412f944eb26702040429446b26302fc02283e0a5331bf494c43a9810e020c37d907d075164be2f3907d8b7616da713c0bf01821aec7134e4b87aa2662713c0bf00520a140438e4b010a))))) (q (q (q (ReplayFast.packedGroup 6 0x3abc2b58a6589c2295e2fd85e69493453451fc56f1d6128d62bb8a338e8e3aca513d2b10b0d024e04981d894430ce437280ed0531287e50f8e7308ca43a250fc45d08c23a1a4bbc977143e0e841ce8d46943f319c1d18c82942b0ef41a2930e940f1a24197990a93f326841de83c318a927ce7a88f5d05763d9a4f3d53107aa0f4c65b4575a4c62f541ec8be68ae315c42ba91de93c739040bb8f9c93b3035492449cf8d660a624e5cd531726047463a49c1b06a4f3a4dbc9b713822d1408d8b3a9383045c08c8bc4936f2aec54c811d1561268e327942893430f041e383bb17cd26662e684ba931f55cc57783c1158d25ee0bf81771f2d25de58c8acb073e2c024b8d4251ee925ae4b58f7d09263aba4b5c497091a3ab24a7cee51186409c5a0494382e6056249fc0f90f9524b602b81488c0b18148c3491195562e7408d8b60920f62e456e48fba7821b7a47bce35019123ce385949891db3c949768e0a91cf119422e8e7691bb11a487948d79d12119c87a4669a8ea19a433e932c907f149cb5447f792d60e7c4f947b9934225c21f0c217080500de09e8036876f3a0c4af83bd12490b36212991a85971adcb7e40378b965c9200fc495003e26ac01b42a7825e5c9201bc01f076e0f8401b8707016e396447688d7107e0b3418882cb171624cc49688e7127e204c11089430fee07dcade83ff054e12444db42cb91da00dc1f0801f076e396446b883f059a0c4438382cb13e623ec0468ed32b050b2e01b8707110221943f187bb11ba1ee404682ca8f7323dc48a83992fba1ee447948dd944e273c46e97dd224e090c99989a2859700dc38388650f760b3c12182cb26660e644dd82a31331235e0978e78859b23b41db8e59006e021c041890711ae24fc166891111ed24fe0438083125a24462dd85b507a63ed246bc707017e021c04189f9139662442dd83e513fe16d42db88870e1e148c2e786fb0e0620ac2b09241029a0e2c80842cd91ae241c47683b71cb2007c01b8707017e021c041881310ca21ac44987bb102e1e542dd83e50b6a16dc2e78703122202341669241286e0f4c34889e32cc21b8a166c081010a3bcc77883f505992446c7e89ce859b0b34bd781c0920f007c01b88ed07c2020404289070486244447d88e707323b944798947276524461db8e59003e00dc38388ed102620d405b822101020214488893f1442281c53289d9011a0a8c77883fd1dad24fe00f83b711ae23b472c80370e0e204c41a89070486244405b822107c20204042893f03ee3c9c772894783220a62488cb8b1266250c485c1f73049241e1db88d711da396401b8707102620d4483893311ce250c0fb89470be9241e00f83b711ae23b472c80370e0e21943dd890b1222241c49fc93f128f13c4511493f8e0e505a488c01f076e396401b870711da21943dd80b70442021447d88f7122a0a8cbee83fd04be4072485ca2114ca2764485808d30cd241e0fb89f31da65992476c3b71cb2007c46b83e1006e275c8e6883f11da10141e687071026224c387874b0d2263a2476c33711af007c01b87071356383c5238665142a279c4e08a89129e0ee41a283cf261d20fe46b88f7077a239a1dbc9110b7e20fa00fc081004e005c041801f076e1254a2e8148907f020c04385b70dfe1bec9658037018202fc01584530d6e194c331866514f919a61cf8932876f007c1f083b7041a073471a43b7803e009c00b84950291007e01b8707010e020c33481ef128e007c4c78a3f1cb239e4455883f0a5e16e42e788ed076e521c4bd43b7810e020c29785b90b9e396401b8a571cb2125401b8707146a28841db894291db295c48548ab91560f2478248ab91da0f2c492483f806e07bc24a8947131e007c51f8e79107e3964455893f12ed22ae24a8907115624fc51948ab8e0e04744559483143d241e483893f8ba6295a455c11d27ba46f41db893e907f25ec51a8a491442242c4a18523023a20fc4554a578e0e521a51fc0b7288a3b724c7d3bf003f251c1f080371d8e263c00f8217073e285200fca2b151219ec24a8a3f03de1c1c535801f14ae148c1cf8a15041624641e49650803f28ac544867b003e021c01580170052020c297989f0b7224642e783c9290d3b761108e798102020ca0949479222020c04385bf0b6a02048ae868b2a7924462df8f6f1c690ede1db88aa917b13f42fa48ab878e023408e81c08cd3020404181d1006e22ac48888ed13123cd445e86690cd6251c4b29445124a0a8c4af49478e0e0f1491f894692234e94040808303a2125473c88fb142227e479a88bd07920474334866b1e8212544fc80370e0e29dc48896ac94ef030405f86ba93430e7c4fc49478e1e1d2c1e9895e91571254040808303a2030405f8ec7131e2a2448c8a3f1e6a22ac45e4911884a4fba455c66b023a3b721f0c0370102020c4d088ab07c229dc488898f1312389c32f81d1130223b430c8f352f860a8c49249119342389c4d58a7707c2268401b89df0cbe244412f89470e820dac38198cc9dbb1adc7a04a7787c200dc33289e6928f097ca8649118102020c0e8891114ee3d144a34ed98d163bfa4efc0810106074448c99271e690f864d0808101060f8471381d087c3268445580371c4e0f844768f3513be2594a22892512be0a8c4c449df874622c21f0c9a11c4e3b747938f39238a) (q (ReplayFast.packedGroup 6 0x3a744b08eaf24923ac40c58ef11d321dcc1bb83a48017136417b863d02de017c1258e9d0892002c00781551d662584757924920461dda0aac16f02aa3b4a931c30324a1454614586569f3b11bc75a496189c203b475885fb0a3a018c75a801f019225841948ea492c33ad47ce84e101da3ac42fd851d12c21a1c18886de9f3b018c27080ed003e032475885fb04963a7477885ff1d560c341848ea11d46179c31d92350ab215ac7ce8e988bff3ad493184111d5217fc931841908223ac42fd896122a21a1c2df84c2a4c713ac82b8452a4970de4ab39560a493036406e9218a47f007403a40d781b6035c90cce9d049637d28e6c2b11d451fd617687f4a33b035c945516788b23aaa8adc1771be943d60ba8e9ca1c3170c2aa50a989b2136c26a8eab21233accc218eac8ecb136c1458eb51d4a0bb436380db07fa52e43ad831c8d570dd475342af9bea3a9c1fa82eb01aa1aac74f876505720aec1578ea28feb1b1c18e46ab83de053475382871d4a100c0ca83f506ea2b720abc069003e0324a0a82e506160c047518ea11d4a08ac848827101ae1ec43fa846f0d563abc33581571d59426626f909388de3aba77fc4ed08b50bc61798eb705ce3a9480e82f094cb03bc994483188ca3aaa11dc23b0fdb382c75743a5800e054a11dc37504963a740ba81dd04763a8411382f504de1eb48be81590ab215745328eb2847703b41ba824b1d3a0fcc1e6814d21c23aa41458ea508060e94418823b31862f5415d919d1d450e9606d82eb06ea0fcc121817503ba0ae416d92d705361f1c3e187c924521f743f6879f24420e941ee81ff06ba4dea418c0db07e6077403082430c52556434284b11d461464263928c8ccf0dd474c424b9062092c87a8eaa8bff11a4757424b84963acc77f8eb0863717fc2f3424b849642a4753831b0e8e3ada18dc24b1d6a007c0748063061a0c6a125c0e91d42199c758819322b63aac8499169223a3a8c00e80351d3e08ac99a8631246a1ea43d1824b05764264752515b9d624b7487acea921c3117c75a46678cce20c696e8eb08d8b013496046679d623adc3628ea91d6a3a8431c80e90326438474f94c508be11a43d88eab1d5e20c426f86070cce145c3989534a1c3064c94b46c59d523ad435e86c51d5e3ac4303915108be3aaa854d0e11d6a42a47558e791d5e459c75850e1809a3ad48548e771d5542a603180e9003e0c2c06484df1d5e3ac496e84691d51429e9258158a1334b741469776a12f11b422a84111d51424e27680e900c6021418480c8a123007c31d86391d564bac75b508f9d6e1d1c837427583d201741bc80090ee6491c926800d04e90026003800929a541c603e822b299541be75990578ace3ac2828c1dd03be3a641c08ea6a03b01f43278eab00c23ad406580bd017602dc80e8df501da03a47c98eaf1d3a3a9426586cd05ce0aec922904b83c23acc811cef11d6140763278fe891070e040b6857182126132178c0eb1bea00ec0778e9d01e63abc06580bb03ba05cc80e8ea105e2132426585711d5a3aac142914106de1564036920b12850bc606580eb1bea03bc74e901d1d4205cc0ee803b00fa02f405d904b1d56408c142836f00da220c3b182f10efa3a9c0ac837b07061564873504b81d637d407984651d5d408e01880bd08a915c626484cb099a3ab47558eb30ae2450280ec1dd05de1fba808c16f02e6059474c4ff985ce0aec97187649e870c2c7a14feb8efa3fac1b783811d3205dc0ac4feba2663fa67558fb588ce3ad27d9c5ab060e0fa41bd8383267e1c14324986c9f631fbc7504f9d8f5a45f41bb81589f2f00341384f9380c603ac0644f7d88ca3abc7b3c5fb1d613d760798f391d5d3d460ef82eb0edd1fc61f981df00fa0bc405a92130fe206ac96f8f4583523a6a7a1c237056d3d0603e82f10ee5295e52b8eb09e7f02ac26584c9099a133c7558ead1d663adc043914125562e2c7524a5794fa37d4263816114ae3abc2658eab1e774c3479cc46b1d51295e53e8df5015602cc263816102de1e9c75584d714ae3aca3d3c36f261a53fc2298ea90c621cac99f803d06fe1e9c7504f3585d20bbc75292af1d453c9e5ce830f1d6d3c96943940e9e0b019c945806d1d3e00d4117803d00664a1c7544effa5ba3aa40c985fd1dfe3aac07492d11e0a11747574f0592c24c848ad4effa812159c8d385a29de307740ed8e991d36062c76ec56b23b93b5e1fe82049da729f474c4ec79cf250725cec4d7173a3aca744ce791d5d3a0e20083e69cf3119422e8df51d624b747544e7788be3aa272cc07d2a29390603e807f1d463ab426e94149c1f0bdc31e84d90d2209ac21f804b01da3ad432b823508be01d47548eb125ba062c74e8e9901b607741bb88889c17118c75a4b9d89a2132c7568eaf010e2692524c5ad1d59222e3638639044a01f40048ea323060c1c15c82b2844b0ba402f888b248a089411582b923163a8a0abc41909ca01a431c801f282a3a8c115923523061eb415d917d1d3e592c2518ea908da37d48a6911d149245fc2ac852f02de3a64c77837701ee055a5c5c4eb00d23ad400f8b8b26ba032475780e908de37d25c5ceb50c9e3a84318830f06121abc7538ea3246a49343e3915d1d5e1b34a5d4b01863a0ff474e4a6b94d605ac2b58eb094d729ac6fa8a7d83163ac2535c4651d62) (ReplayFast.packedGroup 6 0xbfc18082fd1d423a9c751845308aa156431894b304531e0ca5a4225804e21847c98ef11d5d079e008866683cb1e24926822b020f0de41374011844a004475b830d1d420c3c75383091d464cac11280111d6e041c74d830f1d4e0c2475183ad03ca03dc0afc15f0f51004611280111d4a0c0417e82ff1d4e3a8c75081e70f5208a43188373296908a60f387a9044a004475282ff1d420c0475382fd1d4608a4755837310e908a611280c725a9079e0838e9b044a004475283011d4e0bf475183ad03ca03dc0afc787034900460af8eab00223a8411280c7005e09f422a415f80223a840af8df500b6041c74d822506163a9c06b81e500f60bbc26c87770eb60fc406b87f51d69057e0838e9b044a0044750830b1d4e0c1475183ad1d4e092c74e83f501ae08a41448e9e8023035c0f28225018e041c74d807b05de00bc0f38eb309b600446fa815f1d564c4c06b8e591d460c1caab8ea682bf035c31e95451d3e382c7078eae8023079402f81071d3601ec17787730ffe1ddc903815f1d5618f4a618889002200141b7844923ee15640b7816a82bf0894063815f147e4c420afc02f02be114a0f3c02f03ce133c26c8eaf22a23aaa0f3c0d703ca079c75381e5020e3a6c03d8225018e00bc98291cc83cf035c4458eb483cb089406380bb020e3a6c0858021004e02c40f381db03ca3acc74e8ea722e6092c75b8df5070a3aac23284611efa3abc75498330c97128c9af438582ae3ad2112c1071d3600bc3c58a6b1d5608940f393051d65089601380210f1603243e48e9d283a192c75b8a651d4a1b2426780cb0d4a3a9c1c28ea1020e3a6c03d8ec704491f263258eb714661f228a8c57722993b1e5358eab0f1600bc98947c9820e3a6c0ed878b14d63aac0179313070a3a840838e9b00f60bbc01380210f16032406586a50f923a9a535d1511d5a192c75b802700421e2c06480cb070a3a840838e9b02160bbc017863d09b23b1c74e81db14d61eb28a8c6a51d4e45440b183e8a2a34624755864b1d6e135423e802700421e2c06480cb0d4a3a9c1c28ea1020e3a6c08582ef005e116c3189151325e3aca8c4c64b1d6e0e14750863d2311192e01380210f1603243528ea702160424017986f0d6e18c43258eab1d6a462475684890a22118c7575189804e00843c580c901961a9475383851d42041c74d82ef09a245447598a6b03b63b1c74e4a6b80f622241b78a6aa2a301ec0f387c9a53a22223c5c10702161e2c75584eb09ca16e23c5c7c91d5e00643c547c98f924abc75184c7017a1a9475383851d42041c74d82ef004e137c98a84e11d563adc759863d03ce39623e4c1070216492475784e109ba16e23c5c0bd08ca37d453e80748d4b1a943c581071d3600b496881e501ee0eb40d247ad891216fc2d946a58d4a3bfc0838e9b03ca0e14750805f00f6042c08482ef005e02d48a88eb30f5a132c2648eab1d5a15dc32591408f5b00bc084810b0d4a041c74d81e500f60bbc1c28ea100be3bfc05a80270042131c06491511d661f243d6802d1d5e507495d8e9d1d4a0fd418e86bd0d7218c491a92d0a2a3135c755864b26693bfe01080270196492406484e31d5d1a9601080271d6e1a9406592491dfe0322352ceb7020e3a6c0f283851d42017c03d82ef22a246243bb8773240e1ffc3528559146a3aac31e844900224aa2352c1071d3601ec17781e5070a3a8402f91890eee481c01786a50c7a115c75546a5870a3a8401682b71d4652d41b786a4a39b3aac31e9556a313042408384db09b213547598eab1d5a46248a051519d6e18c48a8872b0d4b041c74d83851d420bbc01682b71d460dcc352515182160424a424a338212041c01784db099e13647598eaf1d5646248a646a583ca017c03d83ad296a32e492686a50ee50e168a8827f22a20e047538021004e0e14065924901923abc27184e114663ada1c2c3851d5601840838e9b22a20e0475381e506de01ec17791cd1d6e47e475784cb0eee1fcc97583f31cf23a72975c02d25be4b8ea908ea2a3f3041c74d915106de0e0475383851d56473475b815d02c6008401398e109c63a7406483f301e603b48fc8df502fe2c242238b04a39b01840f2807b05de0084013802d09b21ddc3f9875b1c163abc77f80c9283a03cc74e8ea5243e0fcc15c92df23993bfe75784e114650e168a883811d4e042408583850e0a058c01786491dfe116c75b84eb146545460858109005a0a148a88eab25af19243288704a2a3042c084802d050a041c74d82ef22a14b4615b8ea2a2a34ac47da8eb709b2018421f807b0496454474e8ea51d6a076c1fe80db0eee1d6c3fa52c192ce054c0ad8eb30ab2179c75885fd21e94af675780ed08ce37d27dacfb51be91ad6010802701da4af2177c2ef0d6a3adc17992671d451ad635a84e309da3abc80ece0b1d551ad617782e50042009c01680c9056e3a8c1738ea50d6a40741d246b586721ad2958c647317d0bbe75082ef1d460b94957c02d056d4aae17b8eb709c63cd2811ce9d03ba4d340a98ea706de5f8a17ac1e900ba49243b180070ede0bd41758ea11d4a0a2c778cf9d1be93b4e01d83a5850e3a7a0aac4ed06063e4c007c01f1d69002e75082271d56530c3d687b1240e45f4402800b001e3acc2ae8ed2801f3a84755822729861eb48be924d09b20bdc0b7805f0496))) (q (ReplayFast.packedGroup 6 0x3a747528df502e643920d2c15b03423acc0f281a503ce004474c82ef01ee09bc74e81dd089109be1128e791d55057e1128eab04de3a8431e81a11d66056c0d281e700223a641778021004e057c0ee86671d39056e0f3826f1d420684759810f1d36004474c82ef01ee16b4756807f02b609cc75b830f1d4e07a494f427382b6043c74d81a11d6616b475681e704de3a841128eab00223a64177863d04ea1ff4753866b060e3a8a0adc0c703ce068475980111d3203dc053924901ae3abc752838506060bf40ad8eb71d461dfc40686a483cf09bc75081a11d66089475581e72492035c0d28eaf1d4a031c1c2830305fa3adc751863d296a4a8435241e7844a3aac0088e991d6215640d08eb30042009c0f381dd1d3a09cc333d35d1d1109ce063943a83cf004474c826f1d420ddc0088e991d6215640d08eb305de03dc13981e71d6e079433390f50f95079e1378ea1044a3aac177863d11120684759810f03ce3a6a139c1a11d66043c74d81e704de3a840088e9900ba0bbc3b9924d04e63adc18491fd1d4509ce1128eab05de18f4139426f83423acc13783051d460c3475b807d05de0bfc75280d700223a6402e830b1d4e07a43bc880f0d4b043c74d82251d5616b443e8eac84df1e1c137466789de50ea137c1a11d6608947558021004e3abc270878883cf01fc52441a58042009c06592490192138475741a1844a3aac0d08ea1034a035c752828b1f6906960878e9b034a079c1b7802d03423a84185828526ca3a8c03e863100223a640f582251d56157402e82ef01ee008491287791c162014757886d1d5a05d44d48e9c83cf068475081a50616004474c81eb044a3aac2ae82ef01ee079c923822980fa3d0c75141e7844a3aac77f8228834b068475082251d5600840138ea703ce0694065924901ae3abc752926305fe08a675b826f0c6e3ad20d2cea7044a3aac07b80111d32079c4b3922903423a840f5855d00ba0bbc9238f411d460c140f241a18d6a068475282251d56069475b863d0452004474c81eb0aba0bbc07b826f0012491a114c2251d56004474c80f705fa0c047518ea706f208a44b341a583423a940088e9903d60894755855d05de03dc1818eff03ca491c0d2836f06f23a747418ea683cb00b403e92d0834b068475283031dfe004474c81eb044a3aac2ae82ef01ee11220d0c0111d3207ac1128eab0aba0bbc07b80d7034237d41258e9d034a3adc0f2844982ea48920f2c02d00fa4b8a0d2c0d700223a640f582251d561574177863d02bd068606b80111d320bbc0f587ee82bf200c8458448821f0684753802702be3a940d2802103ca03240878ea1002208947558e990cce132c5ce941d1bea3a7494e88548ccf068475381a5253a057c75280d70ccd06860af8ea5021e3a840088e9906f206820afc15f1d6e043c75080111d32078c177802706063bfc0f28f930fde37d20f2c15f1d6e089475584e30fd906860d280d7021e3a8401681e503424b420f2c2251d56004474c8021004e131c26580c91d5e03b4a0e8df52a4e3a720d2c15f1d6e043c75080111d32078c17780f7061e0c247538ea3075a07940d2415f821e3a840088e9903c6089475582ef0c7a13643d4815f1d4a035c3c583790d4a3a9a0afc7a9044a3aac0878ea100223a640f180f705fa0c047518ea7075a0de40af88748f530894755810f1d4218f40088e990f520ddc13747a980223a640878ea106ee1e2e1128eab09b2004474c81e305de01ec0878ea10c7a2222137c2251d56004474c80f70042009c065924901923abc27084dd1d662004756410f844a3aac0088e9901ee0084013802d04de043c065924901ae3abc75282ff2546498c95d828509ba3adc759836f1d5a3ad431b8800821f067c137878b00223a64087830506160bfc7518ea71d4a0dd40d0410f8022067c137802d021d1e2e1128eab002200b426c8eb7061a043e14283510a6e043a333c0111d32078c03d82ef01ee1f2c3a98175243109be0cf8011044a09bc3c38eaf0cce0c2c1128eab0042009c27187898f123ad23c3c2252039199e3338eb48343089475580111d3201ec0f180f705de491c758855d1d661f2c0b7805d0eee1fcc3b8878703420eb496f81ab111a0fac9678e9c8ccf3a9c0cf82251d560044010802704de0c3433384c709961e2695e80c88ccf0044112819f04de0c3477f8e9903c601ec755805d05de03dc05a917d03ce259c75984ef258109bec4083a90ca61bfc0874225844a09bc0f38ea684df09bc3338ea104fa4a74112478389be3aba35ac01106ee3a62352c301060e3a9475180d71cb1199e0088e9906ee08921c2c0111d320084013838484df00bc1378454870b4c8c0798ea725460de4750426f844a0dbc0088e99005a031c14283771d41089611284eb1d66004474c84c703d6137c757924901ee0bbc2728ead00fe1f2c0b780bd003201d48ad422580223a64177802f0032114c22a85590c6209bc75782251bea092c35a80ed1d3a01d40ee827d02de429c7504225844a3a9401784530a66156422a80111d3203dc75885671d6607ac0ad917d02ee035c31880111d320bbcc788ea125ae193c0868eb71d36136c6fc426f805e114c8379249005e115431884530a6615640088e9905de03dc0f584cd248e01ec0048e9b1d42043496b422580223a6407b802f044a) (q (ReplayFast.packedGroup 6 0x684180807d246a3a9c92680091bea11b47548eb125fe42a4a178eb2847700246fa815f001237d417f801f10c2424a113c0091bea056c0af8009212e37d20adc0091bea119c84c8eaa82ab007c0048df5015b056c849400b91063a9a004ceb5003e018c0048ea501d602b49248eaf02b63adc00584df10c20c04194851d1d4e1d1c7b38eb280170024752828b1d423ad400f806301d6092c74e801100164ab47c98ea306023a9c1b983f324ae3a6ca6381a880173aac0048ea5051a3a7c1458ea11d6a007c03180ad24923abc0ad8eb70c7253143d88805002213742708ead1d6650e443685591d32002c0b340ad80123a941458ea11d6a018c11392ab05ee3abc75b81550159089e75a801f00123a9403182271d6e056c0aa80ad1d5d089e75a801f00123a941138f93098e0a2c750805f051a3a7c1258e9d0c725314926823b20961dca11dceb51d4218e4348807f046a3ab42728656844f0024752828b1d423ad41258e9d05ca0c0c18082fd1d6e3a9c751863903be3964102d0a91d61002675a801f04963a7403180d700123abc076820509be0324172823b1d6e089c1448ea100be18e41fe83ad0bfe1fd475987c70eb6136c92693630eed089e75a823b1d6e1b1c00f806300123abc076820509be032417280d70622092c74e8e9f044e3a844ce830b04fa100c75182db07fa0eb403e82bb055624bc92286a11801089e75a86c705ca035c1258e9d0c72089c1389183249a0aec3e38ea310fe0c1c753423b9d6a007c03180091d5e03b410284df01920c44186829104963a7475a801f00c6002475780ed040a137c064830f1d4e077c1fa830d1d420c24751822b002244740b78373245e09cc25f420580123abc07680d71d6a007c1258e9d00c63aac11d82051d6e138c064830d06120c3c7508ea31d4e01f411583f503be532c26884d71d5a3acc2d6922f1d3508161028eab00123abc75a824b1d3a1b1c1768e77258a05bc4b08eb303c21324a718448840b00247578eab04763ad42f4820502de4b1473b423b81da3ad400f80630c7618dc7508eb7061a4942102ceab040a3a640048eaf01da3ad400f8063063e08ec03e807f046a3a8c75684dd019226741848656863f135c4b08eb28477092c74e823b1d4e0fd4175806101da035c75a8f510f8613243fa86bd2dee3ada11dc06101da035c75a801f04963a740318e41262a3adc36382ed09b213243e287c3101a1dbc0f081db1d663a6c27085ad282a3ab443e8ea2840b035c188824b1d3a0ff41028ea708060c7c1448e9f04763ac218fcea706ea092c74e81dd029a3ad475083870c76267caab8443249508161258e9d03ba002475780ed01ae0c4475a80631c8208147508291255618ec1bb8e0f1e4e2222102c06301da390475a801f04963a7418589a501923acc27187651d6d002675a824b1d3a002475083fd070a3a640ee8175015a3ad436680d704963a742e882050f421d6c92e887f063e3a8c75382b9046e462a2e8c24b1d3a17ac2ff8eb2870b3ad453e83850159002675a801100123a642318eab29923ac2264c0d704962c02004ceb5001202b62318eaa8013092c74e81dd05d2017c75a86cd01ae0024758929309921334848400980fe3ab403e8ea3015a092c74e81dd05d2035c8bb889f0ab218c4004827506de4d94753444981ae3b5a1d6c24b20963a721c7d36508050e1600882a5947e059a137d4091d6108960f392a283ff3a8c75282a51d4e0fd40bf905103de0dbc06b805b00d6004420187f104fe08945778b09075a3a6c0d481ab03fe1e743d087dd0eb609bc1d542a585ce01f40bf905103de0dbc06b806b00220e041c1837b054a3a640ca875307fa0e14782827f11a50e16263836f0ec61d9c3be879f02b208142ac85e90ba2179c75942ef9d4a0ff40bf905106de035c0088085070a3a9c1c0838306f60bbc74c438584fe3a941c2823504ee09ec1fe817f20a207bc02d806b079a0bac20182b116120ae40ca8a57244d0e1613b827b07fa05fc1b782a51d4e0bac15882b9243e1f1c3ee83ab0cc63ad2152c3fd02fe41440f7836f01ae01ac008838107060dec74c819524621d6c3f083ab04de0a94177cf050ec61d9c3be879f24420abe4ec8273aa823a6a137c3fd01ae497432f8eb4844b295c0ca41e79d6a03cc84941e5a2aa3aa20d2c1e502cd06866fa815f1bea035c75283031d6e0c0475380d51d3a06840d281e583123ac20d2c011146a059a0d0ce9901ae3a9417f8ea106063adc31c83011d4e492475780a702ee492c2ac846d2ab63aa20afc4671d55056e0799262815737d405580b10166057c007815b06064aea0afc0671f61056e74e8df51d4a043c263815b1d42068475381e5034a17ec9b4815f0d7106961b78e9d07ea37d408780b1098e179c0d285590e5a14bc74d89430f0a1fcc3ad92df1d460e3ca6b41e59bea043c0b982ae834b131c0f285e683433a746fa815b1d42131c08781a10bce06940f2c5ad1d5a134482b8eaa834b131c2f38559021e05cc05580112822215c1f4917d06f60e0c3b38f04834337d42fd936925f2057e32794b71d55056e05580b101661fba087c30d061e3a84a938ea680230894755810f1d36004426b84d114923aca008c10f1d36004474c82ef01ee008401381a11d66079c0ad815f1d6e079427780c9034a3abca0e92c901da) (ReplayFast.packedGroup 6 0x5cc0558ea5006a003c06580bb25161da43ad80ad1d4655d47fc8ea6815b1da43ad80ab1d4a00d4000800d1d56003c06591331d6e3ad436387f510fe0facbf18ea681570004058800b1d32003c06580091bea03cc757803d807a3ec201ac0010162002c74c800f019600246fa836f006a3a8405580ef1d3a05cc90640ab80020dbc01a8ea10156133475984f1001a3aac00780b9001203d482b8f3e8157002c74c800f001237d4757941d01e63a7442a8ea4806b0dbc0068eab0162002c74c800f019600246fa80351d3e00f4757941d01e63a740b9928b03ca48c40ff876328221d6c3be81590ab23ad405589a31d6d02ae007803d1d5e03cc752941d1d3a003475586c709b621fc7598fb31d4d00f60068eab099a133c7598eb70c9e09ba01ac00d1d56003c143827f006a3a74a0e84cd02bd00d60048df505de07fa006c00b1d32003c00484cb09b2135c757941d000f3adc0558eb28003002c74c80091bea05dc083800700023a84114800f019600246fa805b23ee00d401e803b03423aa2000c0091bea002c74c817700163a6400780cb001237d402d8dcb001a3a940ab83eb00021d8c3b3876902b61e7c3ad8e9d06320c740ee89d90d021dbc1e5807b2009000600780cb001237d40368107000202b20adc77d00163a640078011041e4c2c7a24157800e612c0074107801e002c74c81dd1d3a50740f58eb3001237d42358ea91cf23aac97f8eb0815b0034752800b1d32003c06580bd001237d402d877323ee546492680050ab209c4223863122cd00360058e99001e032c0048df501de3a740ee87ee800f003c06580091bea016c0058e991d4e07a40038773249a48a43b787990ec602b405e80d71d52056c75083791112041c0ab8631001a1194a598eab0ab24bda0adc0ad00163a6475381e9001237d402d800f0196001c3b7876301ae3aa40ad80350076068674f822f001e02e405b80091bea004401984111fd1056e0058e991d4e07a40048df500b6003c06580070ead035e0048df5007a056a003c0ad1d4e002c74c800f017200246fa801100fa01fc00080071d463ab406b8e9f046227ec754815b0ec61df40bb934c82b7003c06580091bea0044235806d283a056a06bcea7001237d40058e9902ee00246fa800700163a640f4800f01960dd40f240ad80163a6475381e9001e032c05c80091bea00441b780d71d4202b403e807f000e3a8c7568237034a3aa44fd8e9f0342507474e817303cb054c905928a834b003c0048df5034a3a94079846b1d5d0696056807b1d36001c1b7800b1d32003c0048df5002209cca0e8e9d07ea5504937415780163a640f4800f001237d40088eaf283a03cc74e8ea5210a0fd415740ad80163a640f480091bea0dbc05687531d49043e1178f24815b02b400740d7801609ac1c340ad8012079c6fa400b815a00246fa8fe90022003c05e80091bea3ac411d930d00163d7407a400b8022059c0b7816d001e032c05e80b9001237d407987a71d4a4534a7f8f3505d6187c395800b1d41003e00882251d56003c08784eb1d6607840f58e9d1d32035c0d2410f81ae055c75782251d56002479d8df481af003c1128eab015a3a640f5906e815b089451f8eaa801f055c75780091bea3ce41128eab0822043c7518085044a3aac034800f282a03242298ea70612423a007c0091bea016c05680d7001e3a8417482251d56139475684eb1d6650c43e181571d5e13b475b86c9063a0fac0878ea303ca4e8c75341e5815a003c75082e901ae00246fa805b044a3aac2728ead09d63acca1887c302ae3abc2768eb70d9252ea087c1571d5e043c1128eab015a003c75082e9001237d406b805b00fa08ac72c943d0c621ed42358ea90822227c99a84551d5a3adc063866b05520ab41f583d325ea3a9a0abc10f044a3aac03480ad001e3a8417480091bea035c26f81571d6a007c06483091d46092c72c863108da0792125c157044a3aac03484df1d6a007c064830f04e9055e75a824b1d5a01fc75b82251d56137c08780ad001e3a8417480091bea035c02d863902ae3a9c13a936111120f543e187f484eb3a9c26f81e903da077c74c8eb31d3a15dc18d424b844a3aac44f86311d6e092c75382251d5645dc08780ad01ae003c75082e90ab209d451a8e9884970894755841909be043c03480ad001e3a8406b94151d46453444f863120e23ac42b798431d3207ac759410f9d62092c74c84c7044a3aac03480ad001237d48548eb7054a3acc26684d31d5e3ab4916889f021e1abc9698e9c854b42a475b824b1d32089475580ad01ae002497f85671d5209cc75780ab171650a2139c00908d637d2125c2251d56004415282251d56004452b8a3f02d908ee0c48166801f003c113c1a11d5d057e1378eb2801f003c1828ea3061a3adc05680d7001237d475a86c702be3a7c155866b1d5a50342368ea882bf3ad411780091bea003c05f8067002211b47548059006610440af400f801e0894755400f83423abc03384df001e0322112c0091f6906860048ef0815b02b4752415ba0223a720aac7a50ed102b675a80091bea007c0aa815b1d42019c11281a11d5618dc0568eb6834300246fa8f9d0f05056e0aa801f0c7218ec75b8eab06065ea20aac155001237d4034815e82ab055475b801f0012089c11d8ea10cae056c95680c91d46)))) (q (q (ReplayFast.packedGroup 6 0x6e44ce89a7042e56b463893bf195218242cd85971956572433295b90d8247ac4ecc3d318c1269e27893bf1952268c306499d841a527a0dcc4f115aa06e464585c30c1218342ca8cab133a06e464585c3277e32a4278860909f631fc4d28595195619942c48c950e3263aa4d2cb63079627620dcc4f1277e32a40dc86091347171427d8c7e83732b5427893bf1952269463f85c50c1a07bc4d38c950b1e32ac387961110e221cc3c7881d13461c2408c89a90a7a15045e68521084a1a3c2d984c5033e02240dc49a78b8a1c249df8ca90a46269c5b181190a7a207c4d489d9a2be2f324d4c3cb0d02221a4d3d913179a4efc65484f10b8a18341098c71062e1a040f7870918c20f4c72949a5a77e13ec65449a396c6267610996b492cf4efc654859b0b2232ac64a866512c35754bbd4943806a2f32497c523192924468d08562920f32ac469c8d1072e313a446d2fd2d59222e8e9885691071cc4c56487f842656ea43ec87d0d1631fa43ec67709fa505c33b8813112607ec56a887d11a2582a43ed5c724aa328cb728c9490eb164ca0b81fb15a90abe12982ae90db1ff444348618b86635236dc6db16c5215e01a8ca290ab10a46558707293220c6c568b62901f1a145374805acda204a401c4352d59200621296ac8fff1c64291855f105a58720d2c1a521e51ff65e683bd18c11fd6346832d24711fc687885190c111fb633c94228fc304740dd47c9ab461f24665839f1a051f261c883951ae11f1e1ca8cfa819b03346e3869f1b91033634a86971b89016e03c805b019a54123e2c7290b051f0e30a869f0c811ed61e5808d22760b3a3d8c10906a51ea6344825b2ee64b0cb2d47a789c640649d280f1001d1e9634199088f4320bc3674799b1ce1b923c5c607230d15fe29485890bbe62449a3841326a615fa3c4c6192d511e1e2c180ff2fd11e1602b854b231a051a3c1c34307760d8a3bcc28f06160a123b7c5cf12751da62ca873a8ecb011c0ca476387b22fda3adc5bf29411d5e5ed88d118551d4e01e86548d9b0a8c9ba46c9992a31c463086c787a6495235ad1f10e9d1aae277986e8d4b15ac0b546a1822e046c5c440ef81de269a337d5cf3115199e8a283510a5e52849e985c1113e06a42dc45ff8bfe2d041dc8b3e8bff0f0c1de8b7a8ba301a4c2c45ad9ce21244737457793623f1226dd33f08a5136605d821a89ab00b401893ad2ed9134e48884d30232047456944d3963a045c64444cb81c6028a264c187070d12fe0ea804f03a512ae02a805103ad126605b822088930a8c07a4443820a589a1fac21523b10eb613d83df302d0e962f1860f09be16121c2c4472d1e474a1c1c5c3026e1544381852b0a5a451c1b543798cde514c1d7431f8d1229ba18ec14b25950c6e9a4826501650c66071804f013d0c1699f845682af09943a0815705ef4f7c1b542638e5209fc8ea981702c21c0c38085810b06612c275844f0192609c180807104c60a3a17ac27f0e56098471642f1a522330a177d6012cbd0b9e27c849930490abe9a4862a855b13f436742ab8a4e14acb2742a98d120cc437242a5b07e0daa13ac62b0e020daa139c4372a9109c6875933284df187c227865284c70154025819884970d24bd9423b8d1e0b8a11bc5c30c2108c633f978c845713eca374229805e00740a04227844e046408d8b64844f2e7c08b8c8c844b021c27380c88017002c7818ee705763bf2102cbbb022e32b202ec05d00c23cb20ffc1ff1e5e05f471441ff82e205dc70b41e98df61c0c1c541e7888e190a0f2c70b26f1069650f846b1cf90686344868f0a3105ce651865f1951043e033810e82bf53844f1415b8a4e5eaa0acc58d2775055e219843b0a9a6082083c3cb0d0658ba07ac6792e81035e34986610d9d032e12196a081671a3431640b185460d141ec83bd075d02be2e596c2815b0ef462e40abafce0652049c263027e0daa036c0e7013900f638086f9071100d6346825b2a19004626681ed0edd003e18780c8801b241c1ea83d915dd002e005909505864152005c2c5057e413a004c4a727ce0074b2a40078956510a000c00b1d32024c35580351d42002c74c80091bea003474e81730002003c0658011000e0a1c74f803b05e201b47518763046e1df401e83352822408a003c009000e37d2049c0091bea024c003cea5000e3fa2049c0351d4200040058e99001e024c75182f10749024e0498ea7006a3a840058e99001237d40068e9d02e6003c0658011046e00f474d8ed32445024e00780f31d5e00d4750800b1d3200246fa800d1d3a05cc00080b3015e032c769806d0ec60bd4a81403d8352462c2e08092806b000400780b92556089a006c00f283a00246fa80ef1d4a20c4003c00105d63a9c1738ea305da3adc1748ea1015e002c74c800f019602f405b80091bea0044327913306f60e0c87381770ab23c147f587628003002c74c800f019600246fa80010162001c01e941c800f000400480ab001e03d40038ead1d3a0034755800b1d3237d40568ea1006a1d8c3be921d22ee227c2ac86311f2e215a003c00b1d32002426a84d3000d00d674e80ad1d42002c74c80091bea05cc055800f01ea00d4000800d1d56032c03680d700063aa48aa955b0c621564c78917d10ad02b601a8001001a3aac0568e9f045e50641028eb6815b002c74c80091bea) (q (ReplayFast.packedGroup 6 0x17bc0f7937c836f1ff40db831f191506de0db8a7b195506de3fe81b710e2222a0dbc731036e201463f41b7903a1fec39e810b193a122c27c8429094215040db86da900b62b42df89a48f431a5c3d045f9835654422f9d15f0ff9131e2e7870f05e50d1e08584ff19390bce2fc810b100a31c464e89a70e9a226441d96a316c60bcc6278399072e32ac56a974714ea322a179c10b193a20144d3874d113220ec2f7810b193a201463885f90ab2269c3a688951056226441d91c310fa5a8c5b1887f021632744028c7103e207f41fe81fb0bf215642f989a70e9a31841dc91c306de225441588930fca261c0cf98230762179c37a8347098e13bc2b087cb05e60a7485c832f179921fe08585c12ead21f629095d703d117ce2ac810b193a32a42f98cab2c2221fc43745f3995231c40858c9d09fe17cc56a887d19161664a6f91bf2c1521f60858c9d09fe1c2453a93a729be226421283ed2f2221f4a918ca28be731c42ac810b193a07ec2f9883310ff44bc3644805900a17e443f8cab195215640858c9d09fe469c65186b1280e622487c487f90fe201608585f9193a29f44838cab0e0e20142f781ef26fa1ff4b3688130d0a59e2402c7070216327441a8a650ffa2012483cc7f02163274483840d15aa20d440e977b2e1e322a53ec10b0bf2327453e8833225e5a4c348900694fb042c64e85ed09e217e434386dd0216156451fc4ef0bcd241e0858c9d18fe103441a8837105623445328c4f0ffa59b48cf86eb102520c60858c9d09fe20c444c97912bdd20c60859201193917e664a890715aa46dc6558a3f18e217e44ec8731021632748e8889910765a8c4184a3f920e2b542fc8c95021632748db8cab0e0e29943fe88fa920f17e464a810b193a241c51f8a65b14a0aa434884f12e1928fe0858c9d0ffa29ec655870711f7476c19b85ef290e20cc33b912f11f5241e63883a3120d269e4ec8c708bf317e464a42ad8cfe0ab22fcc5f910fe32aa2fbc61929a217dc329487f9952042c8cb8c9c8bf332a40858c9d0bf2328c42cd5f3113220ec27f85ec8bf31c942fc856722d917e630c94d12bda17de186885883732344627410b821632ac0dc9473192906e60858cab234e15640dc93bf19521ac465194070d2e1984223910483031c249d5410b8372173c38789a7021617e42fe887f14ca05345c48c9514fa06042b093d91052544451f8c8a821729944d38ad5074631c40dc810b029a177c64a8167181217da53ecc9502ce148c2fbc0ff27b2322a085c9a715aa0e8c63881b90bee29940a6856b1dba49f464a8c0901fe042c64585550bc25ca2532c9a715aa0e6c5a049a78e1e06e42e793bf195229f46458a650bfa269c2c8886f192a5ccc5ce912f0a46223c6388b7b2be60f34b05814d16012e2e2e3939f0a8529965c58b9d14c9302629181b90b9e497cb204b9d8372173c9df973324be223a532cb8b0372173c9df8c712e6629925c5d3bf041a085cad69733277e32a438381b90b9e44c4adc86970d02215a5bdcc710372173c4ec964094fb2e2453e859716f606049ec4b898bbe06e25bdca7d042e31c41cc8b41989e06e42e793bf19525ccc4479131079a1a5c580c38704fe328a53ec59728ce04c42e186110a524f2ca068a6b829616da532c88f07e6410a4f1c131033926762cb91ac90bf171c8d2485989de1ada39bc61926e505ce01a81728d870fc442f45078c32543413f872b0c4e0bd421896ee837326743618cab0a0e2b549df8ca903725bcc6518737293621dc3af89e30d9d1cde9df8a330d871cdc2ca858f1916325429188590d86295c63f8429289256b49cd96ce94af1a2c89b49a38e96466436946c390b231c439b858f192a1c642ca8c8b0a0e2b549df8ca90e7a19dc33f8c7f18c20f4c8a18b6303e604648de881b104a44bc3fc86c290b31cdc2c78c950b2a322c42c899d134521669df8ca90e32216c42c881d225e5dec4a18c7f0e9617141e68543134a28fa4d1d3bf195229240dc89a294931984af749a392861b3a4ced3bf195219fc8e785c518fd250e34b95ee8e6f141c56a873718e2259c5b189a31286170c645814502323e1a4a1c73718e2250c65591bf12ce2d8c2838ad5133a322c0a2811928e6313c56a8c9502d60544798494383724efc65485bb1286473cb798ca29287141c56a873718e2259c5b181b9134629241e5894294934efc65489430d021c1ca3789e387361a44b7e8c4e93474efc39d8a3292cf171cc8147378a0e2b541d18cab072e1cdc3938c4e8a0f16ec4b38c7f13c632542c886090c16141c10b8c7114926064627839913452926638916d19560e64627968502c244d2519d7331955278e4f193fd1955278e4f195a50e3216ec0dc93bf1952085c430860b1916166c65586652c2221c443b875f277e292465449e38b7606e49df8ca926b632ac4f1887110ee1d7c5198c71042e21846459733149328d451fd1cf210528d639e8c09081528ce38c935b1956278c437912f13b24efc654874b2b8e328c4fdc6912df91b0e3a586c307fd278e38c89a7a77e584465449678b76259c6458597133b267430449a38e7632aa4ced3cb281a4e224b3c99d18e24efc654867f0b761c244b3860b03de0834ad6873f11021fe489789d931ae571c42bc857179926762dd821710c2182c4b38c8a83734efc65489a309e2) (ReplayFast.packedGroup 6 0x198c42b408f821632740478c71076232ac263811f0ba632541cc8c4f007232a44c2898907462b54a5098ad0c8a5bf208fc11f021632742f783b119561c3c0478c71106644bc4ec874c83fb023c63889d9021632740478c71076232ac08f9273293621ec3fc8879107600e465491eb07fe1a4418885f509e21b8a0f8d76924c1047e0478c71021632740fb8b63007232a41d898ac807307f408f81f1053a07bc01c831483e3042c64e808f18e207c414ec2f5068d047e36483b11956042c64e8707011e31c427b82f5068e40540fd8ad524e651bc33f811f18fd07f60858c9d011e31c428281fd05ea17d201cc039194600d436483b119561c1c0478c71179a1ff434092610e7e318437887eb07a20a741d742f58072328c36483b1195617cc645808f18e226144c48835106e207443983990e66313c3778713074614ec64a8ad5084a0bd4bbb4315876232ac0478c7107320c521a3c10b2bbe327218ac987062a00e465186c9189e222413f901e862b00e4651810b193a023c63881fb068e0c5463f867f006a1b241d88cab0e0e023c6388bcd0ffa5d5218acad5023f1a2c01c8ca3076232ac0478c71130a26241cc8507189d00e60478c71021632741fd811f03e20c540fe8038862b042c64e808f18e20ec465586c9294e21dc3af83150d3613fc36a411f821632740478c71076232ac2f98c8b0d920fec08f8c7f03ee2d8ca538879107621dc3af88450e2213dc34c868b225217b45e684d7013618fc379938c87f70ec465586c902163274a5388791076577a01cc983130e1dcc3bd83b119561b240858c9d011e31c42f98c8b294e21e441d88770ebe00e427f8429225217d463f8bcd03f607dc3458ad516c6148404d8c950a464e3208fd4a710ee1d7c388867f09fa5fd41fd86d680730ec465586c9021632740478c710be6322ca538871103a150429d852510f220ec43b880b09fe11ec2fa803903f607dc08f45218d920ec4655810b193a023c63885f31916529c43b875f09fe44a45e68879107617d40fb8b630d1a1c448cb85cf10de44bc3188425085231fc04d9351271a227c29093d32a3a313a364c6bd076228ca2f9c6bd076232acb9986db15aa1af408583b1011e32ac64e8c71293621c4437912f18c21b241dc858d02b617ca36dc3b11956023cb5a43b1811e31c493a83b088571a349a043b1821632742158c7f09f20ec22fcc5d329bd0ec62fc83b11916042c64e842b18fe10a439c8725274e32522fcc3b1191610ac63f85f916c61b6c2158c7f0762322c2148709021632740478c7110ea24bca2446db8b82473a2fcc429021632740478c7103ee17d441a881d2ef6150464a81190b262b521d8c3b123c232521d8c3b10bf11a7634493408763023c63885292eca0ec2215d331085519be21a95f68bf32d8c0478c71021632740fb88d10bf110ae0478c71021632745b181f7085623448db8c95011e31c40858c9d0bf3582c805442b811e31c41d8c8d315a906de53096a2811f06dc65483b11956042c64e808f192a174c38c91968763023c64a810b193a174c0db883119510bce212949885cf22043f192fa83730cd4c54408f87622d8c998808e82e719dc9f8408f98fe023c65581730b9e06e4179417398fe023c655888b021632740db8ca909fa19fc1d88b63307211f4b25961919161c24214884f223e0b9c40c81ef10c628d2047c10b193a06dc65484fd0cfe0ec45b18983130e1c1c2fc887110ee21e443987fb0ebe20ec2f685f50b9e078443685d5057205cc15686d730721a7406d847d0ee2213c9c9876d0856023a2fcc1b70f4d17ce0858c9d195231fc27e867f10261c1c655858b0a2a37aa1d8c1ab036e32a42f9869719461ca42fc8c7f0a5e16fc3a4866f0db61e4465587450e8e067cb99873310e254443f286190e0a0cfc1d88c608e93173c26382f3037232aa36dc1b71952042c64e97370cdf06dc65489430be517e60d59511021632740db8ca909fa19fc24585f9195646dc4458ad50a2a07d46f794168bf31c1cb9995b88be706dc65485f3236e32ac383866f18fe19fc2fc96e28cdf1c3c2638707195226144c4961110de21cc89789a90e962f3429785bf0b62121463083d9189e528430c866e8be7042c64e81b719522b5436d8835107220cc3af912f0f5232ac44582ad18fe17cc0dcc71b037117ce3c7810b193a07d43a485cf0b7e1e442f9819f0376044408c95011915222e0db8a4919511ea641b88730f4f32a438796108db7042c64e8ad503ea06dcaef8ca8836f1b6c65581b714f632520dbc6db195606dc627871b200e1a440858c9d275e2d8c2e99693113220ec53a91d719165c3c56a46db8db62f344c289890f4d1b6e0858c9d098e1cc40db8c4f0e3621543d48c950ba61b6a42ac10b193a16fc2de8c7f191613e442a47a9836e313c38d90070d221e44630819f07b25674c3441b7a00e1a440858c9d275e2d8c0db88d119561c1c263887f18fe13e4b808c950f522f34829885503ea322c9bf8ad48f53234465590070d22042c64e887f18fe13e4b808c950a5e131c18f8f4f09da1ea243fc5bf270921f619b8a228c8b14bc39687910b624d4cb3793d1293a1914b56977300b2609a3d3d8a50f4e0aa2402c5d307b2490a36dc707036e042c47d8c9c836f1ff4ad581b7192a042c3fe8c9d079a174c92a88991076))) (q (q (ReplayFast.packedGroup 6 0x1c0cab64ef58b7a4ec2778c5df293918ee86f907b0c76433a11dc09b04753b9e33e8fbc9dbf0f548054987826e261a1e7c3b9079d3b26034806700ca047c9e84e47827a61d4abd426d9196564cc1e826c9c53019c34b91711f49297e2ca9459015109b606183e700d2019c032826d1c4638a4723846714be3eda723c06700ca018c72383771c41388e034806700ca018c764837506e6387c2338fa684db2eb44ab826d0e7646dc2cd80a892f70194031897b1c463b760ba8e3a9daf57d40894ed380ce018c14a4ec980ce01941ba83731f5938a603380651c5241e2763c6790d261b3a75fcb4f07922f3a75ac3351d693aee3d48e8b1fba43da75bc137278d3ad610a840a860f0c1c46947a9aa1e1ea47404eb389f213fc68c4765a8161d92758c68b086a1724a9c4eaba22650a487b4ea787923a9a707c6f90c5532562e5855690ab19fc75d4651a1be434c33590a283630b8caac41ad835a06c40d78f4a835b00040d68ede8af7020c0644453811a0002005c4530af609fc229857b001605b4084941f25ad002e14584530af61044026828900c611442b7800b25e23ac22bdc04d08225f8422a857b0ae6031c05e807502c2477c142445388220a240318eab08a661b422a889f0182031c14286ed09a9114e64a8eab05160134208828900c63abc00580c1018e02f413c912d109e2154c0d956d032e0fa4ac4400b88223abc32884530a4e16348b68eb1026e04948ef8033010a020400f82db001624944aa839512513256755828b009a1044144806300ea02dc05e80e922fe1154229864904f200cc29992d71c1e3ac42e892ff19293ac675793bb0e82543264ac41108aa3abc22980330a6645fc2c0858b19293abe21e8ead8d16543264ac41108a600cc299917f0b0214e42a585470822114c2058c949d5701347558075009a09dc208827f29820d44bf0845530da55ac9bf94b126793aae208956b009a018c05b983523da0e2a46ec45f11b93aa687690fd08ba4432753c569023a24ba752d0fb2216118c88a40df81be03748124ea381b63a8a48cc9150d2a2462373c6950dcd3a8e1fe92b89d431cb42c1950b0e063a6a74fc07d00f201fc77b4e9da25a155274dd7972eb1154e42785529d331c144d8c5370a6a00ca2bbc9b10aee3afc24b8fd4820b0414ab8492daae224b43164b879d320f041e48b869d33319c1e28b589d2b0efc1dd8b669d133a0c47dc8fb161a0e8463948fb873e23ea370c5130dc13a0e59c8d71073a32b273cd123051d39de1cf8c9a9ce35a7c64d4e6fb05e3a520f1c1e31f42076c7c841e383c607747f84e1182ee05c47084e5d9e5205f47104e59a49e0762729d5e91b793906678844719cd003e202840b042a003a426d615109a03d2609cc1322dd38ce0f081eb1f3d38a61bb8fbe9c1f018c0249804967f0eec59f4e0b8a5e16026fcc0011ec60afc7b64df5844e2ab408e8ad69bd72f945e88393158516ae079851c8b4f01f403c8ef48983171428686e5098203946f545518b56052c2d385509bdf1bf438086549bd71304aa884ba9b97463c45f84709a3f20cc2f64cab8cfe2202654d7ab0dfe4dca651c351258d327627e86d682b3149c0ac858d0e72213c208854e992b41240ac95c49917096c197977114461a6e34d82e298ff0f94180964498e319e433d8c8098c319e401c4c598d2a19e4a374c4f805e00740a44b41aade2d02609d86d2a1530260f4830b023d2e0e05f983517052f366208b69023a32c25ced69116a52e268c6892c97071cb490289c096fb02fc1f249f996fa27e45634b7d822e046462c4b7b8a4e243a5b1cb6331f2046408b8c8e96c72c84557811d15b12d265c6839f16c12d06632839d15fd2c06be68ca08cbf348432f8d1e840b081459c43cf879e4bea4d3c7250a5e62442ef858f134d06ce84188350e1210a427c93f10bea06cca4b4ad58e121c2c6344a7d83ee521a532c8c3149352fc5248b6707462d5a524d4bf07420e745c94a339a9a1a7c6a74a1f8a1a1b920dbc1b729cd27e64fc8b7d02362a7a4fcc11d022e2bca4ecc5df2cfd269e9a98580934b46d492985cf2cad26266079658930f008ca7249858dfa160a4c1c39f1ac5146e2a0851b0f05250e3f188e6925f146c1b1490798e623ee1d18ad68ad715ac9a9879089cb16142c0841909ca45fa473c3d31d19234e37e87032ac9222eadb83bb07922e0a444c395007121ee084816c90eb06a42db486d87b2495242bc3d923690fbe1f7851e90ab1634229917709d61bb2427c125026a00ca41cc6812f1120c607892d88fc30f243f047c38e2e1f0a3fec7192d251ea623188e68f4f1214c8a477b8cfa5f723b9c5bb18250fee01683fa89a3134471947718d1e46aa137c72904dd1db60c888848e930ae44fc47458b925f12241c5bb09051ce62c697128def1ca45a4450f8b8a143a376c5bd27110c660e583188db701e476446c98a4e57c234dc0e732011a662e198728c8b4634c0545f38e225fd229dc7090ded14861a8984e864b1a2419245078cf21bb2282c68128f113de38395b8898f1c8caec43fb803261821e8c3c927010ec61dc988c868f3974b8d43158d1a596a182c34f2d7d0bd63429672853b104420d855483fb01548dd41a58b8a184208fc6fb2af1042e50f81a521c5023e37c8701060900e604781fd007232a41d88cab10aa) (ReplayFast.packedGroup 6 0x56600a815883fb00540fe484f802a213a4dec015170520c600a8830935b00545c54799802a1e624c8c015256d0e0e00a838282af00540ab42a5802a0a9218dc0150635089600a822489ab005426a4443802a110a4c5c0152ab9261e00a97ca84c70054131497d802a38b24bdc015245925e600a89c092e70054c134957802a4d2247bc01511ed254600a953e882f005420b491b802a2e8a486c01526a9241600a8f008d33005434c48df802a622a134c01504d1236600a983e919f0054c1548cb802a6082464c01530690cae00a832a917300549d648ad802a4ab2453c01527f1228e00a917291230054991479b802a45d235ac015228d197600a914a819300540644033802a00ca301c015225914d629a965489b70d2426d45ad8d1e026c1704571831a102a254c0a51f5e013c2aa442f81ca0cf2210c39f00710abe2de842084db16349ec411f802a4522089d87d293902e6bc782ac815300541574069885e478a033c01502726102032d6110cca508442a40638ae2059a011c5ad1bf900869418542802b3b4c465811f002a0084031802328e65164bc94063919224344b9402180461c9c35a401580461cec00a80230b2a22e42e780211e86018c08f80650b96391c3a184a930a9019605c821d0cb9018e00a8559023e008c03385951122044a010c0150046297c03340159196156408f802300d201940318021002a02a40a3826d11461ad43918f050f36180caa794dd1ef1180e30186071502544c3a1479b80461c8c08f80691c3a233ca6e88d90cc23dea136c11f04da0054b9a85c7042648ecc51868b05ad1ad639a8022823f008c79291b7119602a2062c6152e95019e39d8022804b38bc0bf8f9e804709b445680b9004a172c03382130e86008c09e8e471cb20db2011c0c504da22b40338213004a047c011865d0f350316456826d004a172c3a19749066e031405c952480cf047cba4826d065a0cdc011831100ce236445394e90d021994bcc86d680cf5d24062826d066e16ac012811f115a019c032806307420e6c32e8401070e255ca78813d03fd1976032806302be38742a5865c804b008c35a85a52e92031413683370b5622b403480630216544c8a180248d6b047c01186b511be1e6c456826d0a865d24501928291bf047c01186b52e9209b419b88d90cca0cb44538681115a084c2e383110b422324308871309e25e74b0846b5915a09b410985c72e920cdc3a19513018a02e448d865c823f22b4011826d00ca018c46f811f0d6a241409e897d0b42084c0af4905823e008c46f88ad04da0194031954f1c3a084c2d146b5823e2964ba4826d065a254419b8a930d02008c46f88ad062201940318021002a02a44c882130a8624140af83cd028e152c38c865d09e2268c34a8a8a8cbb25ec034806329aa3ca422e846b2bf1047eba4826d065a254419b8a930d02008c46f8311018a01a40338065004200544bc8f2713220e1c08f98030e5a3b2448283cd0802160c2e781470cba152c2c486b512f616ac23494d492f3008c46f88ad04da25e4520897d0b8e084c3a1951312f610a452b8a2c92fb008c46f974904da0cdc062806900ca018c2d585a50216553ca899509004925e6456974904da0cdc01180c5236604f42d58f3e915b25f44bc806500ce09b4ba480150042008c4658141115a38742008387066e3cd24bec979119622b4ba4831112fa19943f6497d874200e2456c9790046232c3cdc8ad300609b40338065070e0f34ba48337004601a4c55879a915b42244564979802a008401188cb02822644482c02311be5d24136806700ca38742008387120925b60bb81751c85246e52b851891d31c5493046018a460602011c0232e9209b4196895100ce018c14a825f13220f1cb1b833715261a04121888706761804088878313d51806011826d00ce018c14a825f2c6e01940ca820b2e9209b4196895112360f2c19b8a930d0207bc10b8ed68047008c4658a6681870994346948c8047232c136806900ce18040118f3b1e06085c0889529293e171c2a185cf079a23a4c0198ab0e86544c8e8888f1126030c3e7862b04861e0c33189da91d34a0cba440c3ae9209b419b89ac8047261c01181132e9209b40328063004200542ce80c321563b241e684010b9e065408881490b821d0c387938512f223a44b649798e1e19dc345870729be490c1dd8eb28187008c0898a37018625f438783952e9209b419b8979137925f601181132e9209b44ab83370e2a23a64bc898a81875d2413680c5018601a4033806500c604440ca840104160cdc35b865711d256844ab898b12fa388c7144a37ab3e25b2300d74904da031405c8a37066e1464345860094cf3bfc136806500c6299c4c3c98701513d0e846932531353d061f484029e5301a403280632a5e3f0c7948fcc9e7f044c032806311be07fc27f84f9152622cc51649858e0626124bcc06900ca19948cb944d0b9e551a477c3cd12f123a6477839511d13cee136806500c6085c0ca4f398416102a540c06900c653d47bb8f7508c2385a4c3c58d130e4f623cdc8df11b258344674207a506101a01fc03f0f35080e10380a70405197603480670d221a5c32e8a809e6b0e6c4de4f2988d63892793d71913213c962cd8efe9e0b09b405c80670e760cdc2cd97de9e07165c77fc26d00ca018c10b819a9def)) (q (ReplayFast.packedGroup 6 0x150460e41058e561abc141865480971a14082804b0c975abc00f834904be455c314836b0c36155cc72432b8d0a10542b9858329fa10445b0404b8c96012c082832b0cc63d9c4a74a658e5a63224a7c6631f390cae342801f066e401c37284e3230e0caa325c04b003e1a14532955f318e2324082864b0e6262b47b6870f17ce1c1c331894f073e31f464d8c9309f217e41e98c5e929f355c5c68c6f1abe35042e983c909f2253c9044a65809604143258731315a29945f3c01f0692105a5b0c68529fa4c5c3144a658cc629941cf8be7191231f45b08c9b036619ec01c4a65971a35346378d5f1a820f240d9894f8cf6359a325c685066e3ad4c1b45538a4e5a14c3696fe8a13179cc4286ec8967557c00f86270dfe18742a94281803e18bc314843b12ad09bea7e815d8a8e1d0a082c04b05021a14b57982d096600bc22b8731315a04140ae864b043e14248ee80ff129e097c13792db14c909be00f98f704de46124a7c6852d5e60b425980ff23ba00bc22b801f0c5e290413d838124ce09bc8c292db05160b6c4a745098d0a1cc4c56810500960574284864b043e3b9412f81451eba23b488e828d0a221b8ea5e86e29ebb198c569839f161112ce00f84b29dcb1a1431498c30c5e0414520827b00960f94325d82d066e401c51184e30a2201d4c7b86ba8a1310d49f497aa850305740258685003e5abcc16828102c612ce0198957086253f2140d82d0d0a5abc00f857313d653f420885088363007c317843111710576082873111661692082c731315a1a1400f8281182616747d0843108725abc019815d096604140cc819700e60882082c1b11dca0a345118fa1087210c400f868503621cc4c568c131192105cad381050c953b9639898ad1f4210e43428c13003e10c4140859d09665abc019815d03363b947d28a229dcb007cc7b826e89671a1419b90070dca3d7480c41b19f4210e4218801f0d0a5abc019815d0e620a04609859d009662b43148e450df2630c7508fa700e60a2c0d88221032d06c63428c130222288c1e687310b3a12cc0d882db1dca198c6168c1b149e30927d3c29903363e9619c82209063629415488312b553e86342801f2b22189c37c96a512ae3a8413d828704de1b927cfc26f1445304e00f955f086a3ac4313861d109d0a0614086ab8b1a056a140c04b02c21a1400f82810ae653f421884392d5e14244f545738c36304a140c04b0e621a1400f8281086210e446496af2f6600cc13d91450a661424c09826f0d565d42284d155266a1b72140c1610e5a012c3428731003e564431386ff0e02186cbd9838b04f60a1cc32981304de1aac371426f8a221424064410fa67612f2025c685003e1cacb5697730c320164025826f021e2232137d55f2dde0a04792410f8ae6012e39896ad2ee6016430c8685003e043c025826e8ae75ab430c84312c9d0dfe257938484df09bcaaf852712e509be21e84150b4a1bdc1bf826e821f007cb56977300b210c446486190e561eccc0e810f0ae60e327cecb09074231ba5f3c3c3078a2f9a7cbc6470d0e1434b2384c09f270f04b5c4f91913e3d3a7bec3c9023a0602747ca4f2c7e402c088814d1d1d3db69bf8739284e61b25f3cbe716c13d9e1cf96ba9ec70e7c6494be7a7322d2a3e2c3f30bdd17fe2ff87c5077e0f2c5f34f5d87be007c27180c907ea03b494d4f518a4e161a7a2c93b09ce3cd27a1c83108153cfe28b91872c853cee2cb8217046d3cd629485bd14d5194e35684510ca53ca602981d89e4f083c0e94f258c0625ca782d3b711253b4e2e98707110221ac41388231da53c0e212918e9da7148cbdb918e8aaf04fc76944378b9214ac301884f086e155a3e2c3c50bfd191e343967c86ff193c32387c506fe528a605c7410c21069600f86870a1a59fc3cc81a48ae71bfc2b998aa83fb07f42aa498b80b25daa025c27f2f66605c0258def0d5e0f92025c337034653bc025827f0e56007c7508f0300e6262c1ef8c0b019129f61e28a7c9e0709fc395801f071264a46f784ed0d5e03244c880730345278e10689e29e030e8459949839306327a462c8c51ab53bfe29185d30e56157c380803d071a0f340a6963e8abf1c3c39598ab0caa10fc348855f24b650da76bc5df29291ed634187b49da704ac0194ec9866a100a759c3df0506100c3a9c72b06020c0c3a94ea186a2629a2f0c5e10b62120cac384872ca91b2e2e987070d95270e33f97ac8d97270c40986cb0d7e5c02497c523023a24bc29e4e9d9192270274dc3c52105261e29889869d33086472cc3350815391e34a82ac9c5b13f4a4c4e2982224f1a1c1c5970705287e3438a1e96f716245bd4e238bbe382a0d2c50d03490086010923a9c3b11f49a34e03833e17043c84e0187b244bc3f191b50b9e4bec0cf893a9bfb04dca334c95865a3d64b1549ad84263c8c4d68966847b08f415a4ba381e20caa5c5c335064e0322031c063070d2e0e05d9342952702ec186807505252a2e0bb81711c352a0605e821a892f014c16b40238aee05dc0118e03091a125c7004a678aaa325429385a294bf09fc37b897294b30c4411d4a41852a0a44026931c946f04f4c3a42ab8dfe0aaa516d2dd25b64d62501c0e50145005600a8e9c8af700542bd49eb802a3a824edc0151d3126c600a89b09383005474d4553802a154a007c015001d) (ReplayFast.packedGroup 6 0x2f4c5e683c727e131fe00f852f13b64b941a98b61021a4d7a638c0bb04fa5f7a5c6c04703b12d2605e833c964f007c4c88f9e93830c0c14b498b8862646a299cc7100710a4e30c94d108225bba141c9c105050a462998a6483631a2c0d841fd886607f2031c435323500f61498063007a291c148865f8cca3a7232ac25f169114b600f8b8d0a5a153a149c6650525154e1aa83c71d7d0a4e1d082928a5b14ac1bdc52d15250a4e1bd865f007a154c331837b007a018c6e1898b086a5f846c2867b05260eec69a429386aa1c1c14984351b0a109400f86550262172c10588a703b236e4044981e8cab10d4593847f065a4d5c32a4b27976636142128faf186e5264046846309f23c4c2cb8db8931700f41bd8dad00c61cc4383801f13160984129860318162c9cb094c0b933a02ba593c98b04b630dc00f8bb3164e1a2c4538d851b721e942e9883508192c9e4c58253003e557c4278ef49317007c315862f0dfe186c30e8741109e155232fc063007a136c2a9c6631665136e2c691530aa61d04aaf437b80c600f4148c01f0e56186413f96fd13160aaca68934f2c9e13b4064955f08660c0c3a0855523261db40d140638cca018c01e8df7148e1cc401e837b00c60a440b78e9d0e56186413f96fd006a53449a7964f22ee1684276801d0822136cc8d8c810142146478842918cca00f40318c7f00c60dec01e872b04fe5bf4a6884ed09b60a443328c8c85235bf401e934f0e5609fca6884ed003e032418194eb0cca00f4b7e872b04fe5344276861906f6593c208991b0a3200d400e80a109b645dc031873115ae3204148859d1e21157e15186cd295619c2031c66500c50d5e6a286831809018e1d0803d00c6157c1dd865f0abe00f4031837b0c961a3412d97c30c5e184c21286630e1e36b429183570a75157e01e806306f6157c5938663007a36b4291803d1b86295c6c284291cad157e031803d0abe2c9e3318d9a8abf018c331803d06f61c3c6d68db90ba63b4c33b828304b618bc21293a708c6468a031c37b007a007c395861904fe5bf4a68934f09da0324a7583030abe018c148d6fd0e5609fca6884ed0c32007c7508291070e068c549818b030e1044c8d86270a32302a2afd6fd060618641bd803d0abe0e7c2028d508abf09fc7598b27165e148c2e9855e9d6709fc1c381a30316061c75990271ab63bfc6b1437b8cca0dea74ec663194937de5238c8c86f700f41bd898b18ff198c5238ca497e30cb491d437b8cca00f41bd898b0cc63c024e0c6790d0230d2448cbcb077a317a445c3c707762fc2325c3c707762fd21bdc64b04a6098412f8161007a262c00f837b0b2215cc4f5888b0c4e22446fb488b88223a721bdc64b06f6097c772437b807a1cc4325826104b6097c4c581610e5a007c297837b0e02630c4ab97b3079a0a244e085cf1e9e5274bfb889f0b7e6484080983b03de199444549c18cca198c3838ca51b8630dc38783c70cfa490a1bdc52f0c96094c130825f007a262c398801f11be270431384111e9e17946fb801f075a03240398335042a3b241bd82968c97058401e898b0e5a007c325868b26663c942c885730c565db463f8071267a232420889ea9e4b192c9998ee49117222c38386631b7236148298c369dcb1d0401e898b294217946fb8741075a3ad447b464b9dca192c9d9812303613b96314816131861c041e697b30cca00f44c587070526499c3fa8663194a370c69a9857186d37de33282938cc60a4a4c5c72d003e186413f96fd29a21bdc228981d1bee2a4c4c586b695270984129803293170c0cbbb898b152537de396827f29a21144b7e94eb302d359e30180d082ab055412648918e82085c7fe84070c1622443084c7f8b2205845bf8199041a2e2260ec68d31d92e36315862f0dfe46425a4c01f129f18ac13a832b8c3618742ab4293ac263292141cdc30cfa30da0fec61908763c920d4d631129d034642798d88097006421d80d1050100f6025894500790346aaf801f0c4e1bfc37c81fc807b1cc4c5686851916012c39898ad171a00f4ba882832852034434286e5051a0a1c7cb8261052653f48c6832b070e5d440b3942903521a14ba8927b0d7613bc2dd860c8657359c342803d18fd0a4e398801f0df2255c75085a123090a0e342804b007a49ecba88b8d0d7613a49a3403d80961cc4c568b8d1f2e1a146b3864b01a2098414986df0656142cc3786bb04f600f48c6838702ce0a5c0c58187084a1c3c348902705062d2444993c2850759a43838283102659b460e9721023a198c5a54b498b76182a01ec03d0c4d0cae2858513003e0cac0b08075065363dc06442938a16007c4c840d180961cc4c568b8d1f2e1a14317959b009a034451186df0526142cc5b40d18d0a012c39898ad171a3e5c3258d6706523b940688c7f3189034639898ad0d0a18bc8c681672ea24bccacd804d01a206a60c4918481a31a14317975125e6566c0268b891f5e46340d486631692034423384631bee385a772c04b2ea21cc4c568b8d0d0a3e5c31494ad268d0ca619483390096007c28580c89acf007c5f3c337200e40647a18a22971b1cacb56861904fe22342188b8d2ddd1a6e34d862e86571cb4342850d0a16105419585fb27a211548aa93b8971b5dccb5680590c32007c46f494f959a0e8c634465584b60a62141c81d1026)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xef45ea49a187320e6c5858aef156e3b04581474993421d24c498bc08ecb0e7c661426d87960efc5df4053ad022ef2025c04b0186281c02986650cc6012c136803d19f625141cd8b3284db1994503866300a6012c13687651b3509b63328a070cc6014c61b8bb300960a0c1368d850796097c2148e5684db097c13681b0940f2eac02547c7940e09641978a788cab1c4c38a8ce881a30344669426d869a479a025c0530caa198c3328053007a1f1c441804a81a30e646a0404b8cbe014c1368b91072a1a142e1804b2abe198c01e801f2d5e180c06883a115cd2e461368053072a1a14aaf8663007a1c1c00f8b7319e22f7cc6396af074200cc57381251826334c27c9499084a3bd25b0c68d16c109b6029803d0cca198c13687c719492d8611d82e3012a566a136c26d00a600f4593c32f04b6232e53c83148cbf1a2464546558cbe198c01e8c4d003e0e645f38c6e8c0b0f641bc426d80a6198c136838391162242136c66300a600f41368383189a197c1cc8c6f2eea0e6c56943838cc61994029803d072a33ec1d08ae72eea0e7c663426d8cc6014c01e826d189a00e45e58c891d82317a136c0530cc6199401e83950e0e32dc66f8cfb16e633e45ef82a30d0a04741cf867d2b1e4eac66388490de65adc9e64053806a014a120c24107860f045e74241980a0f1c63941e583ca0e641cd8b0c83cb52bc665405380a6079430c801f04be195421d8433119623642ab8279048244fc59382b283cb07943028053007a19940f28b6104da007c1c187310f912d860f2805304da2d843b2860496c3007c45347bf8c32018a136c03503ca09b4332803d16c209b4029861900c60794332801f17ea2e443df825f119e19525c8c66503ca09b4398803d0f91251612f98148f7f199401e87070f7e0e646028d451722195427c82f28f7f2f8c6658cd716ee07dc829426d80a609b43b2c01f0caa4f14356d1e70ca710cc1a5855684db09b432946058cca1812329c66503ca181601e85098a120e54bde450998a20e84575426d80a6522c0f280530c32018c332803d04da0bd62e591af0262082c0ec876503a509b660887070aa6204c44088350fc60bd41368cf485eb1c1c44087e3072a00e46fb8bce84db33fc5f18c5119ae32ec366840d033e1dba12bc7bf26de39b42348e7a83cb014c4a280532d5a10ec342955f2ee6007c12b826d03ca00f4b5341e58e6262b4029861900c61a14aaf81e50a5216f428486ad0c0a16c427084eb05e91816b25965505e90796b5686190e52194cb8a81e484af095c46c831d8aae0da2136c053007a18640318685066e288cc1b900709c602ec1f48f3e83cb16f418e826c82871c3c3a54053806a014c30286650c320794bcd825f2a1a1a2c8c6803d19c6307c0a198152f3d050e332825f2a1a1a2c6ba86192f36109401e8ce30e0e2e7ca4c84f90732365c0a18d5083cb014c3028665007a338c1ca8c8c80a7079412f80530c0a07941aa86651d665ddc2128e5717eb343c1dc83c317e9343e60283bd1a1d014e75781e51d7e097c39897772a1a1a2c0298413302a26b49a385a09d7f079412f8eaf03ca181439897772a1a1a2c28a801f302a0d9c1b685a50272174494c9185051615c20a1d77706da015c0a18bcd876a2f347fe4eb38cee44aca864eaf83ca097ca86868b2eee4634bb6874106ce0db43818057120a29aa72bd3f306d9387612f8eac98ff173c278980c83cb0794302803d0e6219943e44b61af42358a029ceaf31ca014cc5e4657828a00020f2c1e50c0a00f43328eb283cb1814332803d0cae18645b08c7f03ca00e48958c51179e1c1c70e41e587420e5467f8be315d6082c33e85c127e204440e98cbb033e07925b0c6050cca090c30c803d0e0e31fc5b080392256395a5b0cb61072a1bd467f8be316ee19f47be4c7f884a10a4c8d8cd7072a320232bd7772a1a1a2c33b8605007a199432b8c7f1d673a741e396ec9d3b2f3c1de8c6298ff00f4a8686770e0e31fc01c8e57979e314470ec73f0fd637de0588c6298ff0e541d08aeb0416081e103840a979b0c9c1f446578cca109432b85539d7e154c1e58b648caf199401e870728921bd4291865716c232045b28c9703662f3464f4b61872a3a9c5bb46578cca195c383944916c2148c64b8bcd979e32045b28e1d020d2d861b093f08caf199438393f106c22f3c6408b6518765cc2302c0352ee6181432b803d0e62097cae24657aee6097c32b4b27818e5d32497c39f2cd91b76661839f1891195e39898ad0c0a00f4bb982432d5a109434286dd0cae1a445e6870707320e545e0803918aa19f46e146578dbe0a1c32b46ddad5a1864394938525ca16fc5b046578dba556c32b48758cfa079236cc3c9125d1816b568731315a1a1419b8a23281a181450f918d082a19362dd88748c0b5ab419b8a23281a401c35786ad18fe1cc4c56803d0b3a1b6437d864d066e288c80386af0d5a5dccb5680590d0a2c9c8c6983710ea03b430246d9ad5a5dcc12f8619007a4b945938b608c0b10f42088657230a1ab435786d90c0a3d0263fc7292ee65ab402c86850c3200f4b57825f066e288ca068c7e99730f2c1e38b54979b32e43838bcc997332e401c8df716e92f3672b867d1799395e72b8bd2979b2f346e18e57977a2cf46fbc3431d4d370e1de82a328921bcc79b4bcd9882) (q (ReplayFast.packedGroup 6 0xd4212977117e92fae4a2874896e3571409793c717d52b761ca804b01fa1c5456e85cb02621cc4399887130f600dc4b28b71086a54dc1bd8c0a96e31cc43838813315a3ef259dc52930c624ea56ec71500961ccc43b88450e620e54c5680370e9200d45fa4aa184ca26ac59d4a198b763a12139c27306d11cde1218736933723641b348d3889e1f1e2d297e88daf13e464046a1abc61a845814333827604a44ab41e58d1202ec19988d305b903f607e81e531b90e8e01a825b0d1a32e20f2c0fd0096266c3e381e52e065a9c09383a317fa5b5c66341e5933607943e388cf01fa012c38396a7024e286436b8f5d1f4a21c250cc70717fa32fc663991710e2529a467c6850a1a3dbc2608a1f0c8e49ec19c84e901910e8e7ae83a28f8f1f1c46749e3998e332cb0a86790d26213443b829b0ebe374416e42ad878a0f045a941e5933603f402587310e0e087c0f296a7024e278c36b8f5d10e20ab450c825f065616948214a199eba3e841d149e397aa2ff4663867d2dad0ab64f18f6d181a2b720f2c0fd1336012cb5381270f8e0ab436b8879107628641e281e50745286654e8b711e062dda156c2590572332c66386790e22585443b88791d9e1d7c41d832b05591b5ea5386d6933703f402596a7024e220c4cd949b10de44bc50c8aa1195e0c5c3f64caf8aea574a550caa1197528665ea8ccb198e3ecc657499b9106233eb53812701fa012c15c870f293621dc437875f225e266c46783b914322a8667d83d32c91266e4cd899f05da332a1d1d26107461c4457342ad95ba266c4cf8ccb198a0ab465f47c7ad4e049c3e346d787462b9a1edc3c107862ef2176c6790d2a1fb4ae997111fb21b3a07ec0fd1dc90ab64a484fd055a22f40f086d7202a0bb47d640fd873203f438a8fb707b62a847888c058cfa19e460240fd873203f20f2c67903c903f66fa96a700961c547db873310de44bc43b875f108a21c440e94db0572049c02584251c5203f2767c73310ee1d7c438881d1f8a536c2128e299c5215026fac68d2d4e3b3c12f8b3b812610ec21994931675341633e89a18cf62fe2113cdf5044e2c7a1edc39900963edcb538127006e0f6c4d04a198cf249824fac67d24c10f6e01b825f0e2a1ccc437912f10ee1d7c4228871103a0ae434680fd1a0a536207ec7151aa227d44fb8d4d0fda574cb8883db01fa28647634fc59a9635446a68fbf89fe3b1a7dec6791a8b19ec6a24d0b9a1631ba7dbc68531a25a9a7dacab707422f027d9c2a310993ec634982ac9f5b07e48fd4fa78cf6335a7d2c8131f4319f433d8bd69f270bfc1424f6d93c6204c0f9867d15652da61e283b916d13d761e283c316793d6630a875c8d4719f4c8440fd8c2a1a8c07e4cb985ba0b8c8918f5897eb31ac63780c518e50cae9b98ed9065654da4f1cbf516d5024ea49831b01661c0404945738c3215ca3a9c2ff0ea5262e2cb89e289ab00a426a48b990f622e24bec3bd197100ee01d955481171a2404543fb805e0fea43dc61b13150df61be887a8e8b14ac3a247af8e5a25f202fc05f0f5d0e1633183849e8b1c1cb7140d78cf2035a3aec70b0eb926ce61b89b29e871a0cb7041579356055a18dc9ab0635031638e80c49e0707ecaef4dd7878e2f52606c1f519892fd65b881fb153928de9e28057263d18862a59776824f049c3108035128a17fa160c619107d049e3108035024e375c02580370e62169430c825f1c3a5dccbcd90672eda2fd428a82b5221a42cc27f84fb0582303201bc13d146e55ec12f80369baf00d42ff8620824f097c3108035024e17fc8d98beb00964ccc50387150e6621c440e86192f3634162128dd70a812fae5f58bfb077a34125f5c3c307722faa467c3a315b5049e310804b006a17fc09388ce996704f451b97ce95430e6c55083cb156d2ff65b583cb17a92fb665783bf16d5049e395834904fe47141c6812702cd233e2ff8a0719661ccc438881d0c32097cbcd8425006e233c5f683bd1a0a463c6834bedad2a463c5fe48cf87860ee4b4a918f17d900de01b88ce9a1b1a2c3144b8f903a3c0a5a6cb4d18060f2c5c74b4d87860f145a64cb38e261c54b9183b919652e065c08d0d077e2e3a5c0c3c507722e027a0c2e305c20c8619082b69e7f3cd4244814b1e89188612f950d0cee3c922a2c705250e1514c72431d8c420c72792c04b09ed3c4602592609e031624293857f121d09ce381874504e53bfe2ab86b506d909ce1a5855704e62362772c39907362c2a48dc8d91235047e295811e9da70ef41e38c629d7f096c19682989a170f041dd8d0a9d6b3e4cb6596b89caf599c5e283c318d102ae05585cd1cad192e3258e9c9d673accb1a8c729d670ee41e08c629d5f1a543fe460f8386183a055c20b0155395e105972f1d6a028248dc91b005a047a16ac2d528092cee46c811e84bb0974a16426d84da2cec1de8b549bef044477a4d85823a46f26a0c1f50be92d965bb839516c9343e27186b6996f5664ac54c8b939e0a5a62fc7152d1919563888654986f30dc1ca9624986f331c1cf8c4c98270cdc14c82970d660c2c2024be38a5e1e442d893532c9616125e9d34b02960da25dfcbbf077a0eec5de4bbf97a60f1c6204b91a8860762134c26914f12cce29797f72da52bbe381834d2fd129e61b3836d02722362503ca0707860ee45e94a07995e) (ReplayFast.packedGroup 6 0x1a7c67d4053807e079407e804b0e0e0bdc18d8053054a0b84b8195b880a70c6c02980fd18fe035a18dc31b05ef00fc0f2804b05ee0604b8184f685ef00fc02582f706d624ca17bc0d70d1a079402980fd0b2200fc0258731041a1f2401a825b0d2a24cc35889e307f241120f2c73101fa014c06b98ad0b2227645f140d785ee00fc07e804b064a27d406b82e103ca498206bc2f7064a035c02980fd04ca0a94a6d836d06ce5db48c681330e062414326432586360bde029803f00960bdc36e8713064a0dac49988cf07b50c9606b87312b8a00fc36e85230e26014c07e82f7009608341928181315a0f6eb819260864b5004088944c85ef035c01f804b0e621b74ae28961131106061ed8dd71885035e02980fd1bfa03f402980d71e020602139c6791f4d060601f80fd00a6165c21b81811f42035c1f7804b2fb21b720c0c0fd00a600fc06b83ef009624ca06bd1af16e1034676c953726e6049409a895680a7035c07e80d100a60a9401f8325009606040f2c67d2e0624a420b41818d1607c493084250dde0604088825f05ed035e07e80d100a60a9401f832503ca012c5ec867d14224982029c0d1007e012c39882732b8a035c49989910cfa014a4c8d26103e21c4421296e7186d24ce3988991006a1f2461b86792dad035e39882ef0e92264401a87c9186e585427f942101ad09ce068803f01fa012c39886ab04e61b7438992610cfa19e43e4899100a509ce21a83ef02623bd2068c04b007e09cc4998a0713563e849308711169a2da409380d096d3012c9308429142126ae02582731266281ca6d8425135600fc07e8b4d0cf219ec20b8cd6969b012c93081f11423049cbaf4a078e62303cae2867b133710a40f84933807e03f44998325864a64645034933807e012c3a4899b181e00d44998c3710ba21cca53499b998a0f04625427381fa012c139948b133527d609386549337303c33d84f692671cc44c880350f923ec461b4273807e03f4025873107de46bc0988a07315a024c3468273006a096c4f143ef85c23adc1b5c2ad18860f245b5432596d22fb2170cf5d17f909ce38783c11892312c2e983ef111d00fe1cc803e83cb3b64139403f83ca00fc1928b4d05c21c5407e804b1422300c9308681082e35b2139c13704e50c9607e894505c1079607e81e5054a0b820f2c39906d600fc6a1871501fa012c17082651d6e353c3998871103a27d49c58b810e020d2cba280b30cfe35b40f28f8f06490dae07e991905c3565401fc399007d055e042808105c100fe01f836b02ae30142ff87151e21055e1b5803f0bfe03f40ab87150096498433e893286d7055c18dc94501f900fe07e803f02ae0a964d58265054a04cc091831b0862266a152c2650d1e0dac15287012ec527d6088813302462fd42a042a584ca26ac1b582a50e02573a441c2651d9d055e4418157180a2e1a0abc88302ae03f402587310e0e27d46828591072a1f245ab803504b619e434a8c370d6241a4c5d87ed109a398cb794d058e2a1cc417787c9006a1ccc61b8b2789fe21dc3af8ec693eb00fc44187310f9200d412d8c371bea16b2441c04b1322220cb348715072a27d45e049d98b2227624c8c035164d232e19788ca807f055c01f80fd0b2226446858be3041a04bc9ac8591268e177c004980c98ff16445f149918732342c63f96691322012c69f4c7f873226440258d3f01fa055c01f8d0b132230442c887150096090463f873293230e644418d0b009634144c84d0b8732055c07e803f0b22342c4a28be29a17342c38a804b1dca303a685c15701fa00fc2c88d0b17c716ec2ef8be29a1703f4c8c803f02ae1c5407e804b0e6262b4399859110e2212c6854c7f90de44bc43b875f0d2a5e0463f86ce9a174d1c2ef852f1a16592cb0d4d0ba68e3acca408d0a9a7f3ef438383951026319c6398c0d90b62b7201fc3990e2a012c01f8d05181a03f44a2803f1a0a2e1e38a804b036b1d24930403f81fa00fc75b81e10e2a012c38387331a7e21c201fc71500961cc4781871500961ccc43c883b10e220743fd81e1057203f40b78b87036a3db4ad78429007e15020dad5c318d900fe39e840d09f2609425081b5007d3db63468a6e9e07498433d898883c31a34a2b403f83c200fa772c67b24c1055e1cc81569d9f1a2c1b38701069a0d2c3168431087200ca714c67d179d37d614d884c95bb1a5442a4991acd223a221bc68b1db210d4bd5975d086d259630a83848c8f1a14260c4c10c8e287c274899082af2b7438a80fd009625940ab87070e6621c469f85ff24c219f460289339266105a69fc81d13560994a6d836706da10941a6834b022204cc019854108624e1cc8b8d3e82af259456e871501fa012c09b809302ae30362ff9260882f105c12f870131b52fd6212831a82af024c33e8d05126609ca049c15713560994049938b30f610ec46c496595ba1c5402587310e0e0e545ab873310e221dc40e88450d462f0460680352b8a2fd439886852d5e21c44b280fd0e0e56c4aaf9917109e3ac44c44dd190f61ad445c4caf952654325f5c69500c92dc62e3820d0262165cba74add8e2a03f4025873115ba0e54399887110ee20744228b7117d6498433e8945181b30345e04beb928a57125b8c71515ba012c3998877108a21c440e839501fa1cc45b88beb32323036635918f04b6))) (q (ReplayFast.packedGroup 6 0x152c4a74349818e2d22195c32b02fe05d4710432b9f2a05dc71c4307839a4b6c07580bb021d0c062cf8a7b0b4904e61f1845d0272003216fcdbf0ba636ca16dc7a70b7e38d401942d5a50648ea157c7170f410996243890c849730fc6e48d3d1a063b046d141cda23a01d4024836c821f559416d4057821e015c99985712389015e087805713ae479c12f93c50cba1bf4380812f0322060c2c1824b0c5504be0c6804906f9043e523810f025e48ec2a1830100ae26b42c88f2304d23a6401785310192479c0b285e30896546a097c10f025e0994346836d0e860734103412f975a04ba13ac4ff19ad04be022810f04d200c402b865d006e04bc1058275055e097c3bc42af80ae043c01b804504161694508820f064e479c06486fd059213ac577412f881601140878269003a00bc02b865d1ba20abc097981505aa531a157c10f006e015c1a48275805e1ca44694251877a4c04c34422f9e92289a087ca47021d04e64948306821f097c08780570272275c1b386fd0e060db420589f51e920944513413982720c9c13a413986da043c02b8407268a6242087cbad148e08bc08782af05be0cac09c840b069a227c1c6931b082e21a21c6c51101c612f21a6c22f021e0abc09c96ac85bf0b7c02242af866e043e087838d055d094614c805506ca09444c38649052d043e195822f09be275c087836d06d248f41a6824b097a106435a410f845e0cac4eb838d065a5af412f889f06ce2594125810e86570cac4eb822f23ce015c38186fd069a1f1c12e891b04be2592195c22f04be0caa1c6ce1d045d0e068fa84c4845f291c5d6822e84e34bc42c0422f845e09c41a4c32704be0d9c14a831d86960a12117c9d700ae08bc227831d04be0db4c729776863b0c7441f834d06963bfa117c22f0692097c02b872906da0d9c381834d07521f1c2fb89612db615f21a4c9d704e2015c18e883f069a0d2c77f801d06920a1c4a8434993ae015c18e883f0e52522c577862106d90c3e88d8d8d09f23702157c25f13e909c69e291e706ca0a62117c22f14f6015a117c337045d092e37785d0845f015c2058405055e08541879333238a09c41a4824b02c20f7c0c78381045e030413f9830861f102c20283e90be60c3c8c398de87034c0cc198584855f102c02b821d016e0abc2d28aa9238a09c41a494a50256255a157c4050816087405b805715524ccc8e2827106921cb49a2822f22ca0e0415797f8845f1cb41c6822f13d6110c99f92d730c92aa6202840b13560fa2508cf4931c60592335d1090cd642ca4ecc08d30b911764ec845d08c211ac86449d9a18a397c23290c2906320c47174987aa2e261c0194971a9ee3dd42308f7689af135c2668e7a92d753cc70b493392d625c47b941398d0e5222033d2971421015e09c806700ae0db4146840b04164a5a09cc06700ae04bc09c818d06fb396403a4275a6660fa2033cbad00ce015c13a923b0a860df42d08aa9250509d62ce948b0b4503ee7eb8fc91c55019e499805700ce09d42e689ad086203ec134427580ce015c6598933135a1bbc4ec4067948e015ca6d804504be18ac13a861d0c36019a503ca07167611a42358e9096773a1c236910c9267015c1be89330d0a00dcb9a9792926762b402b437d841604bc1be48319fb611ac7e5445d9cc21174732413f90624df202bc057027e097c999836706da01143298932890f121c064493384be0d9c380862a8647153c3a0862c860f54cc49981752a5a389209fc057027e170c9d0413f80ae0994346836706961bf4381948b064604fc16e83072aca26ac201413f86ce0db409f870126e6643a535c5c9098522864508e490c6e3942184c309056128460c6836c940f43b4874846f1ce50df61be84069063511441848a18c7222824fac36706961de2067c0cf2421278e2f98458894b1294b2a496d92da0ddc1b98fba92db3ea483a402592da009204fc68d013d276621e851508224612335c66b222d26ee98f836c935702ec10e49918be647cc28e49658d1610c4a6c405784be0d9c1b6870112ca4c7c02b862a92cb097c1b6836706960d343808703026618aca4689050e8229aa2d5d29728d9137e26f85aa813f0db409982a5183a0b7404f80bb2ac9258618783e886fb0da41be81948ae30a342b8425784ae3aea494c17712523f0a499cedd1f8524a623584611f991de63bc8404919f05f40bb93d48ddf015c02c836c8dbb4b74205461fa20a43bc33590ac88471c04211431d8e02187c18e464d955e2bb4c5d8afe8c1f0a8c79b45f3818e0fa22bfc4fb085237ea21bd6dd054a634a209d4db0a96024a1fcd4db04ca28da1f7c72d0b220584711436b92ae2324a52413b887604ec77a4325a0522dec9a398910bbe15fca06860e85ef14a459d84130b6d049e3d388c881fb1c443898d5680a71c4c4b2403f85ee014c01f832519920c6c5ba83c5137603f4025870706d633541528be10c8e049c67f8cf90d021a5c809436b85ee00fc0298cc906362dd41e289bb01fa105c0938cff0be633e2192c03f00a6332418d8b75078a26ec07e804b0e0e33cc19282f7054a2f8420b8cff062e13fc34093ea864b00fc0298cc906362dd46798cd503ee0c945f083c50e0e414a192c04b064a529c01a8cf8864b21e441d98248637014c07e89452b290bde029959483cb0fc436840d78d2a) (q (ReplayFast.packedGroup 6 0x15c62198f3e8a6314c41e483c7153114c655883cb1535137e4098c0c89a300e41e484d089b3154c27b44d1ad9a00e225dc86f225e21dc3af83cb0792248c49084ba898b304493044bb85da00e2255cd9b088e3642252cd191a6234a48908d34892316ec2d944879aee0234610445d97fe19f46b0444b92ae276a207c58d2791004e207801309a1110e255976e886f170cc3d4423985602346bd441da64e1e621b4c369182a19fc61f40b9817222f21b6c36d17260efc68844178b2a46fa124c6810491104e4d8848526be5ff40e3988929210fe66c984471b390f9e348947e8077291c01d43a989fe13ec5ca437d888e187a1b6c3c507722e121b4c6830d023632152c33905490d2e14386de86433b1c8f49628860f01b425d41bb83e606ea152d4bd0dc1097e0468dcc849b227c376986d284e501a037cb0f00de2e4a124c3c3202508be063828484372cdc34a8b3884035abc09141cdacee2884051417fa23a0a3428986e4823f61f4352893a807700ec12485c7270a00ec124811f04d2515405b8057063609340e68bad091e1ac41f19807019a05fc471411f975a047a0edce111cb905fe7e081771cd5047e018824d0d6200ec02b831b07c609242f49807019a00dc12f894506da0d9c38186fd02fe0f8c18d9807023e168486e417f84be0d9c37e870320b60db44a281ab0d1a0c1c7a08e6b038e072c804902f03b605fc100411f8636601c1f180310b8e0ad408f90dd054a40bc117818d0c0e104410d42a582ea05fc7e08e6b25b661f450881d4849b479c01d8945234e00ec02b824d04d2030405f831b0d6e0c82126d3c50e020da401d813d0696469c1be805707524a64186831b2a424d3c68795fb300e093470e80350b420cf4a2182a486fb479c394824900761c0c2e398cd268e177c13484192c2e2cca1a6c0c707cd0c8600f8087010a0f8c54798070ca1092601d8057064200ec124834d3159011e023902c8493092420e836988225e6a1b2cfab2b8d097631c863720e5092602b83e300760c6c12e8365006e2eb44a29807019a09221b2c3a923cd093638184228493169486e400584920014126425d8076015c12e832184d21704153c2a72099097601d825d09da00c4a0c8321315a1cec39a86fd0e460da4a5e86bb0eda2702190c03b04ba106c1b286b1089e0c821b2c087083209a212ec03b266209721a6c73b0e6a1bf492c8369027a0c02190ca3f2ff909765d6825c863b02ec05e86b884bb00ec4a2803b315a0972152c3e3054a42dc78682bf213d0bc6181833c854b0f8c2ba90d121aa436c78684911269097612e8515054a4d3c0e642a580ae0f8c18e827d807e601a12ec03b006e169212cc2f107b24a44683415591ae11bca768e7e813f3aa446e90e908c6438a024c0f3067900ee024803b04ba0964152868d02aa4fdc1a586fd0e060c8404f424b9cd208de86b84652199086e73590c708d643620afc6951b450556c8882dc82734d5c73c403b9756012402b83e304ba00ec01f8bad04be38744b280cd300e0d9c358891b1bce0cfc54789ef28f6255201dc049007637f402b85ff07c609740528bad04be0db41b386fd0e020d2c01f8437056a601c09c86b1019a379c78790a520b62204161912f285630e209cd7772a1a6394208874129a2583cb9c85f704fa4d3c271833d128e1822099d80907a60f54658403b975a00ea091c2991f260a5201dc25f007501066ec8937127100ee1b3870131b600ec1b3834b00920db409981230272015c1f1815f300e092c16d85152236435201dc3670e02636c09c804906da063c0c88367069604cc091805707c60d540af980704960ad416d8515014a446c81590591e164274732803b00820b0c0aa415f80ae00fa09cd48b009104ae2dd9670823f2cdc57f8b3928062b0a087c5b30b721d0425296970f5901be0fa81f31ac9019e6dd85d31b5d012608f81cd00de04ac024811f00ce07340768237023e0734037810f0257097c4dd410f823e073496d80bb01d604ac9fb82590e061bf4087412ba3ce047c0e680ed01d6288c08f81cd016e01bc46c80490b8661ec08f81cd01761c0c02b97e30dfa535c1a58bd3009216240b5859500ce152c1b29777007e4d3c1429807019a42948178fc1201241ec0ba92e8823f015c1f1811f016e086c0af411f8256047c02b83e3175a097c51b97712eee00fc3589807019a4372095d3c5175a015c0958a81023e01242d0825f0cba0d9c98f8a370dfa0074bbb8455045d04ae9e28bad023e015c1f1825f06ce4c7c51b87012d4a5ddc31686b10cee00fcc0380cd1bce40bc735817f0c99047e08f93f704b24f1c1be8413023f012409c811f1dee0da208fc1390092170c095811f0d5a153a18ed0d51cce1194865411f8e06047a09cd3c50092170c02b854b027213649c2825f2eee45641b3831d051d04e602485891e3a152c2e1805704be5ddc09c85fb17a624ea09cc13928121832024c057043e012405b8b7d039a057e713848f0102020c476800d1d962292024c04907f201249fb8259278e0df42098049869a105c9e2805707c600fc10f815f039a0124ab180eb263e0a2439d902712da33320afc05707c600fc10f92f102be00345d68ac315fe2bb459b8de51429105e1a68bad0b490e367dc817520550d3612f836d06ce0d341bec7010e06194c191434d86da) (ReplayFast.packedGroup 6 0x27fe291969b0c011b0e38b869710ca1b0ca3f49f98d2e51ba4fac11d2c09276e6aa83c11921275e291871d0a75270638b89bb888e174c8d147c58ba61f1492a431d8d2e0c724d0c7190ba65e54b26475b8eb60f4c69e475b9b8e1c5c3a685cf0eb50fde1e083f719423274641498b9ad60f0465349879aa60f04647497d9ae20f04656496d9d8e210642080c492cb148c2e991c6863b0794ae342f1863a0bc2183c5c9060e29aa485cca118ea320c4858b6683af020404185cd03ad25869448924911f171c2f0852f0b41160e89a85828a3f147c44749518e5a05841d68e0b07ea17940644907986a30bcbc88c26869f0d3c483494f873e326c5e5971d1949251eaf38038928b170c1068131171a262a135c26b2f7124e64de83e4926f63ec4ff44bd897a1fda131c27f0b22605c5be82628b070fd449b858288a30eb40b0858d0e720fd422885bd11ed24de22880c891d3058cc574413882600ca0f4c3e503d1055e6c88d970ba649549b685ee825b055c4744097825a025a49ac3bb102524be29486e292530f245ba4921a19a18f483c491b89fe3502486c3bf1c01147e9b6851e920f09dcbd948e9ac7a31b23b2c8e9072a1d92474cc6b0732312246ec6e10f012366627845689934d1c44f84c891af085c2c884bb16fe0a44038814891a7229498c48bd978e0f2c5ae48a581da14623e3c3430db102b65f780ac864b162419242f78b7a0bda148c02f052114ae8d787c68153006c05440698a5601a244ec7091b851b2e38c86ca8abf19f42af48698cfe2272402c719100920fe33c8a088d371a3434d47c7aeca302a054c029015117e638c85f88f4306ac4fc43858e260e123c0ca9b077e2b1a371cf230b8e178406446e187920eec54f46a59f5e5f5477a465d8d2e215220fd91d083d10ae50195770dc6028a182c5912ce907f603280350f31074e24a852927960c140fe40ebaee653bc13f96fd052a03ac17840b380720e7c0e940658cba019421580b283a75b4401c4157873e5f1a059c7310cba02cc0e9803b315a012c0ab44d1818a00e20abc6ad0e221a940da40b38076074c032865d235e03f402585ff036901963c081d30076012c3988707016606a44bb86ad2ee21c44268873310e2207421488130a820d7c01c89070d260192059c7810cba0c6c3cc80b30dfe1c0430e868d27423d040ab86e1039262623ccc03b03a6012c2ff874909ed1e0632e81e10076074c2ff842500961d24930871103e21de6b048c888dc31a3437046ef825a3ca2370c0b30c3a255c04a8f408d931a0433f8bf88d5b3d9c7ce465d83a600ec025870f0a66197426846a58e6225dc2e8867f2c59197632f85ff925e17fa329d871121d1936a3b8a2a8c134f2c77a884f0b4517feb9089a1180509962c682648bef170c8a986488b0f03f402585328ad7574401c4533996e4982268c533073e13446a28d6c89a319fc33c8d4289931cb42dd84c90ad63b5a07ec7130e223d8c07e419982c216440cc43338dfe0cccabd44a58c2a183a24fc52708662994171c43b08660daa132c52726fe1ce40b0986d0ae610cc191413b82761254132836a83a7074c196873105c662b40e9831b094a1cac13f9777093e0a4a252c73105c662b4608803b009617fc39898ad18221c3c27b8543079a084c399888f23d621dc2e7875f2b0e13c451a864d1da61e0224fc72b04fe5bf419394d108a21ada171c1d3065a00ec136804b05c60f7e60884f685c70cdc0e9c31b29de074a136c26d12fa0f2459f42dd930e00cc381844f0b0d074e01d804b0e620f7c26885cb315a17dc34682dd05c60a6c04292670112187c212923b051e4b6c8d78131149a082c38781d3079a1ccc0cf852910e21fec8f5888f0b9e5ff423e84a50e7a127c68a83bb2c7600e2252c70f0e6621dc40588710fca0ecc30484a48c9340a436485270b1208a4532814087bf0c6c26885f70d1a0b7417183df149a4b6c32943df87be19222fbc73109a262b460885f70076012c2ffc707293621c443b875f102617fc3254653a4ce0a3a31bc3a3051d1346268868d05ba0b8c9339357051d1346025803b0bee18dc26846518532566c026862e89a3304426846378d0a2884c1b45f7a47600ec02589dd0cee1a1434684d19e4a13442a94389a4ce61e41c4458182c216442b944c98b763bc225dc2170b22065e0b0819687471324201431b89760c6c2c0868d097600d41968f3919710e3e3fa832d0746082c1c74581807616045df8d731e49160601d85f709760e54b3687150636012c72285812cda498439988770ebe18da2fbc4bb00420c6a139c2730bee33fa326c039077634e2324c2b72eda5d72304c707102619e430445ff8bfe0eec1e38bef11162fcc7d88be88bff00e405685ff1f62224231bc039015a391c2ff4621884a5dda30fc5cb01660cccaff46098cfe345a2ffcbc3077a315a2c0ce9d0b0102b60568bc88ba317445e78683190117de33c867f19a9178e1e483c71679174633f8681178513462688405079a574a2c2c2291e7d12ee01f84bb0d1a58ac3fa8035065a04e225dc03f1c8a12ea2c0c8e918a1136626c83c9078e2d1226ccbc507962d6a25dcc110076012c25d84d88afb5cacb3544bb807e30441f5803b00963c9426884bb07920f1c5a1870f17d512ee38787330afa12ec5ac457d97d613422bad3d92796)))) (q (q (ReplayFast.packedGroup 6 0x1aec16d827b30010e06468806d0e16004461f83c70c1e3a0c6b884791b8e5b746e48881288244bc1f9875b061e505a036c01111a20e0403685e58e565ab413f829280db23440088381315a003c0368b7d0e161a1405386670b3a174c2f284f11d4a5e8c3cd46679b5e34ac6d998491ab917962e985f92e16614433e94cf1b8901b65ba8a4e801f62b42ce83371c8a401c511824304c201b4271913f0bca003c5b181451bf117966108c2b16a21f1c5fb43818e1630fc6da8da3078e29d4b6e886a83a71c2c294838103a616343338685318e557cb5788c90066237c3d9824d02c65794c6189bd0bca61bc9e688e88ccf00444688e830c96183e2138dc7187e5b746e480cd0c2a183c69e438191a21b54385801106de199c34298ad2abe5abc5be8609084a1d441c085d30eae35ec61d8ba8870362b4b84875907011d4629486852abe631c46487b31691199e3858c3f1b6a0f1c33346d58a521a2c03484350b465d7477a852b0c1204d41ff4667861e0da4b85406f949a087c5248b63028a56a40378f4c8c475e346c645d78e2e2a0a0aac1552221136e43d884f1d610e066a38a7d1731074e9e581d3093d0b8e06881fc8277526c438884b0fca04ea0a5c42709b600f434584352a020e04a588b8b0296100c477893a82775cb434a85cf0abd004609d82e3002112ce34084f685c71af4171803d090b02b427b4445a3a621dc42284d085c75bd43408c2e853b00f427b4011827623446508c330e160f1c34084451aca2a0418b829d069e0b8c23c80111b7511e6075827f04c21eba008cc3319420f1c3408d65073a0dbc00842e382c21af4355858d02b20c3c2b98741303a0b8c25993ea853b30cc6d48d65073a1a041e3870b14e229b41b780431b3216f42278dbb0e56186413f81d316765344b2781850539113e385866116b5111661983c70e160fac619868114e229b435e836f084e204c4408dbb10b6224c423866113f21a5c36895f32b8e140c27a831303da1ddc3f983dd089236fa210c61910f6593a1ffc485060d07e63308840827704ec1ff81f8883310845d643ff807a13fc1ff86810cf2465420c85d30c3203ac13f98ab184e60742278a92883313fc340949b10f220ec2fa886f225e21dc3af86bd0832571c1f98bac8833253c60043ff807a13fc1ff96fd0d2254aa1ffc03d09fe13dcb798eb4874f13fc59993ea83f304ec0fc872b0c325bf4075827f0cb214842768a93089e104420d84190c4e1d042f385b083f32344b6084ff074e07e43858c752e76329c15783d318c90e9e35e96dc83f313fc35e86a91ad630e4066850482771af421384ff11a20ffcb9d813b0d021b545e8413b827613fc7a296f3112104eeb9d83eb09fe0dbc6538993074e1a5c15787170fb21b3c1e6919b10ba218c2e785d70ba6202441d8c990a5e199c56c947d0bea11e40f781f503f210fc2228ec916ce57947a782e50275109e30c862287ff13fc1ff803d084e1b5635e949b10f220ec2fa81ef05061406a4d88770ebe1404b06442789fe3d14b79888a87ff1af446896dd07fe1c2c27f88d1084e173c36a937f14421aa439f8d370fd62544297866730260f3444f8e8d033e16e236ac5cf144e1c2c27f94170e7e1fac3548c39166a07d45da85c11a6e1e440cf86cd1b891aa627f8baa884f1c2c0489209078e30e21ffc3ff007a1c3c8cb873310e221bc89784270d0219e448345018d2e0f34ac686d4884f1c2c49a8813078e61aa1ffc4ff11a20ffc340842687ff1c2c27f8427078e0ffa213cc39045a30aa1ffd2091756019a034c06919520decbd542cf8ba629d44b294cf113220a4415850109e61ff492a881d106e1aa48de85ef023a484a116c5d30121045615190ae80231a5c38b8661022a1c244fc921528fe219440985030ebe2cfc3688a01140a0eac17580110fb104566438d4b0e162d6a053c08f2fc2189a048c5ed14c257ca021c5231efa1c6418b978d289221ac432873f13fe18042168427105a1eec3fc811506c2210c167822d0eaa1d443bf876b012254ec02180a707fe14149f581530e8e117c2b247758d2e1dd24bcc019005e058c49c897886f30d0c1e98378975b301460186811ad92eae33089f8936f26dc3408226972b19841574b8d886210e44644381a302580c1c04a4f980e30cc6158a4f18410676bea819c970f2ee408e8da09703367408e8bb496fb3b84b624b75984204745a845f18a461c642e985f096e30f24b6c4a4f949e0fcc8d445f196e205ec0ba85f096e3148c2f791b9106e05c4a474b6993420fb49ff4b5b87821b0a135c3cd04d52d36114829c92e30ee41dd8c7486a30d44c58496b92e225aa3a2c2290e892d2619b8b45a60e4f32447d23b135a223c5c54b43a47624be0dc8327125d2d062c489ad0c912cfe42d889306392cee13f9689070e47946f74b3387fa57d2580d80102ce0e1a577cb411a212aa664c8b29073a357254ccb351ad60e746534a8196023592535d5b5007129965618bd1073a301a526cb212fa6354a523ca1d0782265251fc59102c253040f496fe946f00ec2c889ad11ad160e39581610b220eb42c14a3588fa1b9a417c82f107128ae74a8c6507922e12513ca2117a20ef46324a21878e0eec5fb40978416025a50ac5231ef9284627f85f894133c143fe410582c209fcc0b9543020a0f92420c8411f7d) (q (ReplayFast.packedGroup 6 0x6745e88cad18ea090418b83af0e5609fcb7e80eb0c320a4c03182ab0d22090c641890f007213ec2cb8aef0da64fb43bd43af801e105c0ce8bd1195a045463a8c99194e5cec1d7859700d2320c27d912910ba20f426843af801e105c0ce8c99194e32b4b9d8bd1022a31d438e84170d2e20bc152c3d315dd067608a800f082e5b040ce872b04fe03ac14982ab048609843d98699121e0cfc088859715de0d8c5328a6b0f9a0a8c3f183af079a2c020cec115001e105cb6085c3054a165c034894506d21c2c24083690e1611e4262819d089e36d2262c36910ca205c61c8dc71b0e0c5c27d98951bf61094296419d8e160da423c819d0e160da44328845088e113c61f8d8d011a131429697e11e251316bf2968b1b9112066b58d710456351a152c00f082e0454b60836f15523a0c5328a990e32198434086970e162d6ca3f921510ca07b44228849002235ba0acc5c302b10456007811507c20166240833700b21a147228a230bee28dc152911d0653142c194448187c2109c2644479976a2eec5cc822b8cc21a5c11543e1a8e626b42c88589111d04560078115066e17948038a230a16144c064986f04f60f84bef429f8b420a7a22ec08d0002112e91b8a0307bb59dc14c424d849a2b0a08ac00f07d60dbc08a816f26b60eac51387db101a109c453844b0b8e0f72225d35b114e57242138a2708960da422e8c3f1b6a32b45dd8dc71b1a368c69e8719088e10a4bbd83432346275c41085d90c2a185c40b84812cd5117610b886b1102208c897845d24be571a22ecdaf1b3a5dec6c3444ba6b617141eec0cd2dba5724bf28321187e36d46568dc71b92368c69e86150546148c1a18fe70f810c8610b8865242a51fc3af85cf079a18341f084f12895045600788d1084e04542d089ad053f05145b180cd0d623e2208ac00f053e2d0c08a429f91a25b7208ac00f11a2289c21381150d4a0a7c5e88cad1932329c5b38c832e76111c27d808d13f23754a7f8dd2853f0a7c0074115884e23443458435022a5d7406686b10e160ad4c3b8de0853f1c2c08a86a511a2289c213829f187e36d45dd82051b8e3634223808d000208a422b80cd0d623c6214fc8d12fca1c2c2e183eb06de1cfc43287eb108a21243af829f019a4854a3f85cf03da0c843308d370abe3712190c32110aa361a190c0110cba362a14fcc15187206c6330865c822b170c4688a27084e1a2c21a87452eba115c75880cd0d620ad408a97e50361045661f8db51b8e34f46e48447022906c634592150b9e143cb6a916309e255fca378a930361093658c814516c6028c2298aae833b48dc265819c84832f443408cac82971a7c33e921480231f0c07a80110f5647f2036c73310ee1d7c1904011889203d414f83dc801f01b400782410022260c126954b007a25e40a584f6849b09044688011001e01b44c186852a9600f42f280a731fe09342ce90fd09ee111c73b845c849b0904007803d293621c4036954b025a1c1c0b18d7f102509061208127824e1794126424180da003c00884271b7230c401e8d31294e21c44258dbd1ca65bd4481414b889617fa036c00f0e1e01b412088d1315a052c007803d12f2112c2ff853288971a14b57982d07cb21ec0194241801e00f4387814b00220904930836b975a10641cf8e28829701b40a581279c8a049c0e9c26103a5052e007803d293621c40a587070022192c9988c111025052e008855300da003c01e88d107be14bc01e870f084e52c42df814b0f4e11547a78b8b06d50e8e34f803886d7173c28f406d80da003c01e88d10bca62b4387873310de21e4897824d2cd20dac93083810ad619f4bdf438190761ff453a87c514650dae00788d100da0dacc5685e5049a59a401e870f0e6621c438385ff10250dae0b185a300d1093619b90071446138c35d94bd30de09ecc7b83a32fbd058e26d861d00c501b6008800f007a23440b1864b0e1e1ccc43c84f700da3fbc53a8c2882c700f438786d50c961312036c67d1b3e29d46d8400f91a201b40088dc1001e058c02cd6ad2ee601640e9c27f0dee2324c5a8a9282c723446198127194235946dd83c70e1634cc1e99852824f1a1419b8e45200e288c271812710f62d22093c2610e5a2a4c464816330de0e2a007c06d11a200446e088d11b521c646508c33078e1c2c342800f1aca2a040938d9920d619f46df41278d0a5abc61983c70e1614a4c63955f0daa213c0198d8319461a0c0cf8d3312862202007c00f0daa1d42082c6151e6d01b600888d100da32b434296af17a262b45b383cb020a1cb429780390cfa074cae48c8f08f201bc63a8c8314fa16fcc16887b024e173c01987b302c652720e9c72d0d0a5abc2de98c72abe05641b588df11922b640b18619049a07d47a893cf194e173c1e685d6820b2f441e58c990ba60414ae48c8f14ea21ac33e8038820b5abc5e8955f0daa182464184250d0613e420693d71bf501be34181b280db23440e9806d070262b423c806f020a62b45be98ad08f21c2c4bc82db2e122204443912f06760f92037c5a500dd0f964bc98ad08960584342826100e21944c7b83e53189112e34296af0a5e1cb4acd844b12ae00cc121833f29fa10441b193d317025d9c5c342db8d0a5abcc1682da88f31a14b57852f0e5a0cdc72290071446098427184790c32297a23ccb4930de) (ReplayFast.packedGroup 6 0x44bc438881d02a610940ab83811305055e346825b0c5a1be4380975d07121fd20a9d18f2fae0cb40ab41219b4632b45488a951b820b3c6e3400591a2003c01a97e504d616740298005007a1ccc4378879225e04841e6815302b61de453a8e7082b7096c19687f502b618da0a9c03d0d62045634b9116811f148c08a4005801e00d435888d104d65724346825b019a00140478d6b1b8a36ec33c8b68811f16740f1862d011e054a0f1c59d2fc2054e22390fe800b2344135859d001e096c834805302de0ae41b783eb065a11fc04b83ab218202643ed87d90fbe1e8c3be8767000a46741b08e931f12060c0c681492b4e3f840f180f702a50a0e349946e84d73db4007424f8cf25122090c71924aa571c24d8db68137148c135409781361a3c10580972c5650041278121082509ae22386970cc21c64bfd83d3112622543f2882b107a239c984856325ce079a0d4c679089d014e007825b006a234402981fd0022074c5548e8912ee198427d896d14d5014e468800f0d1a00d412d801103a63a243308053055608ec18886970352168435890ff088e2aa43f680b2835310d430f405391a2003c008826b028a1684524803503a63a243308697053e1ac4a4d80b30352014c7c488710cf23a6c3508c6a84d719bc0074241886a56420e9c6ad153100463468010836b0adc3fa41a384b61a343fa8c9502b709dc13d82b68087174c42c401184b61fd49338c94801f003c00883ef008503ae2c882910b02068a021c00f02b603ac02187310bca62b432385ff0b0d059e2238f1682b703ac02181d302b617441cf86c906ad056e02181d30f32094c13080eb001e00440ad85c7007a26c40da872b04fe5bf430c89731d421964226816683a703ac02181d301d6010c210803d036b03f40da420d8b86165c6b386030866153a0e9c36b0cf210620acc59700d10456389961110de209c43b8845007a111cb0686970ac609ac32140eb8022003c07583e1069e160c0ac88d681d7003c008945f001e010c075923b03720c9c998879904c2094c4d886e281d7010c0e9800f0022109c2e280430e1e229c10b803d0e6621c4437881d225e03ac7f78283022a083433e8db1007236145db420d969e30a46c28bce822b14048f795f281d709b414e401180861cc412098ad0086045447d811500860a4c07586ad0086045401e949b10de44bc43b875f108a21c4425820d0d020dbc00842938482010c39898ad00860454398829312ee00f4a4d88770ebe23ec01e865d10aa27ec35642938482010c39898ad0842010c08a820d11f61a0401e949b10de44bc43b875f108a21c4425836f0d5a004618e960d2be607b400880b28483010c08a820d0e6200f4b34824112ee1a0c27b424180860454007868b0482130447d4241822a010cb34820d0e1e00f4bb0420d9f6a0e7cbdd4115801e010c08a8337041a07f43428a2302fe144c194420d801e0454101c337143d045600780430e6204540adc04302b6074e136803d07bd056e52b800e822b48ec497888e813b1a0cbbd84290af9014604e801900a222e2021c1150086056c075c1d301d5056e0ad86852d5e010c00788d1022a62b42fb8f97075e16440ccc581052206620adc00f00860fbc0ad419982b205842c8892d033201c401989eb0822189a0d1c34f02b21644345819d2b822dfc106892c833b01c41f2415b801e234408a80432d823a0c5328a990d0219840ad897709f6061cae489f8830f162424f8b7a82b73a0c54c8a650ab25b042f481072b921a5c38b86610d0221944fc9215049251fc3af850309ea285c50d81ed0da20c4c2ee41078b12056a021c0430bca010c0ce800f11a2572408a96c1315a191c0c3810717a2326464185230d065e32083d6c12b92061cc568685082a068c6158d7b17521a0c214808d020e565c23e819f20f9068e34296c12b92061cb8495c92d821c648354187b15a10ac3428415014e354c6108d9307f236745d08d77090e1c74341873f0f2e061c76d83f3313a51fa0c3cba103de107409581bc8087003c08a80430e5609fcb7e80eb0c325344130825309da1484019887b0822189c3a0816784fe53ac35b934f070e1d4c28c81670346062c0c386108087010c4688115033a323c6568c75194e0904b60973b21062cfa021c293033a003c08a88d12d82010c101820d2dba36d46d185231b8e111c6b886230d160aac35880cd20760ff41f990bd24ee433a101cdb51b46148c1528bba808723440b795c92d820dbc1018c391b5e35ac6ce823514fe1a04021420391a2080c615845d1ab9080e46895c92d820d94340820309021176340844e882f501c8a08457083616c2101c3650bd22344ae48417041a1a2c15582030e32111c33083170d2e20bc1f9903b05e24092101c1ab02de0dbc1d584470fba1a5c3ce82030d6240ea20bc681082e19840668248882f354c50a8b9286cb2344603836506d2113a1b2c8d1180e1a2c20b820d05561a5c22386b1187a40ec06283f306c9105e610852316a20a96b6e8f7c8527234408a8e830526234408a8c7515522a6438e8a650d2e0a94b9d882e875f25dc5328a49028a2d8c22e4293822a23440ce96c1155229947418681149a2a6434b85230b42111c7be8a4905265e344bb42938d160a4c155d14129fe5f844cc42938d6243fa0cec00f0b864e140078417022a))) (q (ReplayFast.packedGroup 6 0x392c54b412d800a007c06080bf025a1cac13f8147042e3c8c9ce88ab2dfa534421f81410b2212ecbd998170d6e2dfc088833f079a391419b96ad144601ac121842509e211d440387cf0fca0d8c01c895f310624920a3c12d04fe469c00280c1004e5bf40a0981729d61144c5682db11190506096827f0e5653445188004825b234400280850fea030405f84950d76401c1db95c9025a51c400f84f6825b51c454289ef151e255406684a481df00ec077800511a20d1a077c0ef000a030405f80b704fe5bf494797de81df015c077410ba8ee193433d8a8881df001406080bf010a1fd446886bb025a401c0858b411e46231c01380170282030405b802b005201d4a6080ef0a3210f44b540efab923c8c4638027002e05041db8081010a294c2e2868b09e2054c0ab860b01de051c6fc8960828f051c54b415789e251c404080830b9e457446192be82a713c4ae48027002e0504a3883b7003e181c4ef84f7028f51c400f89f91509042e0028027002e051c4688005018202fc35d9007018202fc35d80b70056009c00b802900ea530428e84950b4a054c0eb843d0215054e05b80810106087446388c312323e22096c005025a1c0c0a9412d800a009c00b812d028f12540a3412d825a1bec00281538106021c83e80c1010e020c150412d800a02fc05b80c129520e2c1e680850fea1aec803947111a20edc00f812d1e46125427b829e825b005c05b8075017e0304a5485a32a9e393447140058076001208ac9b1092103ae34b8523088e1c748c791a31b96208440d85db0a06202c422912f104e11dc0f395c72bd6158a059d907167102660d68fed035a3b4479e405987522eba029c68d0c3a0954316403d8dfe099c301400fafb25bac3609194800b014c002800f013200f45f8805904b600d407581fd11f61ab42d68df5016501660078099007a2fc4002947301d6016474440eb8b2205842b997c280b3003c04c803d17e20014a39805912ee19fc01a81d30cc219743af81872b92025c4324059800a0264a39800f006a00f45f881d30d2e096c11d85ad14d60c4414d86610cf21b44b1180f4807b0264007800500b203ac01e80350d1a045447d86ad01661c4433c853281d70164002809928e6003c01a868d022a03ac74441158b220d3c0cc40eb81d6003c01a8059000a0264a39897728e619fc0e995fd0c92572411540eb801e00d412d8059000a0264a398107019a1ac40758e892b9257f40e9814516c629ac3308f550e2e19e430a8865102651fc4fc8b3f242a3cdc3af81ed09ea140c50b928d0da1016600280590133055c007800504b607f408a8035007a04b41a7825b0d1a25e47a0809912ae5d8c019412d825a23ec35680b3164e474a08ac25b0d1a0cb40a98c95022a0a3c1a7819c82b707bc5054157801e00140ab815b0346078401a825b236e0c3c28a95fd31a60994ae4868d0d6203344099065106a18bc5c48f8306c2242a0d1c25b0d1a18bc0ab8161171a10c421c89392289056e007800502ae056c346803504b61cb428a88d11d062a040e98977061e198433f8a6f2b9229342d297f320c619147bf836118ea2b641d398292f1e0fda0adc00f000a00d412d88d120ee169414888b882af1fd40d1834f075a0ada0a9c27704f606d20a1cc0903d104563968350811f08ec0fe4005800a014e00788d1315a197a002c00f04b600d40298005273a04540fe80d101fa07f401e868d011e15ac46286790fda2964299408f807a526c438881d0e0e023cbeb918f237a148c212862d0c26219c1ad8947070a3292047c03d293621bc8978871103a1c1c0478779231e46f429184250c5a184c433835b128e31bc01c814307e21fb2047c03d293621dc422808f02a50456029800f000a4e749ad803504b60454656897d02b6371c6e486151b6a368c06686b10e3a1c2c4ff98d32b22111c21297e102ae275a0add39d26b635c401a8dc70d1a096c2cb81590ca6634c6e4843b0866185410688c931820a6c06683791a79048614d80f4822b014c002935b022a003c9ce868d006a096c0b7836f02b6634c0908c991b5e113c6ae4121824218ba0adc053000a4d6c08a800f273a00d412d816f06de056c6d98c991b5e06a46ae415bab22048606697e5084a04820abc35920c104860ab8dc51b3a262c09041578cc2111c0ab8523231e1ffc6e588211036176c281880b108a44bc4138477018a079cae38563241a0f5c6b74157ab92354c4c38da10cf21b0a08ac053001e00149ad868d006a096c2cb86532fca055c08a870b1931055e007803504b61a3400280530b2e194cbf0935b2fca033435881150e1637a42238ca6822b003c9ad8035019a0564c69939d0d1a096c21d820d005a0a0404b881328fe120442d81e4812f25c4b198c64800b2344007803504b6014c1358005022a36d46c88dad192e00f40fe88c5294e025c4388ba7103a15a42128156822b056c01e800511a209ac2ce800f006a0ae43588115293621bc89788770ebe36ac11a8a4b19260e7c1764115807a04520adc00511a209ac2ce95c9001e32646d480351b5e096c34b8db30d6219e4834835d0d510016468826b001e00142ce825b03fa0c3c28a803502b5078e214975282b70334358910e82a70314af041218a46093a002c8d104d6014c0b7800f006a0014090803d2fca1ccc43c883b10de) (q (ReplayFast.packedGroup 6 0x3439d86070e8615ec0ea84bf01ce068205ed23b1e462e2c010c005018e00841f485428043008427085c709ba050c39a86fb0b61008601087350e46001405e80c701a6322c39a87230df21ceca3980650eda28b40a740d381a6150c099414f84ae44743154133817a031c2e3938527360cf2010c0050042050a069c0050be5021696d8152801b001400682d507c500362a183470e6a1cec3b4827b28e61164002816b01a6003404240d38a860d1c39a873b0ed209eca398459000a034c0ff81db04b2279c22388cf29f23852069d4730ed21cec39a827b08b20d1c19582112876150c0d5870d0222072c9a28f8d000a055404280d313cd021612580852192119c73240d384ae1094b9e800504b204cc29184470a7e206c413856302ee053cc178dff09ae39ec71b866100f2034cc79921b1cb622b472a432b8a860014a4f88ed0656173c088825913ce04cc29194fb1cea095a1a3c7690b8e4b6c1a3818d0076054a1a3c73b145a0d1a1a5cae707222c221a3d2db0e6a1be49ac92970c5507e60fc8aea867f0cfc5e78c630e0e001462883d9068a0c5219fcc630072012c0028c51006a0f64b1d4329800a1f22190d611000a1c54562412d8cf21a54a9540c98d0e44dc064812d000a2b1439a8725159e2b24568920f2d8e06dc4498a9b0fca644c5638ab12a3e00e218ec7350e761be439280630b3d032645883371446401c27185112fbe0c340644315a8f600e2189c03515a50b6e0028c1302590b2e6658697198d0aae15582cb18320b3e39a86f92f850aae6cc800519ba0e5415542cb9a3a36540028cdd07b200ec64383410e1651ea15bc6150d3e0a82155c03b190d0a96359830d06950a8633e82a3068a181214fccad077634f20d0c4b703424f9a14ec0db25650a4e35a8148852316942e58a668503001401d95c484ff21ec54988b884f71c8c39485a080c319843e4401380c201fc0094277ab9632b2033c067000a00ec4d94265a2f20d8a033cd3704ee371c132865f00cd09de35e827704ca2ed41df800519fa09fc33c8dc484ef1c2c01d8ca684cb0994033800519fa0e4c51c8b3480cf019c13b887f1b0d09de245806704f600143428337144660dc0768c1280cf001467e827704f636ec1408c391b8e1a040338d8709fa015c65383410e1630e45da8d87011a0f2c5429497110e109419d8393166a625c6d785270b1a103c2a78111026a04943a0836312ae581a033c00519fa1c6c61c8dc70d0209ec1408277176a0f2c54280cd007601a4653870b242a0e4c033858d16690a061408264851f1a0cb31428184ee2e040028cfd068236743848bb518720f2c6e2867d05021a2c443833b06c6090c9f884250c5d0a0661c8dc50cfa09dc13d8dbb18722ed46c38d9d079606ca13fc71b07b20334a3f427b9872371433e85bb00ae329c3858277176a0f2c0028cfd270a371c066871b07260c8459a42779872001467e8057194e1c2c1a08dc51a6e51ec1c983cd28b62cd2135c1ef138506a638d81a884cf0c448e481c0824f0cdc50f812684cb015c65342638e1624d212ac6792fdd093e06a921684830014103423b800a5712119cb79023a3392118c5d312021ff20fccad707222c320f6c0050eca3264bbc8cee83d3152cc504169906205a470f86391c6105a6237846d1f8d03ee03297e108ae53fc017816901f5044e2df81132865079e64481e58cc232320ebcb7517a1074e5be8ee116cd04e601a87f508fe0cb412d838f0271065e2c98196836b00141f141af8cbe023e196825b011d06b639d93a50326304a0d4c0b107b256720d1c6191a1a07f20ceca9b15621ed45654199833216a49c2419983321a1494a86ff2efa043a0ccc68514de4f8a0c3c76317c9058611987b082af5954a0696de82a707640ea810122c1051e49981710aed04f609e81310259050e01d812d800a412204dc09b08be11b471e410b8a4608c207ec70b07922192070c13101c103be56182a315fd02fe275986d22fe5bea04dd03108ce38ea042c46f08c63982032c45908ae02f491f4041969a115a014c4e30d71009e1208064803f16ec2d84017844e1a5c2694005807603bc0968041003e001413180bf0056009c00b8029147d007e00280bf003e09fcc59401f81fa00148db809b000a021418a87490d0a007c08587b90cd2266c0f887f7084a16fcc67410b800a29cc5428a1d151e007c06080bf0d7662b424c891f0d3e07dc82340fd800a030405f82cb000a46dc04d816101fa1ee4002801f018202fc05b80870106050c47b935f0b82042c3fb8cb7133503f6ae4801f152e28745428141148e1b0a04dc02b26fe61b439c40418136179409680ef028e026c002935b0182021418a8f6f008202fc35d98ad0b0e0304015845b003e021c0428a8f150a0df452d409b800a00acbff812d01de051c0a9800526b605bc1b7809b003e021c04080fd126e1ee4399887110ee2074405977b0fee17143458a53098613c4212911913020e7c506409b952e265450e8a8514b627bc04d8a44828f04b40a385e5000a23440a980c1017e1aec00f808701020214041859d315a19ac80b8f1f093224540d79042828f04b4002802b2ffe054c00288d1003e030405b8087010214740a389370f721d8421284290979051e0a38a8482a712540024147951e296c54b81f914e504b609680ee8283) (ReplayFast.packedGroup 6 0x3a644429029001a4b6c06980bd000a053c046847f1bd503ee042802128e6050c02d8e99001a3afc52b80051bd602f4051814f011a03ea0a7c0052d66320a07dc00501a640a42c492f11c0a05dc76140d396c6195a042c02128e6050c02d8e99001a02f400283a10736256c0428ebf177a295c0518c45011a012c02d8021001a381c78f817d0b12195a042c075223a006413f831a80b70084a39802780ae050a010c02100ae0214013805b01a60e4c07d803517a103ee069808500b60e4c64c8151001a001407d8b63028a05ac2d08f3081f7009c3df82b901a6021402d83931932054400680bd004200140a78327140603ea0a7c05b01a60e4c042800d017a009c64c8151001a0ae4099800518e203ea099d35707b903ee641808d0572611c1598ef9023e3ae2069c085004e003402d80bd000a314c08b80d3006a1efc6f58cd9011a1a9407d80008257090c31040fb8f7e1612069c005010a016c6298005010a016c01380350c32003405e8cef19ca41b441287d70792045c069824331b65b74b4140d3800a1e0c65e4085804e003402d80bd000a0e841cd808501a65cfc6248145188e035401a81a320da208c43c80fb0b4258447c381a50a1103ee5de8c452cee114a042c0d307360e840068005004e016c05e80350f7e2ef462283cb0d063c92013c00d00b602f40108005010a00ec0958655074231340998c47004e00445de8663079603ecbb0850881f703ec16d413380760214002812b07423124626800d00b602f4010853920da208c43c96150a120b6c19b8685143e05fc328412b80760214006805b017a00146298117025605140028cef00ce168422381331ef104ae006805b017a00ec002808518a6045c67780670042170c020844702563dec3308d03066e304cc638a230a2601d2095c05b00ce02140028cef088e00342e1803b0082008478e812b0a96053c60982571a06181c3308024829f008474c888482573f3c0bb81751cfa063481a40d380ae0082042c3930736016c01d8c9902a2019c00680bd0042001422380d30b8601040958085029e0814b9d816b1fa5053e01d8005027e0cdc6098deb143e4b6c0b58c83011a3af2095c00d000a00ec0338c99088e034c2e180411e3a3f4c7e7973b0a9632b4bb88c1301f71a140bf408580ce00ec64c8447000a02147bd8c132e7632b2069c5a116c6051407d8f78817b02f41c9839b00762d9a05ec00516f20e8401d8b5280b7008400680050ed2469c39a80570df2051402d80bd16e62dbc5b68b53088e046c0998f7b0cc22ddc19b8c1329fa4b1451140bd80b600343b4802100ae051439d91a7000a035405e812b19d2034c676412b800a00848d38057001a1da40a2805b01aa1cec39a80bd02561be40a78cfb19be148c7be86812f862f7a0a7c0050042469c02b800d0ed2051402d80d50e761cd438680bd02560f2437d844702663dec3308ce30a4646f440d8825104e1e5ca7d85630b9e05d42dd8a5482670014bf0806529fe116422b9429018e00c40b5828503fe05a40bb8a8b08d2384a095cc4d1892314422386610d2e3deca148f8a817b04fc0068057028a001419b8c13143e4b6c03280bd17ae2f6c5ec8bdf0852111c36e8f7081ab046408b8c46817b0cdc50f8001011a333c66984471ed20afc7af913f200d016e1c9800d0ed2008402b8145234e016c6498b5d190a046405e8c9701a7198434b86b11f1502f602b800d16ba1da40a291a7000a0cdc09f8c13143e2f1c96d845318f1026e40d912f1042211433086970e960dcc321408580ca05ac796405b8ed200848d380570726054402d8c89088e008402b91a70ed200340a2873b000a16ec20b816b1e5a3f4c0be817b03ce38947cc929725ba5dc202dc151001a1da40108057028a469c002805b088e134c0b58f3308c6117c2338f2f1e564b14704405b8a46054400687690042469c02b873b0e6a1c341c981450df600142b188290fca2074836977b16b2171489c841702d6016c79685fd02f63e6202dc5c50b66067c136925316a9008600681430ed21cd439186fb0e1a00ec010800500b60e741568b53189a311c6248447023241b440d8825104e1e5c16881bb0b9e04aa02dc0051886330c6608b6b198e5604291844710362094413879705a2158c2e781750b7616cc0cf87e080430e4c1cb8b5718d231ac637852320da05442238910801b02f40a180d30176021488e9473000a05ac010873b001a17ec303876900b623b401d97f72835016e2f481ab017a050ca3987350e460084006873b0c0e17ec22c80d305ca00140b580bb010a447409987690b8e016c1aa809b0cc207e428695532c72628a04dc0050695016e05d911d000a05ac0a9805b00762b4a02dd73d05ca171c0d585e90cc2053c223809b206e39fc7e881dd01aa016c3f786a720fe0c34881415380762b3a04dc2e50bb6176402d8e3d242e036c72d830305fe228202dc05b049e026c9198eda829f623c46d4133800a00940a98133072200ec0a74133ae7a22d4571813315cd054eb9e8b05118204cc584414fae7a2b3c56988af0267111c7379101207238cc2ec824e810b02f40a187350dfa0d9c010873b001a181c3b485c70266021414c4133817a050c39a80d30df20bfc520862a81a7001401080bd0286003439a872301a603cc0768c8a81a7171c01080bd0286))))) (q (q (q (ReplayFast.packedGroup 6 0x5f5402791f502520ccc01280a905ba023a06ac005188a0e8466c409d800a40f47bf8f49031a3f5c0bb8e8680b713e413a4037803e0104006800510f64cc401b92790b92051418e85a5017a07d406a805b1f0e3d348c0960308aa3dfc2318f78811f012c03386611a05016e34587bf2a1a051406a85a51f0e3d348c092972c0638642378f7e806f1a2c020800d000a0c7405e9007066e60b4372851100ea5f7c609864f0f7e051406a83011ef252dc70c401f80820034002808f003e21ec02d85cd006e02746608c43021a330c2e987192b0204ec40e8175287d04360a1800d02190276002808f0082050c00f800d10f6173401b805b03f60e7404e900b1892043618093da813b0f4c6204037854e09a200fc041013a023c002801f0e121c2c0868cc1006e310a086c041013a007c3858709011e050c006800503f600ec62391e102a6174c27c810d0446461c2f38dec813b001465f839d0076311200fc14300820034002809d03f6007c08b800509f20454118413b9296560200fc08f006e007a04ec08f0286010404e813b073a054c00f4155807631220a9c00523c200dc624401f803e050a09dc143001a001408bccc323c25e4a04ec08f0082174c2f78833225e1ff441a881d000a5dec04e8cc1006e045608a8181312e2f5208ac691011600d4165409d8ba61c64541839d07da593433d809b807600e2047c14300820034002821f011e026c8f0809d03f60e7401d82ad188a31242e984f904621a44086989713862ef40458c50821b376cc448ddc813b050c04d91e1011e003410f8041000a32fc5b58cc303ea36242e9871909f220d441b82310ff620ac348809d1886030c5ea86830f4a37ec37597b71bbd02760028b6b03ea1c2c1e48117138602740458cca8137023c0a18041000a026c65f8cc116d61c2408c81f5059e02765b582e1051e2f5204dc03b00820e740fd800d043e0014623814516a604641808f4c811f050c00f809d0285016e03184351db20cca020c04102860014576805b011e3c92020c0050082026c56f809da66e018a04dc0050082003457291e115c6174c2068833225e2ba4002969d234e2b9a047c005011e050c57480050cfa19e4559813f15d5023e002800d15d219ec18e8ade80cb1c642e985230e125934300970b10d6485492181df01ba20b426782f9127e158202dc0050076016c5624041801a001400f814315da015c562804100b70f241e38a9d011e2aca020c5a515da2b8402081af0d0a0cdc372804b15662bb445b90bf00b61a0c1638adf1e3e62b4288805080b749840f88711084a5ab4573404195ca2bac27f8665221a14543b884b31565007ebc9800d800a008402d800d15da51cc3b487350e462b8c57086fb0df21c345738447003e468c03285cf15d616ec2d8868529fa4f8c25184832501007e212842932362b7a006c021001a016c00f8aaf0e6a1be4020991b084a0b3c3918aab28e62a9c3b48aa500ca3e5c55640418042003400f805b155e1cd43918aab28e62a9c223870d0df21bec3b48aa515465dec214809b23462ab42e78040803f008400f809d28e61da439a872314ae2c545898b110e12148c0868ab907962c5ca2083711dcd0436167809c81f7090c686409d8286015c010805b003e2c640a1820315b20d041e4877115fe2ce4561871b07b22cdcc4192710935007e00f809d01d700440a1409d859e007a032c66101d5007e245805b0042007c56194730ed21cd43918abd15761bec37c870d157e5dec22384292346026c2e78ac1008316ec34293e30b61007e02d8021003e010459c8143066e003401d808d00b6122c22580d30042238c00286851446401cc6396af2abe144c301803300ea5f7c60992b12d5a043417b4041801a00ec046805b0916112c00f80d30b860084032824309f602742128b7b2eee0104033409d91e62b62032c0210076016c56c8341001a023406980650042016c0a1803b15b213ec04e811111c61a0c04683cb086e03ec18889d90f7a2064250842521c20decbbb40fb8042016c27d85c300762b6438588e302861a0c07d82192fbe09e4a4b8425002a0984bbb40fb8816050a04ec08d07960d8c3e987d50f761e5413389d880cb003401d808d00b6008456c834102860f2c033806502220d8c3e987cd0faa1eec897879513b2070418881ef2f0a100a032c03b01a6170c81480419652034c020866102cd007e006848b089600ec341808d079600843b487350e4656fc0a2800109a60194566839106c22c0c115801e80cb003401d8769028a023400094730d060f2c010811d03c62b3a00fc7350e1a1bec391876928e600ec046848b00420034002801f16362c7458f8447182610ac0b580651d7a3b8c1bb82891dd9007e07d8acf15a610a404e844708fa468c2e7801e81f70d042148ea680b71cc40a1805700420014006805b072a2a7407d8adf03fa096c559868307923c9207dc05b004200141ca87310286080c3b885c515b62acc5758ae9009604ea02dc02100b61dc40028ac5158e0d145588707010b0f6418a405b804222c40068a9b0e62050c38381fd1596090c12d825304c214c4558808d0d06067443583110f2a102c20281ef079a06f4920819f0b9e0452010c05b004251cc002808501f6271c4ca40fb804251cc0a18e9901f601d400c827f004251cc02d80850286) (q (ReplayFast.packedGroup 6 0x22c0a98c9f035e04ba0a9c039011604bc0a78ca1006a1fd46fa8c9a829f04bc0458147865a1fd412d8e0c8117022c64d8035025d022e0a38631025e053c346832f011652f43b89836829f198464f414798da051c64f814f2ff6041a0a7c8970ebe224c0a782ab028e327c636812f0cba31ecc898b5f18c23a6a0a7c147193e31b40028c4b2a3a225c3af812f0cba19bc63d4147806e04ba09dc00505dd04be5e48039015a04bc650800518961cd43918c9b056e041a097cbc90072012c33e848482531c2c1e3811f8d0221aa08bc77103f9043601d832880b70f2c02d4107800a32d401d8c5d00460e541c88d331a12041c39d41098cbe0cbc5b04107a36e34942cc82ab00ae317446891a70e6a32d469686f9020e206cbbd918f059a344a083cd250556148c3ae86151a5d040e2118ba881d31a5411840d586c600141a08aec818b2be47ac8ada817b027c1e38ab4813f0314034c103018a027c8f080bd15ae01a456884ff045a2b3a034c09f018a165405e8ad7116203a403484fb1595031604f80bd15ae2b6406a80c50f7e041c5698445159d035656c80bd15ae19940848ad0813f043408b8103017a2b5cadf809f159613ec566842901aa2ac4a4c8a9b0cfe1a5c1578249079a2b242a19792822f043405e8ad70cc2040a08ac67f0afd043656c809f159602f456b84fb0cca032204fc68b0072027cc898ab1158e0a8c1de80bd15ae1a5433c8acd2b7e22742128f372a4656ca04fc039013e56fc54d80bd15ae1a5433c8ac73176043204fcacd017a2b5c56c870f2c2221c443b875f007219e434a809f0f02420a084c4ff019304b401c40bd8192042405e93bf2f2502f60848acd159656fc56c93bf03fa2b44c56842909f22a6ca4c80bc82130324565810909f2045408b98ac822b13e408a8ad9022f478456791a704620e8c569411595361cc401c8ad90e0e012ca4d88710d460c7c558410d91a22b12084d3bf15a1040e8d38ad281d31654a3980e922da2b4a074c0e901e314a4bd540e9959e1c642e186bd159619fc3ba85cf0fe214a43b940d581e213ec33f80d5159203a41e98ac681e3198418940e98cfe13ec157831281ab469c9b88ad3079a2e52062c32110ee1d7c565866515ba00e205ec25b156102de34a8038813f644c55886810cca20e43678ac909fe2b44109883f0071027646882a4813308cc629408f8c3618b2042c0051a0101d6002898880b71a0c443404d96324f8455740418e2e052a01bc25b006a0014465402182de00ec0028c530e36050c63283d900420cdcc568a23200e008c05e84f10d223504530874a8043001401d8c5318ca0d14010816f008237ac01b80670f7e5724042402182de00ec0a7800518a61c6c0208deb144e31941ec805b195a13ec4ca8021004600dc28a85f900ce537c64c86190e52173c2978705009a1d042d88a350071013601d8005323a18640b7950d0c4e32bc0b08103009a07fa02dc68302de050c19b98ad14461a140108023306e02f40e6805b01e207d412f405b87ce1b7a020c16f01d500de011801f07260e6c01d8cad006e571c44b875f00823efc01c4041803e0e4c1cd803b0cc232b201bc03b003e0e4c1cd83d918c9008e00f800d004600dc1c9839b0076328201bc00516625ba401d8ad08047007c0068023072600dc1ec8af6806f00340028023160e007c1c991a716561cd43928b23119a2cb401b8be7165d00deae38fab0189008e00687350e761c942cf803b001a007c568839718da008c39a87250df21cec031807510f9008e006803b003e2b448d38c9b193e1a5c39a87251922054400284470cc205ac7e994291fc5007e00680050082007c02d8cf700462c1c01b405b800a0e8401b4023801a001400f8023059e2f741e380378076312a011c7350df25f0c0068005003e2f7400f8005001a010402b8c4b0e161cd43928ce70df2469c678873b0046204cb41885b0556018c668807510fa06c467a4023800a1a0c18e8cd0803f007c02b8022804b1c243858c46804700dc00f8041001a001401287350e765e4c8f086f900ea023c02d802302d601342d5862a8047001401b801f004a010439d800d2f26478439a86f900ea023c02d91a7013207bc0b581ff0f0a0c64313825704e61a348a08023188a335c5df870b2be9026639d800d2f26478439a86f900ea469c002840702d607fc3c289e304ad023e39a86f9001a5e4c39d868504dd01d600680050a2a1a14a7e816b26821e1496288ed23021e2a012c037003e00340128685009f401c19b86e5306e138c05b8ba2804b010401b80d5003e0034002851500b600940278075011e4bc47bf408f82fa05ec74386c5207901d6002987d001a168c2d287850a8e04e421d8075011e5dbc002987d017a087404c408f800a61f400680bb066a3c9c0b280bd02120264bda82c1191501d67d78f272885013e0068005009e01d496d8a0704ae15bc2d1407580ea43a478d8493220d01d600680050b4615bc12b92f1000a61f414880bd22d60262027d64b013e047c2d24025801a145402080d5004a4b6c026812f028e592c04f8ef50b490136026807501d2013c3c2808f1f3605c47a5408f82ea05ec797404f9fae05d481e4025801a145402080d51d7e07fc08880250f0a538404e4025801a14540208005140e095c2d185a50ace15b4b2580230102) (ReplayFast.packedGroup 6 0x92a073c4a701ce145a127c07b00fa281408398110e2e07ea125c4e90d221b6c03d807d00123fec12585eb1fca038c99784ad01420074244424b80f601fc03e8a05020e2504531897f0cfa514c33842498d02603a117c39111690546c8985c11d0a054411742338076258a117c07b00fe01f45028a6314d24ea442987eb12fe041a0a8c22f09f201ec03f807900fa05445098a8713ca19ec4bf849d10321fa20a8c07b00fe01e403e939310221f8c0a889e112fe283a117c07b00fe01f44f88a29144a4ea442987eb12fe2732115ceef1e4218f478a421d803a29e20a7c03b029d05fe010809e82af1c6cc11414f902a5cd2031c17f13ba018a089c03b1325018e089805702ae1cec031810712ba1c2c0a7822b13a2162c2cc89d51176174c5b8821c8457257403d80792b2e087640a945711e9053e340867f125604663b889cc80c7055c03d8079029e2054a2b80630116087447591b7077e027c08c891b27f606fa031c07b00f201f44da87e70fd2205c3ca83d112124b84c07868100c5053e0ab80050e7601fc03e814f045626d43f38849045e4ea451d422f936a1f9c3f5889b1092162c03f807d275226e44368a5084571cec4b7858b0439053e03f807d029e298c4da8223a8a64ea210ec96912ea515c00788ea82af0874111805700fe01f40ab814f020e298c4da87e7109219d40fd415782ae23d44ae89e107921c2c468899707261c6c45d91b7234e275409f82350ba6052c495415782ae234403d807f00fa603c01c895907b2480c0fdd1a70469055e33b822b0ee20cc4c5282a92fa2055c34d952103f63a7a115c8d10cee08ac33e8039137226d41c987e511aa59e48db8a508457234433b8923124e26d41c987e5115259e48db893c844701ec03e89e5150e015c4c6980f0cfa19ec4a6877114510876a2b817f80ae2052089c07f00fa044c48e85c100ae264c54689ed136a1f9c42493a9270a2a520b3c0051389054603f807900fa4e4c9da93a88227044c02b8992822701ec03c870b079205444a981670e7e21acacb87971032290c0df81131bed059e4a9867d151905461e4816702a2290a0b3c07b00f20f443c687e3136a27b20a8c70b00fe01f418f8a95271e2a32089c42500fe05fc21a8a2e81730014478406391fa1dc4472402380763222010c21d07260e6c01080b9234e018c09f87350e4a00e40118c93178e059c62d4023804608741c9806302de0e6c01080b90bd21cec18087350e1a174c08981511132594c3a641518046174c10e83930736008405c91a7107610344598c7c8227008c2e9821d02a20e4c1cd802100721cd4386969d112a20ac223856480c708741c9839b00421cd4392870d0df2469c011839718de31ac0a885d30226088c0318c668227008c10e8393072e0e6c01087350e4a31ac2f88c68817308ac011821d07260e5c05c8c7307360084002816f045e31bc021885918d6173c3928112845f1c6c05b80350f7e2f0456a868118aa1d241ec947e845708741c9839701720e6c010822b14f631aa115c023043a0e4c1cb80b918e6319c27e80c581d200e205cc0230bd208741c9839b004205bc8d380110e6a1c9418e85d1045613fc05c804318fa008c2f4821d0726031205ccc9318f21a5c33082af24ca02e2115c023043a0e4c1cd8021234e329439a8725192e174c0a8870d1902088e223840d299a1592011c16f004508760b7801e84334dac4754211a35e47840a18005071d081663081748407634cc8996dc83ff5ed420541f5817649fa0ddc1f5037507ee16c80e7096a587a0fac229028a61b42938270837706ec0a241f1896214520f3c45708b200c411741e38076324a0edc00519b5073645e83c707922d1a08fc3bd023d06ee2938786801f0efc0078a1107b2001427f804301d233e48d38d00821713fcb85400f8ba61b2c00740c5811613f435e8947046102f60e0810b0e462be457d869f0c2a070408580bd018a1c8c3928af9020e2bd438687fd112a20f4aed41af8722007a085c7350381031608580c50076263a085c0c50382042c2ca858f15e6015c57a809f11ba0f1c55a8afb277e644c57e8af1085206ea085c057038246fc56d871b018a02f446e885f12ce13c42e78afb04aa4efc57e40c5818a1a2ca2b8afb277e2bf433c803b018a042c57981c1153e269c3d0860115e9042e0e0859501e1031657880c5017a2bec33d93bf09be2bf2062c70b035d02f605e80c515f219844078afc818b469c0e040bd8076027c57d80c515fa2bcc0e680bd020e042c21281bb8cf2148c0dd9448821706ec0628afd039a2bcc330810b15f25b9c57840bd818a2bf457981cd15f619e429187090382076c2129449017a051c4c741db95f619e4afb80bd110244bc75740c595e607342918afb0e12070401d810911a2027c55a80bd0cfa2204a248801018907360e08a7b15e9070657f800503622b6a0ddc3c70dc24e6c55a41b1872a06be01d809e835b0f64bad41a580ae027a0d1d33731b506860028b9c833b077c14e41599db205620c0c5bb0bc105a61e1816882ff1a0cb35417d800a2c1a070c5cb01c1058e76c8162815300b40544177800a5c7a0bac33f1959033e03c80ce82e31a0c6fd41698d024e0a0b3c3bd056d058612d991303f9045e12d81168213096c0844153a34e06b2097c25b0d3a0422045c14f1942))) (q (ReplayFast.packedGroup 6 0x1a542dd807b1632039c5578027013e0f2433d870b31222ca438c92150b9e12442da85350c19039e03d8b1900fe2c3c2e3821303c20fec56180e30a520604013809f15862cdc03f8b0f0e16238c05e834328f60f345c5840881c7009c04f83c7166e19ec59097a500fa067c3f586cd017901ee99881c122722b0c5578b370cfa009c04f870b277e086cc5d807a81731c6c03d407f804e05dc04f407d8e121cfa03dc00515d901e656180bd01de0ef489e407799062d9c0468bd080b712e4b8b81d9020207a2003c00500ee016c003839f0076256203bc0070732016a034c7310475018e33c881280b7001c002805b00d21cc4383807b00fa018c0ba896912b225741a2811728ae248c136868126ed018e002805b000e01ec03e8395137e265c08b8249124d016e002806300d2001c03f807900fa008419b805b116a1a1408b887d200e5abc03b8f3906123bf485884a70265016e003805b0e2a1ccc03bc04b000d01a602b806280b7018c034887110e600143f2805b007602e44da807712b102e609f89e480b71f94003870701722794495868528ae23d402d887f139902e602b89b500f6248cc34895880d30014034407780f601f49b3406990e201a4425957c80d3001c4dc803b1111018e1198007000a0e544cf400780c6001c0348009118101a603180070076038c08980690b3202e403b8931079601ec03c96b127b1038e0318007017201dc49883cb0f261e5c42480e7141d001e003807701c600ec49140e380ee001c00280e282330d5401040e38722249a003c0b900d201ec03c807d0076038c0a7800702d21edc3de912f0f2a4dac04583d105565c1411a951d2df226ba003c14f01c600ec0348007023225a4045898d04321e3c8db967912e9046603480e302a20e4408c4151800a02e49b5870b07221e54b4c89b8829f00ec0348009013e2344117411991a226ba071c06901c600241c888d127fa22d2071c03b00d24ff40bf40b9800e038c0038063017223e2089c00700c601ec03c88f912c60f444fb40b9872202e2071c03b11d501de031807b00fa044c0a7807713c2283c543897f0fd21e549b593bf14c501de089814f00d2018c03d807d02a2059c0ab807713920efc1d995dd11a2038a03bc07b00fa25fc03b867b0231059e03d807d13ca25fc509415780f601f40ab897f143228120abca19020d054603f807d0fce212433a80350469053e0038037122d044e003807f00fa044c0a789130446055a0a7c07b00fe01f40a7936b0f261e3442487e3275225fc4f0414f80c601ec03f807d1392283c1df86790dce603c1ec80e32732258a089c07f00fa053c9d488511032044c0a84157800e018c03d807d11ea25fc47c415182a2018c4f891391409054603f807d2752214c3f5807b12fe041c89c89cc829f018c03d807d13c2283c531897f0fce205c08991391449044e03f8079272101de03f807d078a4dac3c98797109201da049c5bb274101a60318a1b00d22a54003891d078a01ec03c807d0126254c34081690f7a1eec3ca81bf037a4dac08881f314e22384a3393f51485024e5468063143601a454a8007123a0f1403f807d0cf256140318a1b00d22a5403f807d000e24741e2867900f601e438486e90e16290c339899310a6024c3cb96b080d3001c48e806314364efc538936b0f1a1f8c4f68063143601ec03e897e800f001c0b380070226018c00383911435001e031814f000d002601d8020800f0014003815100f601fc03c807d07c60024034892b132e0f54801909b1e1207249c289e5062e42d417e842e80d30544003800907c601ec03f807907a6400c7848de3039201ec03e897f0fd60ee4a35400980f624c44e48a05133e0ef41ec92530fd6226c8da886d0b9e60e44fe400782a201ec00385cf000a002449889c9133e0ef4929927110ad002601d8005000e173c03d807d001225740ab89588013001c2e7800500f601f41c8899730461c3439a400780fa00240348007139200141f1899707aa4282003c06900fa002403d80070e32608c002807d0369001e03e80690012001c03c8efb038e3d940e281c902f627f4bd889f7032e06d61f1899f07b242820cbd1c5032e258c08d88c082f701a403e800907a606d4850406980d207ea073c07f00fa19f403bc6730dd21cfa034c0e7000e072c03b81c70012071403e800507c640847ad817b236e22d44608391007601a20e5c00900f201f407381b51de5039e073800501c5039e1ea928481c7267c1e9899680ef01dc127807b00fa174c38b89d5302227f203bc6312282002400380e3038a06d43a3807d204201dc84e85eb0d3e298a071c07900fa169c31e8ee90e8e49ac7794009800e054403c9559227e4e8c0d385af047a1c94393872302da450411a80090456038c3a38eeb0c7a3c1a071cf0f1e323b142ae8258801317041698742800f0544004913f02a20024aac807b056661fc15a80bb018e00c411f9435098e08d48a080e301ce0ad411f807b00f2001c76a40e7a3fe556403d80e70c7a1d1c7f940e7856a08fc03d80791d9a001e16980070c59038e80d8ff50c7a403203bc4dd01cd002603d807d1ffe092c03e807b2002002453187470d3e3fdc11a967b07c5002603d807d0db605440048ffb00ee17ac7f281cf01c6072c9978815095a0284221821c849701ec03e8fff02a2) (q (ReplayFast.packedGroup 6 0x442c6840f2a0e10947168d8a82370ed40ab40ab802237246df800f1b65009e00883370296009c01d80b7065a02ac1e380cd2dba04aa055c011187e1a5461e402780220cdc06686912dfa186401d80b7065a0cd4088811d0236009c009820b02b6098414682872fd602aa0add50d2eee1d043458b9082571c2c443881f06764fc40959604816f02dc0ba40db8022059a05ac0db016904b6397841e80230014008410f98f238b45e3406d80da1cea084c0052d5503ae2e7830481af067c43a40c98b1a4ce203fcd0107b234ea036c59b0019017e5e7811d183d012e0188009160a4ff4018804b234e0402025c05f009619846ad405f9aaa017c01d8c6b0776341a02fc04b1ab600ec635870b09fe31646ac404b813a00c601d81ec805700c4015820c807f08a421b40118e6200ec008810f0096058c01f804f8d0a4efc027404b8022012c01d8731315a017c01c801100da1a44803803e80db00440258731315a0e5401d805f293621e441d91eb079a00fc43e84f1277e0cdc20181ef0bea33ca02fd3bf006e00fc43e8e4509e2090c02f83950bc6526c27b88710cfa1f3c40e8bd913ea2cf202fc03f01161c3c39988791076476c2fa4011809600ec398817100fe03ac008806d00be081427b405f872a13dc33c97030e1e338c01a81610e66035c67d8b6510e221dc8f58615023a1f3c40e88450c8218fc2a096050a7a1104216852500bd01b601f80390e1e3c941ca873319e633fc43c84ff0d0220ec2fa815b17c1004601d804b02e201fc01f80110e1e01b4064803880db05c43df870f007e00442e4843500761a2c0258731025a0e540ba806d021104b60b8870f007e004401d804b00fe0f6a075ca5702e103261ca8be12ec233fa03fca57007e1cc406482b9006a05843fa949b053621dc437875f225e03ac03f817507922d92075c039072a24a203fc03f07d6213409680eb09fe2972008c07f002105c60fe825b1822012c01d817109ee032632580ad177e13fc1ca80c882e300fc01d8731179a043a0b4c1af013d059e004801282bf1aa403341578726004a0a8c6973175053e24580e31e762dec27882f28297057c6d0414586ea1c82099c5150e1637c4090c0bb0115047e01a87f50242019a08bc0212fd9043e010804c813b02749df868514f60304bd1811680f3228403c40fd81fa18ea04ed3bf0e7602742c98132813b4e5404e87350df253f437d86850e7605144688339066e00ec9df811f0332043c2cf97fd281608845c48194828b0a340d1409da77e1a14372809d01da60dc39a86f906fe53f204ec685234e0a5c04e82988267162cbc9411f83321bb2087c10f252a16e208bd8890f35030606085e68227167406885a282132f2c652868100960e0c0028c5f24c104060808d5700760424649410182021cec01d8c930e16234408b859b1b4a044c6d684ff028e30941e38681282e07bc10341138202045c39a86f92e1e363c089803b192653f4c6d842504863a9cbba8ba4822f002459241138076324c1a18d268203078c0808066821300141c88ce8820300141ca8ce881fb0974490406980760084581823b00d235448db93fd1a920aac27f80e91a9d01a6140803b00d20aac0848d490ba62b5407e8d4d0e2e0402084c069236e5e4a080cd4f02122fec72b814a80d301a46a9803b00424ff45814069807601a207ec03b234e08ea05ac1df05d606743cf80b481eb10cc04740ef82f2403a003c007127d0196003806481d7001c17640e7800e4ad202fc00700bd039600387ca816b001c05a40e3842e21842cb8f3b09c2234a06ac0f1277e058c2d140d38b76177c18240bb89fe1b5a05cd1b7034902ce1a685e680ff096c17140799c9e3a0431e8e96809b007c0d88012804f2eec34a8bb88027009c04f801307760702009c04d166201fc59c807901662c6459b867b004e027c385881310ca216c40b884904361b4c009847d0ab64e4c9d4866d084a0afc309922b1585004e59b807f00f22c6433d8027013e1c2c10d80130dda173c05c921480ff1a14537801280f341dc009cb3701d62b0c33e80bb0916009c04f807f155e0f240a28b6300f20134590870b0e7e221c3eb881f01aa090c12282470d1654342d28f7d0ad2149400984250b7e1e9cc658f78817702ec0758ac281772c64013807f028a2d8c55780790572023412680d3017603947d795772cee029400d82b113e612347a98f6b05763d8203fc07f275e2ce203fc1e1166e013407780bd158619f4013809f078e01e423e8b310e16603c0cf807f0b9a16dc2da85370b9e5f04bd2407f804e027c02681e115862cc41e3870b163217041fd826b01c501e603c807f1672197c0f0807880ff2cdc33c80e7053601e403f8b0f004e027c07a88511092206407e8aaf08fe013459880892726641207acb3701ea00d403340e780fe2c3c3fa8079966e03bc59b8ac30cfa009c04f83c716421c2c03c93bd0de6185403397872eed01e61218b37158619f4013809f00fe2c3c38580bd068651ec7c2807880f7047c40c9392809b01349df8b38809b16ec9d08b370d2a01ec58c80e7155e009c04f83c90cf61c2c0268113033e62440808b2909961c64069876f2429044e073807b009a2b0c58c8aaf004e027c38583c9166e19ec39f879701fa205cacb81bf1642044429490e1084a13ec0b84101966e) (ReplayFast.packedGroup 6 0x1342c6820d05922614275808f019206ec0cd9345086608e2106d1e1011e00cc004804d0b1a06ec1198515019210cc0c185270f12083410b855104735df413d421789de0334887420d8b1a149c272820c820b0a6c08241bb842e49a41d288a50335060e8f091af01b503fe8f080da806706ec01984350876060c8d79353000a123c07f89570a8a15e449d4183800a4bc2019c1bb000a123c21d843301fe4bc40c1803304720a520ddc08f23c2032406d408f800a149c3a085cb0a9a152413f828f0646023c37c861d0c32123c427855703750a3e13f80ff0a9a1d0400280550c4e123c4ab427f8a9215343a085730c4d09ee2de92cc84f3020c04392cc820b019c082800e84ef0d541944275833e0f3c0de427382ea06fa0d4c1a9038d0686075811d02bd03c60d080f084e30ca433f8074820b0334082426f80120bd4026426d836a0f540df426b80760942134c18109fe065a115d041034902969d78202814302940dc80a083f718040f940b783f6035405881f2804f02dc0554017802e085c006401780f609a401391a727fa00ec269871714164e942058407002e089c4db8311079a3f7c3a54027807609a403d822b1ffa0ed41e6939d000a02640eb826b03a6572438d802728fd09ae34093bf048d09a6088876928ce036a124c245206640fc2338e3e848b091423284631c85091671e846f207108362de85b0835352640c040898e16022403b81f71b9902de05b81a882eb06f404981d3040a1cfc3f58005036a05a61229126823f173c4a4403f828e047a00ec01d007d0206010816880a300140ba402b8102014200ec01d005507e620097da835f06bc12441b38e1241aa0d8c05505250186002806082eb00840fc40a3877a0a82028c0510145024e3b881cf012606bc11e809702ea00d40338bf1011613f40d881b3041a02442e798392fee11fc04a8211a7ca255c91541b3811608b40f441b18422010c0f4409381261dc40e78f6d03620814045826903660222134cf6d0ee2073c13498ad02e909a62e095c9040a22043f188131126022c0de84fd2e1607a400281b507b22692132c99d0285081600782050cfa00dc05541a9801e06f40d4826484cf3ab40334265800a06d2131c9450285097e38580771ba9004e009821a84bb03c404481a18722068212cc24f06c5095e0e081f702f509560ce83d902bd094608480aa849f0d0c1a08160849b05841c881e2835f025c09f823e834b14ac0a1414b87220582007c005001e069204dc03500cd003e00781af0722026a008c011029504260088108823f004408f4077802201da125c01130bd026600880988493004414f42038022080a081c0110205075e00881d6830f00440c34247802209da033c01100cd05060088140812f004404b4245802261da11fc011144d074e00881d2847b0044515423580220db2119c011061d08be0088368845700445b140cd80220332114c0111395088e00898d284430044b60421d80225b7210dc0112e11086600895fc841b00444ca41fd802236d20fdc01119dd07ce0088d2a83d3004464c41e3802234420f0c0111ac9077e0088d7083ab004466c41cf8022320a0e5c0111af507260088d46838f00446c141c580222ec20e0c01116a106fe0088c74837b004463241b58022314a0d8c011191d06be0088d6e834b004468041a3802233320cec01119c906660088c20832f004461f4181802230ca0bdc011180d05e60088dc082ef004467b41718022346a0b3c01117ed058e0088d3c82c3004465e415f8022348a0adc01113dd055e00889e8829f00445f2412f8022340a078c011172503ae0088b8481ab004461540ab80222f42044c01116cd02160088b7880ff00446d1406f94ae004e008813f31a5003e0088d3b00262ee41df806f1b92004469d800f000a340403f87f5006a0a6c03395cd2bb901be09f800e802701bc008800f025e37240098bf11b7e080c2e08da10e1234ec6c584fd01b6082c01d8039077622043f18085011210a4a4b408580220eec0ea819f24a60212009c0111a76003c18f8dc900262fc402b82111b7e00e416f870b077601bc4348d8a80df644c00740138022003c18f8d3b17720efc0028d0100ae243401c870b0726220400980ab31a5003e007806f00f7084c120406f802200ec01c870b187a34ec1de806f1b660b7c38c807b000a5b7403f924280f762b4007406f800a003c0088d010e3601fc01d80390e1630f469d83bd0012004cbba96dd248609442e78e02801f004469d8c3d077a2ee40078da100f6362c06a806f1b7d03560088c3d177201ec6c5800f1b4200ec01c93bf1b9204a440c811480f7004401d8039001e2e1c6d080db177234ec3858c3d00f64efc2e296dd02be098c40f91bd000a224c6d98d0101d6215a03dc011007600e40078b871b422ee469d8343187a0ef46df80051a0201fc0ad871b1c8a401c121869104c9003e00880db007600e4385800f277e36fc03d86ab01a901ee0088c3d1a760ef46c598971b6616342ba400f8022036c5dc803b00721c2c69d8c3d1b9202ac6c5808d01e236fc007807b1b6611f479a815681e300140a740ab80222ee435580f10b2e02aa0afc0111352372208dc0110e361c2ca3f83cd0235056e0088d0106821c2c61e8dc92dba221c094833b10320d8c12181151b161a2ca86815e82af)))) (q (q (ReplayFast.packedGroup 6 0x442e4800b086a3b64068868b2eba096c13080150262213c002812d060d004e0088037019a1ac403380310016004c0998005027208fc06481fd2e0e05e201bc011001b002c0068055007e00da02ad45f0019013604581b5100a06f201fc01102b2003201bc00501c500c6008948b01b50046018803b002201f2018c0310022015c04940118062004402a8167006e0d54026823d0e1601bc01f4011878e004402a804d03421c2c03788870676001412c401180aa00440838037009a0d5405f80550022041c3858037078e090c34584ff2a1a01fa008c031011e00141aa804d03a600c401b86bd00de01840ce801102350186018800d01a600c40378355009a074c00b81fb00ab018c385834300aa0664002825501350156002804d00c601543858061001d0156031870b00de0eec01b873f0fae21944248817068604741b18005001e1a54c5d814f00ca04540ea403f90ca212401f404d806e00c40268bf100f6041c0ad9913006a11fc02a8067012a1a5c11881f30122170429785cf0b625fdc108407b809a018e037958f109200c401b803f807e003a026c03100f61c2c031800f010601340cc800511fe0672041c00f00c60d0c01b86bd0e1613fc13492a5000a05da026c063001e1c2c0268181000a23fc0bb404d8e160d5411f807f0c3201bc004804d001e22043f1886b1076208c01885ed0b9e04ac088808313a609841298005010a189c212918f2fee02dc54983532d91021610587410d1602840ec408384165434bbb87410d16102c0ec86ef05ad01fe01b806f1756019a031c0370e1601bc1aa823f10d620ec0d5810702ae13fca0b85ed0b9e175412585c10a5e16c423e800f0e16204c42d86950dce1b4c08c80b480ab041c27e8170806f00c401b90070d22018c34293bf00aa04fc04181d300fe090cae4806f001e02140338a7716921854093824f0fa20d8c0eb81a101460262042c005006e00c480386af066e28f47cf804e810762b401b407f80aa00c401b813f00fb003c0de80ab2b92001447f81b480c700c4722803680c302140e088ff01d500de01b803b035d015602b8030806f003c03f8709006201bc01b87f5006a041201bc07f0e1201bc39f87eb032e001409780b102c500c601b810d0502003c02a87090d2a00c4030823500c6224cb10808280c3078c018c00f00de015434a8709046a018c03e93f511261fac42481ad02120154007823500c6224c34a83d30936141c3a786f10e3211f42e783b1033e16e4297803080ab001402a824f00c209f404b870b01e2026c0a740f1849e09f41c8870b02f6026ea3d800e812f09f401b805506aa025c385806f0136077c0d1871b28fe035634a800e813700dc03080550722026cc8981d4813709dc1aa80970e1632ac89797fb01350196121844904cd0186126805580aa00ec0de40558076024c0df81b5012e572403788810fc605a201bc06f0076572403293bf006e024c04582211026220444987e300aa17040de86c703d200140da94e704ea035202ad5c902e900de00298ad0076572403283c100de018439f87d7006e0e4404c8782806f09f401b8065078200ecae4824300aa0942030c06100cb4efc084806f00765724034809703c60784078802100ca012c43588231026224c1ec82e710ae14bc0cf85cf0b6617041148540821300140d140f181e2042401b817a821300ec07881bf078e1094ae4806f315a08a439f87d703c604243c140f1b15a03c2032c80500c90426121977081e30424140842500de00ecae4821902ea09acbb88243001e5a6444388230676581408e803b01e1042601d823b0076024c030803b2b920864037873f0fd6221c19d80930d120d0c08487830486449419798f4821300ec049811d01e103562e7879080df047c037821b01aa00dc08640d580de004a061c14524a902968d8918e80df01bc01b80c280df04241aa80c3277e029403785bf001e19f40cc816703ae050444980d500ce5dccb568243084a146a0a0c3430e7a1f3c40e83630a82090c212977081ab1a7c318852f2d3a50ac2e781871f2216c2061c771043901be007867d00de05040a580c3006e0942061d3af000a030c0a780d5030205ec12b8ede8297015c007867d028204fc037818101aa066410298ad038255a400281868283047c0b1811f00de003c33e819703fa0504441811f040605e403f8247237a206c002912f10da04ba037c00f0cfa047c9df819700de043209bd18f117e03fa08fc679001d042601d820481ff111c3308470819308cc330946e817f05c40de8129103203ac7a1847d107604540af85bd0a52047c2d8408fa73a0032041c00502c10186002814a80ab5dcc007944100cd00ce70b8f8108ce3dda005d1e10016163406d400b801616f49dd400ba3c2036c293808f0016015409280c90866094c5498905010616da005c033001603fc2c6857331b5002e00580d101fd002e8f081830066023c00580610286163409b80c905922614212843330da00d422585df00ea0ca427d82710432145412f8273292e03c4046810880c30c948f08033001600140c1851504660b0405f821900ce088c194806113f20abc385826c817f04dc026821f07c609f41c6400b811e4784004804d019210cc2c6803303760834164898509d6066c0c6800b04f20fd405f88a3080d066e01991e10012) (q (ReplayFast.packedGroup 6 0x221a02ec00d236e1cec0c8818b00be00c4026804f2fc2017421287350e1a016c5059237000205bc002800b00a600e41f5806d05560af467a8da71b7230c429185410682111c29d88230db2468c7968f471ef618d431982c5058613342ed837505f6033a036c00d009e109439a86f9000a016c01c800b09f201b46768ba71b2235e41a0868b00df5a1c753404fa8da013a036c00d09f2017c39a870d0df200140058031084a5f8403684ab1aea338c796868b06ee18a41448f5680db46f4291881b00da111c0338cfa80db468c2f58f4680bf102c00b84ff00720d7c02d8a0b001600c4385803b066e0a3414580650ba601b408e805f1b3601060208d9e80db003400b805b09fe01942e987350e1a00e41b08005001600c439d8bb316ee2e7c2238fa323465024234905e80cf209c89785d301850196006803b0016089c8db8039174e04746c84017802e016c01c800b07d60aac08e82bc806f0034120873b0c0e00dc28a80270d1612bc3a14037801a002c39d8301032600da00dc03b0016006c016814880c719e414140618e3e1a4c30a84471735016e00682410426002c105979280af1c5c38c8100809f00347078734807f048c01ec4d5015100e6006804f007a00ec005803f27fa022c8d3804d017600e46428c790202325c02b87090cc219fc0a3810f055e5e0c5ae4039801a00ec01f93fd0116013c02680bb234e002c01c805b190231dc09b8c7c809b0134006405b801a00ec01f93fd011600e48d3800b00b632344e08ca480b7003401f93fd0076022c27c800d007600fc9fe808b0072469c00585d3045a17b40528c88807300348d3803b007e4ff4045800b009e027405d803900b610a4644822d1919016e01d808b009e03a46404057809e00f401d800b190a10a463c404fa66200c43b8800d007a00ec005804f190a322404e8c8d0086014c045404f809e01562128027801a009c39a404f8076014c027808a80a701b4006404f801e0034384803d007623440278a0916ba325c62d8101178e05543408150809f00ec4a3404d91a2054a01fc03b02fd00f6006803b004202e201bc00d11a200348d38c128017002c205800d006e23449414037880e002e006800b0e7616643b492a7001a1cec2cc800b0ed226ac8d388d103fe322a00fc7a908de11a42318e6c802b43dc2308e8a801700344688207001a172c00587350df615543b480148017172c3a1800d0b96002c39d859911a205ac2a580570ed2469cbf081b92a9a304c0f8803d006e1014143800d0e76015c2cc8021003e027c01f804d08ce11bc7bb836120b9013600e8375046d00de18589cf03f200da01fc00d0e76166400f8057004202f4024803f07b239a2024ce2506ea398201fc46307b2399201ec00d0e7616640dc954d0c4a0a5201bc1d900b6125a018d1a70019009e37c991a803b3f4c2328fda8027421c232908080231cec006400f813a0036008800f154200340098011006e004c00680110a52009c00e8f3f31b2050a013c011002600342948264802700440058013010e0304376401381b6004401393d9002600440988571002204d409289572456003a013c00f0d1a004401380f50062152c029884e8063003c346801102ba3bd4008402784b6003a009c00f0022002cc86803d2f56096c089400f80760034013800f0392004c0ef817b0d0200440df870b044200c401bc159028500c600680110016012c08581e080270034013800f00620722007c00d004e06fc385817b0022002c02582210d06003c9df8012801f003c013800d044205ec0ef80110016012c38c8683037e1c2cbbf85cf1276035c0f14027801a01349df8027006e13ec0864037801a00dc03a4027806e003403a803f001a009c024403f807e003412e4049801a094402693bf001a012418b810c809300dc02693bf002214a42de803f09520034024804f021901266ea8dcf17060122027c0d50a09013601b803f002216f429484a9001a0884005804d040a07a40e7808b00ee13e4c22808923963752026c70b006e003411080110016086c0f68075308a04ea01fc03700220034027803f027a00442de8ef503b25c9c02a403f802200349d7804f009a00fc00581c327b23bd496e85a304120154063833d05310156008800b2e2a179c376404f802200dc0068262809b00dc00885bd0a52003449d822b0b6d00fe00680110a5200fc21981a4807f00442de8529006e0034005803f27b201340d397f70b6e139ca1d81d12fe2098cbd1404d802216f429498cd152500fe008800d027900de0088529001a002c21a8037015e03840a14037802214a49cb8ed9086a1a2c006814301a2049409a83ff152500c64598010804f02341284013b08a0782006c011001a004a00ac5290b7a002c0e1820f1276018c2db4013800a00fc00980310022015411f8015004e093c21a8011043a1c2c39f87d71dea044439b8362802b01840188055047e004429485bd000a00fc009822f0a2a08cc254825f0e7e00dc3eb8015049e01342128ef501965dda026c04f0099018e8e0822480c30044294800b015e10d4002801104de015601a8012809f0044005970b0206525a026c1a9038900fe00980111006013a01bc0110016072c0e381d5100a05c200ac011001601340f44013802a004c19b80370d0a2d1200ac0111166004e06d80310026) (ReplayFast.packedGroup 6 0x501c2d840518722325a025c05909f213fc5cb40218042014404f84ff009500360b6800d02c9016e1c88ce6807b094c01e4001800202ca02bc00113b50146000805080ab0004178404f80022eb2026c0010e9100368db800c809700040be404580025d0a021c59b001901062c9800c807f163c00640398e4a003201bc0011abd00d6000804a80570004034402780020cf2012c0011ad1008e0008d62802f1664006401580020d22004c03b0046009c00b839100120f540158025002a022a012c5f91909005e00680270046002401291a7002d00960068023000a009c01d8009188e0f040128035013a338a01ac66118b23382004c00d2e1e0022013c00d0012008c0138391001e00ec1ea8031236e4ff404585f9192e040434b86610d62444a013c00d013a003401d80050012009c62891b7001a009c004803b006a4ff40454035800a03140aa4027801a469c0068035000a002401380370b3600e467880e919f100e62ac84470d2e19847554037801a00d4013802307821c24004800527fa44343308cf113421afc1184035804e008c1e0800500561c240198101006a2f6c282869519d500ce330806319d500ae00691b70011009e006809d001a00140048027236e33b2013c00d0046002400293fd001e33d42fc83d31975005e00280168047000400680090022166403485930096148c0078027005600040028023199500ae0068001004e002401880110b26012c2cc80690a4600040028023045a331a013c00d0002002401880110b26012c2cc80690a4600ec56a859b001e00140458d63198a357c1a0866100c23582011c0670ba6347a004c00d013a000401d80510012027c385808100622c240118bab000219e45854023800200ec02880090102027c0188b090d2e0d741e3802304b62ada011c6b120c9006e39a800c8017002c00280150556006c00085d300d206dc01d8c4680370004155806903ee0f1438583912c9a003c671867919c1005e66f83910045005600693fd000200ec002811700d1002e00581db0002003401d8069236e0202005c001001a01a41c88397007632148db809e8003003400580532f260034029800b00020aac026801503de46dc002801719c6364480583d91a41005e006814700a6002c00082ab236e00ca000c00d0e7600540c78189236e0014029803100b600e4385803b00ae051c000801b020207343308697004e005c6118ce71e661a041ba947e804f003400091b70062006c080866100b600ec0a381cd002a07bc01c870b09fe505c62c8681184d006e00680010e6a1be40a3801503de00c401c801b09fe010c01b80e9078e30d200dc00d0a4600040a3873b002a063c8db80530062016c01c870b07d6005c15e853d1efa207c33b805f014e006a000c00d0e6a1be40a38015042a016c015873b031e07bc02691b7000a014c01c803b07d6154c0138037002e0af467a8c3100020d0404686d901f6360201bc0390e16174cb2685ef0cee20d45c78626804f003439a86f9028e001402d8039174e01946768c2900020d040468d79004e1a2c212806e803719842238f7a802b003402691b71416006c212803708520054013c05b0072009c5cb8d791822285200ac00d003600dc2128015141601348db803109fe015c013804f1822102c2038311079a268c7478697020100de0068015141646dc01f803389fe002c01d805b09b200c401c870b006600da01fc00d0016010200dc00d007e002c00d8041809a00e43858a0b183e00ec02d84d90062366c00a91b71b22174c020403f801a002c505803b00b6006c26c8015236e00c401c870b09fe00fc01bc101006e305a01fc0150036282c019c4ff001600ec02d84d9006200e438580432e161a0460d401b801a0054505804d236e00c402d87350e1a006c0198bb313762e9a019c03100b600e4385803b09fe00cc08081cd168e00de330868113f100ce018805b0072463c09b882302522d2a00dc00d002a006c39a870d141601348db8005006200e438585691d4e207440f8341106a00cc27f89a90bda174c5ed403399f626ec676401b801a090c01c87350df20d741b081730c51005600691b7000a002c029803100b600e41f5801705560af439a870d002a017401985411036209c00d8195029a00dc7538243007d00de0028053006200e437a834119ce39042b1401b801a005c0058053055646dc505801500ba00cc2a0881b104e001439a80450e1a016c1f582bd02de00c401c803b189e006c22b8123048a090c0d880dd1d4e03dc37a834119ce39049368562806700c402d803b00161094234846b003e236470d4015801a014c00582ab002e01348db80050062016c01d80550066313c00d84570246090c01b84250852009c28a8d7d1b02198400a4037801a016c1f58053057a002c1558017009a46dc00280310072150475388210682202c6738cf101fe33d2019c00d236e00c401b80331f02385cbf0846d1ee90156006804d236e1cec0c8806b1416014c018806d104201544058da71b72013c223842508e501b6029800b0556005c2a08425009d015602d83eb00a60af400b803100721c2c410881f1016017c3308f8108f6015428a405f935230b202ec00d0e76062c005805300b600e438583eb00be1cd437c804f084a017427f82ab057a15041e4881f00da51b4314406d8cee))) (q (q (ReplayFast.packedGroup 4 0x13cc75140018022006c00b816f0016094c12d8029001e014c01d8015006a002400f84250c4a0094223871d000211bc06c801d00060a14645801300aa4a0c32d80fc80070364029800b04b600a42ac800f00760b948e0910103d613342e980e7011602b41558003036603941c8804e800300a438e844700a61564007803b1d02198401185d31cfe468c000804919c500d6005825b001e014c01a401b8016096c00780530036017401ac1f500710056005825b0052156400781e708b2005414b401b80a6002c007803b223a03b4010400b801618a437c801a801700c40148053001e004401d86770e821a34345801b009a145437c80090c560484212870b006a005c01e886b0246208c0c88071008e463c005804a806b014c007868b006d00a60148033006900e60138c8a806f00ec28a8020805300c400880290202010401d8080806700e400d4029802200ec0148041010100a6007803b00a200dc022800f00a61a5c33084ff001207d44c880291be6437c1ea8032808b014c01d805b011500de007805300760f041e28057008a2d74c89803680bb00ec010c0210011009e0798026806f00ec28a80bb0011008e011808a804b0174012839119e213fc67d4025804a13fc01b405d811613fc652402399ea0e440114051806a01446764059a2ee) (ReplayFast.packedGroup 3 0x119423783f301de3dea009c0310022000400680432816507c0b6802d005e0a1406391c10f5a16e2006c16b0001000e0008011031600ec001803f0042453c00c800c800f096c003400b88ae00bc0b6400780620802001c18b02d500060188029001e014c003800103ea000c00440078ab2029c22b841b0e820162000c01b000201cc005826104a600a42ac800f00a6000c0048515311214744bd887b22f616fc29b85b08007004400d80010322002c130916905120a34029801702de00a4007803b004a111c38e80030cc211a401185d3234600ac671839103c9000e06f8fd32176420481c8f7b06ee0ba40ee80f9000e)) (q (ReplayFast.packedGroup 1 0xc00081f50a2a1a2c14b8007004d00060008011001a00c40058013031206140218003007600241248025052e0a54005940b2506096c02a807901fa) (ReplayFast.packedGroup 0 0x2800f0066004c008800d0086)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41633 : (runProg 6 (evenMask 217) (s41633,get4 s41633 0) p41633).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1.H1 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [2] 0 0 (by decide))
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
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 30] [57] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 34] [57] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6133 := (m.poolC false [9, 30] [57] 0 0 (by decide))
  have Z6257 := (m.poolC false [12, 30] [57] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6489 := (m.poolC false [20, 54] [57] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6649 := (m.poolC false [34, 54] [57] 0 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6681 := (m.poolC false [39, 51] [57] 0 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6709 := (m.poolC false [51, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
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
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h36 h44 h46 h63 h64 h79 h84 h93 h94 h100 h109 h114 h116 h117 h127 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u92 := (R u28 Z1394 28)
  have u45 := (R u109 Z2295 109)
  have u50 := (R u114 Z2560 114)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s41633 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3647,Z7342,(R u1 Z4 1)⟩,⟨Z780,Z4441,Z780,Z780⟩,⟨Z1640,Z5242,Z1640,Z1640⟩,⟨Z2491,Z6725,Z2491,Z2491⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3873,(R Z7616 u116 116),(R u71 (R u65 Z221 65) 71)⟩,⟨Z958,Z4702,Z958,Z958⟩,⟨(R Z1897 u45 45),Z5370,(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨(R u62 Z2787 62),(R Z6867 u116 116),(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u65 Z418 65),Z4082,(R Z7830 u116 116),(R u65 Z418 65)⟩,⟨(R u71 Z1163 71),Z4827,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u36 Z2048 36),(R Z5504 u117 117),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u121 Z2962 121),(R Z6988 u44 44),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z573,Z4296,Z573,Z573⟩,⟨Z1384,(R (R Z4975 u93 93) u117 117),Z1384,Z1384⟩,⟨Z2238,Z5735,Z2238,Z2238⟩,⟨Z3425,(R Z7165 u116 116),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3712,Z7425,(R u65 Z25 65)⟩,⟨(R Z808 u79 79),Z4528,(R Z808 u79 79),(R Z808 u79 79)⟩,⟨(R u65 Z1704 65),Z5275,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2548 121),Z6755,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z296,Z3966,Z7657,Z296⟩,⟨Z1028,Z4738,Z1028,Z1028⟩,⟨(R Z1950 u46 46),Z5401,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2837,Z6888,Z2837,Z2837⟩⟩,⟨⟨Z467,Z4189,Z467,Z467⟩,⟨(R u84 Z1209 84),Z4866,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2083,(R Z5548 u93 93),Z2083,Z2083⟩,⟨(R u57 Z3034 57),Z7035,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z620,Z4320,Z620,Z620⟩,⟨(R u28 Z1410 28),Z5019,(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R Z2292 u100 100),(R Z5784 u117 117),(R Z2292 u100 100),(R Z2292 u100 100)⟩,⟨Z3473,Z7201,Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3784,(R Z7483 u44 44),(R u1 Z41 1)⟩,⟨Z859,Z4582,Z859,Z859⟩,⟨(R u36 Z1768 36),(R Z5313 u93 93),(R u36 Z1768 36),(R u36 Z1768 36)⟩,⟨Z2635,(R Z6789 u44 44),Z2635,Z2635⟩⟩,⟨⟨(R u71 Z326 71),Z3999,(R Z7729 u44 44),(R u71 Z326 71)⟩,⟨Z1081,Z4781,Z1081,Z1081⟩,⟨Z1974,Z5433,Z1974,Z1974⟩,⟨Z2881,Z6912,Z2881,Z2881⟩⟩,⟨⟨Z487,Z4227,Z487,Z487⟩,⟨(R u57 Z1239 57),Z4924,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2162 u44 44) u46 46),Z5603,(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨(R u126 Z3207 126),Z7067,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R Z678 u46 46),Z4360,(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R u62 Z1513 62),Z5195,(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨(R u126 (R u109 Z2384 109) 126),Z5850,(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩,⟨Z3542,Z7264,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3830,Z7551,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u114 (R u84 Z906 84) 114),Z4655,(R u114 (R u84 Z906 84) 114),(R u114 (R u84 Z906 84) 114)⟩,⟨(R u36 Z1822 36),(R (R Z5336 u93 93) u117 117),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u36 Z2672 36),Z6849,(R u36 Z2672 36),(R u36 Z2672 36)⟩⟩,⟨⟨(R u71 Z361 71),Z4043,Z7798,(R u71 Z361 71)⟩,⟨(R Z1127 u94 94),Z4803,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u71 Z2012 71),(R Z5469 u117 117),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R Z2928 u128 128),(R Z6942 u44 44),(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨Z529,Z4262,Z529,Z529⟩,⟨(R u28 Z1302 28),Z4947,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R Z2212 u44 44),(R Z5634 u117 117),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3337,Z7113,Z3337,Z3337⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4407 u93 93) u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1600 u79 79) u93 93),(R Z5218 u117 117),(R (R Z1600 u79 79) u93 93),(R (R Z1600 u79 79) u93 93)⟩,⟨(R u109 Z2429 109),Z6489,(R u109 Z2429 109),(R u109 Z2429 109)⟩,⟨Z3586,(R Z7289 u44 44),Z3586,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3654,Z7369,(R u1 Z13 1)⟩,⟨Z795,Z4450,Z795,Z795⟩,⟨(R (R Z1656 u94 94) u128 128),Z5258,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R Z2501 u128 128),Z6731,(R Z2501 u128 128),(R Z2501 u128 128)⟩⟩,⟨⟨Z247,Z3877,Z7626,Z247⟩,⟨(R u84 Z999 84),(R Z4712 u117 117),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R Z1920 u117 117),Z5377,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u126 Z2813 126),Z6875,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u65 Z427 65),Z4095,(R (R Z7838 u44 44) u116 116),(R u65 Z427 65)⟩,⟨(R u71 Z1171 71),Z4833,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2059,(R Z5514 u93 93),Z2059,Z2059⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7003,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z579,(R Z4300 u117 117),Z579,Z579⟩,⟨(R Z1389 u92 92),Z4981,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2269,(R Z5747 u117 117),Z2269,Z2269⟩,⟨Z3445,(R Z7169 u44 44),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3718,Z7455,(R u65 Z29 65)⟩,⟨(R u1 Z817 1),Z4543,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u36 Z1723 36),Z5282,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R (R (R u114 Z2608 114) u116 116) u122 122),Z6759,(R (R (R u114 Z2608 114) u116 116) u122 122),(R (R (R u114 Z2608 114) u116 116) u122 122)⟩⟩,⟨⟨(R u7 Z305 7),Z3983,(R Z7669 u44 44),(R u7 Z305 7)⟩,⟨Z1044,Z4744,Z1044,Z1044⟩,⟨Z1956,(R Z5412 u117 117),Z1956,Z1956⟩,⟨(R u63 Z2843 63),Z6893,(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨Z473,Z4196,Z473,Z473⟩,⟨(R u84 Z1215 84),Z4874,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u121 (R u109 Z2115 109) 121),(R Z5556 u93 93),(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨(R u121 Z3058 121),Z7044,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R (R Z646 u79 79) u93 93),Z4334,(R (R Z646 u79 79) u93 93),(R (R Z646 u79 79) u93 93)⟩,⟨(R u28 Z1417 28),Z5027,(R u28 Z1417 28),(R u28 Z1417 28)⟩,⟨(R u109 Z2330 109),Z5800,(R u109 Z2330 109),(R u109 Z2330 109)⟩,⟨Z3500,(R Z7223 u44 44),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3801,Z7498,(R u65 Z63 65)⟩,⟨(R (R Z886 u20 20) u50 50),Z4596,(R (R Z886 u20 20) u50 50),(R (R Z886 u20 20) u50 50)⟩,⟨Z1791,Z5318,Z1791,Z1791⟩,⟨Z2655,Z6811,Z2655,Z2655⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z4014,Z7777,(R (R u71 Z333 71) u79 79)⟩,⟨Z1098,Z4786,Z1098,Z1098⟩,⟨(R u7 Z1981 7),(R Z5439 u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2888,Z6920,Z2888,Z2888⟩⟩,⟨⟨Z491,(R Z4239 u117 117),Z491,Z491⟩,⟨(R u121 Z1265 121),Z4930,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2175,Z5608,Z2175,Z2175⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7076,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z687,(R Z4371 u93 93),Z687,Z687⟩,⟨(R u62 Z1519 62),Z5201,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R u126 Z2391 126),(R Z5869 u117 117),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3548,(R Z7268 u44 44),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3839,(R Z7563 u44 44),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u114 Z910 114),Z4663,(R u114 Z910 114),(R u114 Z910 114)⟩,⟨(R u36 Z1830 36),Z5342,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨Z2729,(R Z6854 u116 116),Z2729,Z2729⟩⟩,⟨⟨(R u71 Z365 71),Z4058,(R Z7808 u44 44),(R u71 Z365 71)⟩,⟨(R u7 Z1135 7),(R Z4809 u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2019 71),Z5476,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2935 57),Z6959,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z543,Z4271,Z543,Z543⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),(R Z4952 u93 93),(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨Z2221,Z5644,Z2221,Z2221⟩,⟨Z3357,Z7121,Z3357,Z3357⟩⟩,⟨⟨(R u7 Z722 7),(R Z4413 u93 93),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R (R Z1605 u79 79) u93 93) u127 127),(R Z5224 u93 93),(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127)⟩,⟨Z2454,Z6649,Z2454,Z2454⟩,⟨Z3595,Z7300,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3671,(R Z7384 u44 44),(R u1 Z17 1)⟩,⟨Z799,(R Z4456 u117 117),Z799,Z799⟩,⟨(R u65 Z1689 65),(R Z5264 u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2506 u128 128),Z6739,(R Z2506 u128 128),(R Z2506 u128 128)⟩⟩,⟨⟨Z269,Z3881,Z7636,Z269⟩,⟨(R (R (R u84 Z1018 84) u92 92) u116 116),Z4721,(R (R (R u84 Z1018 84) u92 92) u116 116),(R (R (R u84 Z1018 84) u92 92) u116 116)⟩,⟨Z1928,Z5383,Z1928,Z1928⟩,⟨Z2825,(R (R Z6879 u44 44) u116 116),Z2825,Z2825⟩⟩,⟨⟨Z440,Z4104,(R Z7846 u116 116),Z440⟩,⟨Z1182,Z4849,Z1182,Z1182⟩,⟨Z2072,(R Z5519 u93 93),Z2072,Z2072⟩,⟨(R u57 Z3020 57),(R Z7012 u44 44),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z587,Z4306,Z587,Z587⟩,⟨(R u28 Z1395 28),Z4988,(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨Z2275,Z5758,Z2275,Z2275⟩,⟨Z3454,Z7187,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3756,Z7461,(R u65 Z33 65)⟩,⟨(R u65 Z843 65),Z4548,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u114 Z1744 114),Z5295,(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨Z2613,Z6763,Z2613,Z2613⟩⟩,⟨⟨(R u7 Z315 7),Z3988,(R Z7676 u116 116),(R u7 Z315 7)⟩,⟨(R Z1072 u117 117),Z4768,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1962,(R Z5421 u93 93),Z1962,Z1962⟩,⟨(R (R Z2872 u117 117) u127 127),(R Z6897 u44 44),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨Z479,Z4203,Z479,Z479⟩,⟨Z1223,Z4887,Z1223,Z1223⟩,⟨(R u121 Z2123 121),(R Z5569 u93 93),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3071,(R Z7049 u44 44),Z3071,Z3071⟩⟩,⟨⟨Z657,Z4344,Z657,Z657⟩,⟨(R Z1470 u61 61),Z5040,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R (R u109 Z2342 109) u125 125),(R Z5811 u117 117),(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,⟨Z3506,Z7229,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3808,Z7511,(R u65 Z67 65)⟩,⟨(R u84 Z892 84),(R Z4607 u117 117),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1808,Z5324,Z1808,Z1808⟩,⟨Z2659,Z6817,Z2659,Z2659⟩⟩,⟨⟨(R u7 Z337 7),Z4031,(R Z7783 u44 44),(R u7 Z337 7)⟩,⟨Z1103,Z4792,Z1103,Z1103⟩,⟨(R u7 Z1990 7),Z5457,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z2900 u64 64),Z6927,(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨Z503,Z4246,Z503,Z503⟩,⟨(R u121 Z1277 121),Z4935,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2185 u122 122),Z5614,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨Z3317,Z7087,Z3317,Z3317⟩⟩,⟨⟨(R Z699 u94 94),(R Z4383 u93 93),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1555,Z5206,Z1555,Z1555⟩,⟨Z2406,Z6065,Z2406,Z2406⟩,⟨Z3566,Z7275,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3859,Z7577,(R u84 Z181 84)⟩,⟨(R Z940 u20 20),Z4667,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R u36 Z1839 36) u44 44),(R Z5348 u117 117),(R (R u36 Z1839 36) u44 44),(R (R u36 Z1839 36) u44 44)⟩,⟨(R Z2743 u61 61),Z6858,(R Z2743 u61 61),(R Z2743 u61 61)⟩⟩,⟨⟨(R u71 Z369 71),Z4063,Z7822,(R u71 Z369 71)⟩,⟨(R u7 Z1143 7),(R Z4815 u93 93),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2030,Z5489,Z2030,Z2030⟩,⟨(R u57 Z2941 57),Z6971,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u28 Z549 28),Z4276,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u28 Z1342 28),Z4959,(R u28 Z1342 28),(R u28 Z1342 28)⟩,⟨Z2226,Z5650,Z2226,Z2226⟩,⟨Z3384,Z7145,Z3384,Z3384⟩⟩,⟨⟨Z768,Z4427,Z768,Z768⟩,⟨(R u28 Z1611 28),(R Z5230 u93 93),(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6685,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3610,Z7306,Z3610,Z3610⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3677,(R Z7394 u44 44),(R u65 Z21 65)⟩,⟨Z804,Z4462,Z804,Z804⟩,⟨(R u65 Z1698 65),Z5270,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 (R u114 Z2535 114) 121),(R Z6744 u44 44),(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩⟩,⟨⟨Z292,Z3885,Z7653,Z292⟩,⟨(R (R (R u84 Z1022 84) u92 92) u116 116),Z4734,(R (R (R u84 Z1022 84) u92 92) u116 116),(R (R (R u84 Z1022 84) u92 92) u116 116)⟩,⟨(R Z1945 u46 46),Z5388,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2831,Z6884,Z2831,Z2831⟩⟩,⟨⟨Z453,Z4112,Z453,Z453⟩,⟨(R Z1203 u20 20),Z4857,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z2079 u100 100),(R Z5539 u93 93),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7021,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R Z596 u92 92),(R Z4316 u93 93),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u28 Z1401 28),Z5010,(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨Z2284,Z5772,Z2284,Z2284⟩,⟨Z3469,Z7195,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3761,(R Z7472 u116 116),(R u1 Z37 1)⟩,⟨(R u65 Z851 65),Z4571,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u114 Z1757 114),Z5305,(R u114 Z1757 114),(R u114 Z1757 114)⟩,⟨Z2620,Z6784,Z2620,Z2620⟩⟩,⟨⟨(R u71 Z319 71),(R Z3994 u93 93),Z7704,(R u71 Z319 71)⟩,⟨Z1076,Z4773,Z1076,Z1076⟩,⟨Z1969,(R (R Z5427 u93 93) u117 117),Z1969,Z1969⟩,⟨(R Z2876 u127 127),Z6905,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z483,Z4212,Z483,Z483⟩,⟨(R u84 Z1227 84),Z4901,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2136,(R (R Z5581 u93 93) u117 117),Z2136,Z2136⟩,⟨(R (R (R Z3121 u92 92) u116 116) u122 122),Z7061,(R (R (R Z3121 u92 92) u116 116) u122 122),(R (R (R Z3121 u92 92) u116 116) u122 122)⟩⟩,⟨⟨(R Z674 u46 46),(R Z4355 u117 117),(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R u62 Z1504 62),(R Z5052 u117 117),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R (R u109 Z2347 109) u125 125),Z5844,(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,⟨Z3528,Z7260,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3826,Z7534,(R u65 Z71 65)⟩,⟨(R u84 Z901 84),Z4614,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R Z1816 u100 100),(R Z5330 u93 93),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R Z2663 u116 116),Z6830,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u7 Z341 7),Z4038,Z7790,(R u7 Z341 7)⟩,⟨Z1121,Z4797,Z1121,Z1121⟩,⟨(R u7 Z1996 7),Z5462,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2914,Z6937,Z2914,Z2914⟩⟩,⟨⟨Z518,Z4255,Z518,Z518⟩,⟨(R u28 Z1290 28),Z4941,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2189,(R Z5621 u117 117),Z2189,Z2189⟩,⟨Z3325,Z7102,Z3325,Z3325⟩⟩,⟨⟨(R Z704 u94 94),(R Z4396 u93 93),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u63 Z1566 63),Z5212,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u63 Z2418 63),Z6257,(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3581,Z7284,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3863,(R Z7603 u116 116),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z947 84),Z4698,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R (R u36 Z1843 36) u44 44),Z5364,(R (R u36 Z1843 36) u44 44),(R (R u36 Z1843 36) u44 44)⟩,⟨(R u62 Z2774 62),Z6863,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u1 Z389 1),Z4071,Z7826,(R u1 Z389 1)⟩,⟨(R u7 Z1149 7),(R Z4821 u93 93),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u36 Z2041 36),(R Z5499 u117 117),(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u121 Z2955 121),(R Z6978 u44 44),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z557,Z4286,Z557,Z557⟩,⟨Z1358,Z4964,Z1358,Z1358⟩,⟨Z2234,Z5722,Z2234,Z2234⟩,⟨Z3390,(R Z7154 u44 44),Z3390,Z3390⟩⟩,⟨⟨Z776,Z4432,Z776,Z776⟩,⟨(R u28 Z1618 28),Z5236,(R u28 Z1618 28),(R u28 Z1618 28)⟩,⟨Z2484,Z6716,Z2484,Z2484⟩,⟨Z3619,Z7336,Z3619,Z3619⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3649,Z7364,(R u1 Z5 1)⟩,⟨Z781,Z4442,Z781,Z781⟩,⟨(R (R Z1653 u92 92) u94 94),(R Z5243 u117 117),(R (R Z1653 u92 92) u94 94),(R (R Z1653 u92 92) u94 94)⟩,⟨Z2493,Z6726,Z2493,Z2493⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3874,Z7622,(R u71 (R u65 Z231 65) 71)⟩,⟨Z961,Z4703,Z961,Z961⟩,⟨(R u109 Z1899 109),Z5371,(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨(R u62 Z2792 62),Z6868,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u65 Z421 65),Z4084,Z7831,(R u65 Z421 65)⟩,⟨(R u71 Z1165 71),Z4828,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u36 Z2049 36),Z5506,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u121 Z2963 121),(R Z6990 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z574,(R Z4297 u117 117),Z574,Z574⟩,⟨Z1385,(R Z4976 u93 93),Z1385,Z1385⟩,⟨Z2239,Z5736,Z2239,Z2239⟩,⟨Z3427,Z7166,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3713,Z7428,(R u65 Z26 65)⟩,⟨(R Z809 u79 79),Z4535,(R Z809 u79 79),(R Z809 u79 79)⟩,⟨Z1706,Z5278,Z1706,Z1706⟩,⟨(R u114 Z2593 114),Z6756,(R u114 Z2593 114),(R u114 Z2593 114)⟩⟩,⟨⟨Z297,Z3974,(R Z7658 u116 116),Z297⟩,⟨Z1032,Z4740,Z1032,Z1032⟩,⟨Z1951,(R Z5408 u117 117),Z1951,Z1951⟩,⟨Z2838,Z6889,Z2838,Z2838⟩⟩,⟨⟨Z469,Z4191,Z469,Z469⟩,⟨Z1210,Z4869,Z1210,Z1210⟩,⟨(R u57 Z2086 57),(R Z5549 u93 93),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3046 121),Z7037,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z621 u45 45),Z4328,(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R u28 Z1413 28),Z5022,(R u28 Z1413 28),(R u28 Z1413 28)⟩,⟨(R Z2293 u100 100),Z5786,(R Z2293 u100 100),(R Z2293 u100 100)⟩,⟨Z3489,Z7212,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3787,(R (R Z7484 u44 44) u116 116),(R u1 Z42 1)⟩,⟨Z864,Z4583,Z864,Z864⟩,⟨(R u36 Z1770 36),Z5314,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨Z2638,(R Z6791 u116 116),Z2638,Z2638⟩⟩,⟨⟨(R u71 Z328 71),Z4000,Z7769,(R u71 Z328 71)⟩,⟨Z1082,Z4782,Z1082,Z1082⟩,⟨Z1975,Z5434,Z1975,Z1975⟩,⟨Z2882,(R Z6913 u44 44),Z2882,Z2882⟩⟩,⟨⟨Z488,Z4228,Z488,Z488⟩,⟨(R u57 Z1242 57),Z4926,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2166,(R Z5604 u117 117),Z2166,Z2166⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),Z7070,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩⟩,⟨⟨Z679,Z4362,Z679,Z679⟩,⟨(R u62 Z1515 62),Z5197,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u126 Z2386 126),(R Z5863 u117 117),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3545,Z7265,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3831,(R Z7557 u44 44),(R u71 (R u65 Z115 65) 71)⟩,⟨Z907,(R Z4659 u117 117),Z907,Z907⟩,⟨(R u36 Z1824 36),(R Z5337 u93 93),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u36 Z2674 36),Z6850,(R u36 Z2674 36),(R u36 Z2674 36)⟩⟩,⟨⟨(R u71 Z362 71),Z4044,(R Z7799 u44 44),(R u71 Z362 71)⟩,⟨(R Z1128 u94 94),Z4804,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u71 Z2013 71),Z5470,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R Z2929 u116 116) u128 128),Z6952,(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨Z535,Z4263,Z535,Z535⟩,⟨Z1313,(R Z4948 u117 117),Z1313,Z1313⟩,⟨(R Z2213 u44 44),Z5635,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3351,(R Z7114 u44 44),Z3351,Z3351⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4408 u93 93) u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),Z5219,(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨Z2432,Z6577,Z2432,Z2432⟩,⟨Z3589,(R Z7292 u116 116),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3656,(R Z7373 u44 44),(R u1 Z14 1)⟩,⟨Z796,Z4451,Z796,Z796⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),Z5259,(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨(R Z2503 u128 128),Z6733,(R Z2503 u128 128),(R Z2503 u128 128)⟩⟩,⟨⟨Z265,Z3878,(R Z7627 u44 44),Z265⟩,⟨(R u84 Z1002 84),(R Z4714 u117 117),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1924,(R Z5378 u117 117),Z1924,Z1924⟩,⟨(R u126 (R u114 Z2815 114) 126),(R Z6876 u116 116),(R u126 (R u114 Z2815 114) 126),(R u126 (R u114 Z2815 114) 126)⟩⟩,⟨⟨(R u65 Z428 65),Z4096,(R Z7843 u44 44),(R u65 Z428 65)⟩,⟨(R u71 Z1172 71),(R Z4834 u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2064,(R Z5516 u93 93),Z2064,Z2064⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7004,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z581,Z4302,Z581,Z581⟩,⟨(R Z1390 u92 92),Z4984,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2271,(R Z5748 u117 117),Z2271,Z2271⟩,⟨Z3446,(R Z7172 u116 116),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3719,Z7456,(R u65 Z30 65)⟩,⟨(R u1 Z823 1),Z4544,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u36 Z1725 36),Z5283,(R u36 Z1725 36),(R u36 Z1725 36)⟩,⟨(R (R (R u114 Z2610 114) u116 116) u122 122),(R Z6760 u44 44),(R (R (R u114 Z2610 114) u116 116) u122 122),(R (R (R u114 Z2610 114) u116 116) u122 122)⟩⟩,⟨⟨(R u7 Z306 7),Z3984,Z7670,(R u7 Z306 7)⟩,⟨Z1046,Z4746,Z1046,Z1046⟩,⟨Z1957,(R Z5413 u117 117),Z1957,Z1957⟩,⟨Z2848,Z6894,Z2848,Z2848⟩⟩,⟨⟨Z476,(R Z4199 u93 93),Z476,Z476⟩,⟨Z1217,Z4884,Z1217,Z1217⟩,⟨(R u121 Z2117 121),(R Z5557 u93 93),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3059 121),Z7045,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z652,Z4336,Z652,Z652⟩,⟨(R u28 (R Z1419 u20 20) 28),Z5037,(R u28 (R Z1419 u20 20) 28),(R u28 (R Z1419 u20 20) 28)⟩,⟨(R u109 Z2334 109),(R Z5807 u117 117),(R u109 Z2334 109),(R u109 Z2334 109)⟩,⟨Z3501,Z7224,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3803,Z7505,(R u65 Z64 65)⟩,⟨(R (R Z887 u20 20) u50 50),Z4601,(R (R Z887 u20 20) u50 50),(R (R Z887 u20 20) u50 50)⟩,⟨Z1802,Z5320,Z1802,Z1802⟩,⟨Z2656,Z6812,Z2656,Z2656⟩⟩,⟨⟨Z334,Z4022,(R Z7778 u44 44),Z334⟩,⟨Z1100,Z4788,Z1100,Z1100⟩,⟨(R u7 Z1984 7),Z5440,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2890,Z6923,Z2890,Z2890⟩⟩,⟨⟨Z492,(R Z4240 u117 117),Z492,Z492⟩,⟨(R u121 Z1270 121),Z4932,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2177,Z5610,Z2177,Z2177⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7077,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z689,(R Z4372 u93 93),Z689,Z689⟩,⟨(R u62 Z1520 62),Z5203,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u126 Z2393 126),Z6029,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3550,(R Z7270 u116 116),Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z141,Z3840,(R Z7566 u116 116),Z141⟩,⟨Z917,Z4664,Z917,Z917⟩,⟨(R u36 Z1831 36),Z5343,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2735,Z6855,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z366 71),Z4059,(R Z7810 u116 116),(R u71 Z366 71)⟩,⟨(R u7 Z1137 7),Z4810,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2021 71),(R Z5477 u117 117),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2936 57),Z6962,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R Z544 u79 79),Z4272,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R (R Z1339 u94 94) u122 122),Z4953,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2222,Z5645,Z2222,Z2222⟩,⟨Z3372,Z7123,Z3372,Z3372⟩⟩,⟨⟨(R u7 Z723 7),(R Z4414 u93 93),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1606,(R Z5225 u93 93),Z1606,Z1606⟩,⟨Z2463,(R Z6673 u44 44),Z2463,Z2463⟩,⟨Z3596,Z7301,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3672,(R Z7388 u44 44),(R u1 Z18 1)⟩,⟨Z800,Z4459,Z800,Z800⟩,⟨(R u65 Z1692 65),Z5265,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2507,Z6740,Z2507,Z2507⟩⟩,⟨⟨Z287,Z3882,(R Z7639 u44 44),Z287⟩,⟨(R (R u84 Z1019 84) u116 116),Z4722,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1931,Z5385,Z1931,Z1931⟩,⟨Z2826,(R Z6880 u44 44),Z2826,Z2826⟩⟩,⟨⟨Z447,(R Z4107 u117 117),(R Z7848 u116 116),Z447⟩,⟨Z1186,Z4850,Z1186,Z1186⟩,⟨Z2076,(R Z5535 u93 93),Z2076,Z2076⟩,⟨(R u57 Z3021 57),(R Z7018 u44 44),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z590,Z4307,Z590,Z590⟩,⟨(R u28 Z1397 28),Z4989,(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2278,Z5759,Z2278,Z2278⟩,⟨Z3455,Z7190,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3758,Z7469,(R u65 Z34 65)⟩,⟨(R u65 Z845 65),Z4556,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u114 Z1746 114),Z5296,(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨Z2614,Z6764,Z2614,Z2614⟩⟩,⟨⟨(R u7 Z316 7),Z3990,(R (R Z7683 u44 44) u116 116),(R u7 Z316 7)⟩,⟨(R (R Z1073 u93 93) u117 117),Z4769,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z1963,(R Z5422 u93 93),Z1963,Z1963⟩,⟨(R (R Z2873 u117 117) u127 127),Z6898,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨Z480,Z4204,Z480,Z480⟩,⟨Z1224,Z4895,Z1224,Z1224⟩,⟨(R u121 Z2125 121),(R Z5570 u93 93),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R Z3092 u44 44) u64 64),(R Z7051 u116 116),(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨Z663,Z4350,Z663,Z663⟩,⟨(R Z1471 u61 61),Z5048,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R (R u109 Z2344 109) u125 125),(R Z5812 u117 117),(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,⟨Z3519,Z7231,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3809,(R Z7518 u44 44),(R u65 Z68 65)⟩,⟨(R u114 (R u84 Z894 84) 114),(R Z4608 u117 117),(R u114 (R u84 Z894 84) 114),(R u114 (R u84 Z894 84) 114)⟩,⟨(R Z1813 u100 100),Z5325,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R Z2660 u116 116),Z6820,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u7 Z338 7),Z4032,(R Z7785 u116 116),(R u7 Z338 7)⟩,⟨Z1112,Z4794,Z1112,Z1112⟩,⟨(R u7 Z1992 7),Z5459,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z2902 u64 64),(R Z6928 u44 44),(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨Z514,Z4247,Z514,Z514⟩,⟨(R Z1282 u93 93),Z4937,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R Z2186 u122 122),Z5615,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3318,Z7090,Z3318,Z3318⟩⟩,⟨⟨(R Z701 u94 94),(R Z4384 u93 93),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u63 Z1557 63),(R Z5208 u93 93),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u63 Z2407 63),Z6073,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3568,(R Z7276 u116 116),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3860,Z7598,(R u84 Z184 84)⟩,⟨(R Z942 u20 20),Z4668,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R (R u36 Z1840 36) u44 44),Z5349,(R (R u36 Z1840 36) u44 44),(R (R u36 Z1840 36) u44 44)⟩,⟨(R Z2744 u61 61),(R Z6859 u44 44),(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨(R u71 Z370 71),Z4064,(R Z7823 u44 44),(R u71 Z370 71)⟩,⟨(R u7 Z1145 7),(R Z4816 u93 93),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u36 Z2035 36),(R Z5490 u117 117),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u57 Z2945 57),Z6973,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z551,Z4278,Z551,Z551⟩,⟨(R u28 Z1346 28),Z4961,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2230,(R Z5713 u117 117),Z2230,Z2230⟩,⟨Z3385,Z7146,Z3385,Z3385⟩⟩,⟨⟨Z770,Z4428,Z770,Z770⟩,⟨(R u28 Z1612 28),(R (R Z5231 u93 93) u117 117),(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨(R (R Z2479 u44 44) u64 64),(R Z6709 u116 116),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3611,Z7323,Z3611,Z3611⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3707,Z7396,(R u65 Z22 65)⟩,⟨(R Z805 u79 79),Z4463,(R Z805 u79 79),(R Z805 u79 79)⟩,⟨(R u65 Z1700 65),Z5272,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 (R u114 Z2541 114) 121),(R Z6746 u116 116),(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩⟩,⟨⟨Z293,Z3886,Z7654,Z293⟩,⟨Z1023,Z4735,Z1023,Z1023⟩,⟨(R Z1946 u46 46),Z5398,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2832,Z6885,Z2832,Z2832⟩⟩,⟨⟨Z456,Z4114,Z456,Z456⟩,⟨(R Z1205 u20 20),Z4859,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2080,(R Z5540 u93 93),Z2080,Z2080⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7027 u44 44),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R Z597 u92 92),Z4317,(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R u28 Z1404 28),Z5014,(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2287,Z5780,Z2287,Z2287⟩,⟨Z3470,Z7197,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3762,Z7473,(R u1 Z38 1)⟩,⟨(R u65 Z853 65),(R Z4575 u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u114 Z1758 114),(R Z5307 u117 117),(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨Z2623,Z6785,Z2623,Z2623⟩⟩,⟨⟨(R u71 Z321 71),(R Z3995 u93 93),(R Z7716 u116 116),(R u71 Z321 71)⟩,⟨Z1077,Z4774,Z1077,Z1077⟩,⟨Z1971,(R Z5428 u93 93),Z1971,Z1971⟩,⟨(R (R Z2877 u117 117) u127 127),Z6909,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z484,Z4216,Z484,Z484⟩,⟨Z1228,Z4921,Z1228,Z1228⟩,⟨(R (R Z2157 u44 44) u46 46),(R (R Z5582 u93 93) u117 117),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨(R (R (R (R Z3123 u92 92) u116 116) u122 122) u128 128),Z7062,(R (R (R (R Z3123 u92 92) u116 116) u122 122) u128 128),(R (R (R (R Z3123 u92 92) u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R Z675 u46 46),(R Z4356 u117 117),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u62 Z1507 62),Z5054,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R u126 (R u109 Z2377 109) 126),Z5845,(R u126 (R u109 Z2377 109) 126),(R u126 (R u109 Z2377 109) 126)⟩,⟨Z3531,(R Z7261 u44 44),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3827,Z7538,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u114 (R u84 Z903 84) 114),Z4616,(R u114 (R u84 Z903 84) 114),(R u114 (R u84 Z903 84) 114)⟩,⟨Z1817,(R Z5331 u93 93),Z1817,Z1817⟩,⟨(R Z2664 u116 116),Z6832,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u7 Z342 7),Z4039,(R (R Z7792 u44 44) u116 116),(R u7 Z342 7)⟩,⟨(R Z1123 u94 94),(R Z4799 u93 93),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u7 Z1997 7),Z5464,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2920,Z6939,Z2920,Z2920⟩⟩,⟨⟨Z519,Z4256,Z519,Z519⟩,⟨(R u28 Z1291 28),Z4942,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2204,Z5622,Z2204,Z2204⟩,⟨Z3326,Z7109,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z707 7),(R Z4402 u93 93),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u63 Z1572 63),Z5213,(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨(R u63 Z2420 63),Z6329,(R u63 Z2420 63),(R u63 Z2420 63)⟩,⟨Z3582,(R Z7285 u116 116),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3864,Z7604,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z948 84),Z4699,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R (R u36 Z1844 36) u44 44),Z5366,(R (R u36 Z1844 36) u44 44),(R (R u36 Z1844 36) u44 44)⟩,⟨(R u62 Z2780 62),Z6864,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u1 Z398 1),Z4072,(R Z7827 u44 44),(R u1 Z398 1)⟩,⟨Z1151,(R (R Z4822 u93 93) u117 117),Z1151,Z1151⟩,⟨(R u36 Z2042 36),Z5500,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u121 Z2956 121),Z6979,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u28 Z558 28),Z4288,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨Z1378,(R Z4966 u93 93),Z1378,Z1378⟩,⟨Z2235,Z5723,Z2235,Z2235⟩,⟨Z3415,(R Z7156 u116 116),Z3415,Z3415⟩⟩,⟨⟨Z777,Z4434,Z777,Z777⟩,⟨Z1620,Z5237,Z1620,Z1620⟩,⟨Z2485,Z6722,Z2485,Z2485⟩,⟨Z3620,Z7338,Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3651,(R Z7366 u44 44),(R u1 Z6 1)⟩,⟨Z783,Z4443,Z783,Z783⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z5244,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨Z2495,(R Z6727 u44 44),Z2495,Z2495⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3875,Z7624,(R u71 (R u65 Z232 65) 71)⟩,⟨Z969,Z4704,Z969,Z969⟩,⟨(R u109 Z1902 109),Z5373,(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨(R u126 (R u114 Z2809 114) 126),Z6869,(R u126 (R u114 Z2809 114) 126),(R u126 (R u114 Z2809 114) 126)⟩⟩,⟨⟨(R u65 Z422 65),Z4086,(R Z7832 u116 116),(R u65 Z422 65)⟩,⟨(R u71 Z1167 71),Z4829,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2050,(R Z5511 u93 93),Z2050,Z2050⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z6991,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z576,(R Z4298 u117 117),Z576,Z576⟩,⟨Z1387,(R Z4977 u93 93),Z1387,Z1387⟩,⟨Z2240,Z5744,Z2240,Z2240⟩,⟨Z3428,(R Z7167 u44 44),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3715,Z7437,(R u65 Z27 65)⟩,⟨Z811,(R Z4539 u117 117),Z811,Z811⟩,⟨Z1712,Z5280,Z1712,Z1712⟩,⟨(R u114 Z2605 114),Z6757,(R u114 Z2605 114),(R u114 Z2605 114)⟩⟩,⟨⟨Z298,Z3976,Z7659,Z298⟩,⟨Z1038,Z4741,Z1038,Z1038⟩,⟨Z1952,Z5409,Z1952,Z1952⟩,⟨(R u63 Z2839 63),Z6890,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨Z470,Z4192,Z470,Z470⟩,⟨Z1212,Z4871,Z1212,Z1212⟩,⟨(R u57 Z2093 57),(R Z5552 u93 93),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z3047 121),Z7038,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R Z625 u45 45),Z4330,(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R u28 (R Z1415 u20 20) 28),Z5024,(R u28 (R Z1415 u20 20) 28),(R u28 (R Z1415 u20 20) 28)⟩,⟨(R Z2294 u100 100),Z5797,(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨Z3495,Z7218,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3789,(R Z7485 u44 44),(R u1 Z44 1)⟩,⟨Z869,Z4584,Z869,Z869⟩,⟨(R u36 Z1771 36),Z5316,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨Z2651,Z6806,Z2651,Z2651⟩⟩,⟨⟨(R u71 Z329 71),Z4010,Z7771,(R u71 Z329 71)⟩,⟨Z1088,Z4784,Z1088,Z1088⟩,⟨Z1976,Z5436,Z1976,Z1976⟩,⟨Z2884,Z6916,Z2884,Z2884⟩⟩,⟨⟨Z489,Z4235,Z489,Z489⟩,⟨(R u57 Z1248 57),Z4927,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2171,Z5605,Z2171,Z2171⟩,⟨(R u63 Z3228 63),Z7073,(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨Z680,Z4363,Z680,Z680⟩,⟨(R u62 Z1516 62),Z5198,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u126 Z2388 126),(R Z5864 u117 117),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3546,Z7266,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3833,Z7560,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u114 Z908 114),(R Z4660 u117 117),(R u114 Z908 114),(R u114 Z908 114)⟩,⟨(R u36 Z1825 36),(R Z5338 u93 93),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u36 Z2683 36),Z6851,(R u36 Z2683 36),(R u36 Z2683 36)⟩⟩,⟨⟨(R u71 Z363 71),Z4055,(R Z7801 u116 116),(R u71 Z363 71)⟩,⟨Z1129,Z4806,Z1129,Z1129⟩,⟨(R u71 Z2016 71),Z5471,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R Z2930 u116 116) u128 128),(R Z6955 u44 44),(R (R Z2930 u116 116) u128 128),(R (R Z2930 u116 116) u128 128)⟩⟩,⟨⟨(R Z540 u79 79),Z4264,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1322,Z4949,Z1322,Z1322⟩,⟨(R Z2214 u44 44),Z5636,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3353,Z7115,Z3353,Z3353⟩⟩,⟨⟨(R u7 Z719 7),(R Z4411 u93 93),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R (R Z1603 u79 79) u93 93) u127 127),Z5220,(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127)⟩,⟨(R u109 Z2438 109),(R Z6585 u44 44),(R u109 Z2438 109),(R u109 Z2438 109)⟩,⟨Z3591,Z7295,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3663,Z7380,(R u1 Z15 1)⟩,⟨Z797,Z4452,Z797,Z797⟩,⟨(R u1 Z1666 1),Z5261,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2504 u128 128),Z6735,(R Z2504 u128 128),(R Z2504 u128 128)⟩⟩,⟨⟨Z267,Z3879,(R Z7630 u116 116),Z267⟩,⟨(R u84 Z1008 84),(R Z4715 u117 117),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1925,Z5379,Z1925,Z1925⟩,⟨(R u126 (R u114 Z2816 114) 126),Z6877,(R u126 (R u114 Z2816 114) 126),(R u126 (R u114 Z2816 114) 126)⟩⟩,⟨⟨(R u65 Z430 65),Z4102,(R (R Z7844 u44 44) u116 116),(R u65 Z430 65)⟩,⟨(R u71 Z1174 71),Z4835,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2070,(R (R Z5517 u93 93) u117 117),Z2070,Z2070⟩,⟨Z3018,(R Z7005 u44 44),Z3018,Z3018⟩⟩,⟨⟨Z583,Z4303,Z583,Z583⟩,⟨(R Z1391 u92 92),Z4986,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2272,Z5750,Z2272,Z2272⟩,⟨Z3451,Z7179,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3722,(R Z7457 u44 44),(R u65 Z31 65)⟩,⟨(R u1 Z830 1),Z4546,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u36 Z1727 36),Z5293,(R u36 Z1727 36),(R u36 Z1727 36)⟩,⟨(R (R u114 Z2611 114) u122 122),Z6761,(R (R u114 Z2611 114) u122 122),(R (R u114 Z2611 114) u122 122)⟩⟩,⟨⟨(R u7 Z310 7),Z3986,(R Z7671 u116 116),(R u7 Z310 7)⟩,⟨Z1049,Z4748,Z1049,Z1049⟩,⟨Z1960,Z5415,Z1960,Z1960⟩,⟨Z2857,Z6895,Z2857,Z2857⟩⟩,⟨⟨Z477,(R Z4200 u93 93),Z477,Z477⟩,⟨(R u84 Z1219 84),(R Z4885 u117 117),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u121 Z2119 121),(R Z5567 u93 93),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3060 121),Z7046,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z653,Z4342,Z653,Z653⟩,⟨Z1461,(R Z5038 u117 117),Z1461,Z1461⟩,⟨(R u109 Z2336 109),Z5808,(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨Z3503,(R Z7225 u116 116),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3805,(R Z7508 u44 44),(R u65 Z65 65)⟩,⟨(R (R Z890 u20 20) u50 50),Z4602,(R (R Z890 u20 20) u50 50),(R (R Z890 u20 20) u50 50)⟩,⟨Z1803,Z5322,Z1803,Z1803⟩,⟨Z2657,Z6815,Z2657,Z2657⟩⟩,⟨⟨(R u7 Z335 7),Z4024,(R Z7780 u116 116),(R u7 Z335 7)⟩,⟨Z1101,Z4789,Z1101,Z1101⟩,⟨(R u7 Z1986 7),Z5441,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2897,Z6925,Z2897,Z2897⟩⟩,⟨⟨Z493,Z4243,Z493,Z493⟩,⟨(R u121 Z1271 121),(R Z4933 u117 117),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2180,Z5612,Z2180,Z2180⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7078 u44 44),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z691,(R Z4379 u93 93),Z691,Z691⟩,⟨Z1553,(R Z5204 u117 117),Z1553,Z1553⟩,⟨(R u126 Z2394 126),Z6041,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3563,Z7273,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3854,Z7569,(R Z162 u20 20)⟩,⟨Z935,Z4665,Z935,Z935⟩,⟨(R u36 Z1834 36),Z5345,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R Z2740 u61 61),Z6856,(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨(R u71 Z367 71),Z4060,(R (R Z7813 u44 44) u116 116),(R u71 Z367 71)⟩,⟨(R u7 Z1139 7),Z4811,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2022 71),Z5478,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2939 57),Z6964,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z545 u79 79),Z4274,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),Z4956,(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨Z2223,(R Z5647 u117 117),Z2223,Z2223⟩,⟨Z3373,(R Z7124 u44 44),Z3373,Z3373⟩⟩,⟨⟨(R u7 Z725 7),(R Z4415 u93 93),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u28 Z1607 28),(R Z5226 u93 93),(R u28 Z1607 28),(R u28 Z1607 28)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6677,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3606,Z7302,Z3606,Z3606⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3674,(R Z7392 u44 44),(R u65 Z19 65)⟩,⟨Z801,Z4460,Z801,Z801⟩,⟨(R u65 Z1694 65),Z5266,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2518 57),Z6741,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z290,Z3883,(R Z7641 u116 116),Z290⟩,⟨(R (R (R u84 Z1020 84) u92 92) u116 116),Z4723,(R (R (R u84 Z1020 84) u92 92) u116 116),(R (R (R u84 Z1020 84) u92 92) u116 116)⟩,⟨Z1934,(R Z5386 u117 117),Z1934,Z1934⟩,⟨(R u63 Z2827 63),(R Z6881 u116 116),(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨Z450,(R Z4108 u117 117),(R (R Z7849 u44 44) u116 116),Z450⟩,⟨Z1191,Z4854,Z1191,Z1191⟩,⟨(R Z2077 u100 100),(R Z5537 u93 93),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R u57 Z3022 57),Z7019,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z593 u92 92),Z4308,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R u28 Z1398 28),Z5005,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2280,(R Z5770 u117 117),Z2280,Z2280⟩,⟨Z3456,Z7193,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z35,Z3759,(R Z7470 u44 44),Z35⟩,⟨(R u65 Z847 65),Z4564,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u114 Z1755 114),(R Z5303 u117 117),(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨Z2617,Z6770,Z2617,Z2617⟩⟩,⟨⟨(R u7 Z317 7),Z3991,Z7699,(R u7 Z317 7)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z4770 u93 93),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z1965,(R Z5424 u93 93),Z1965,Z1965⟩,⟨(R Z2874 u117 117),(R Z6899 u116 116),(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨Z481,Z4210,Z481,Z481⟩,⟨(R u84 Z1225 84),Z4896,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u121 (R u109 Z2126 109) 121),(R Z5578 u93 93),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R (R (R (R Z3119 u92 92) u116 116) u122 122) u128 128),Z7056,(R (R (R (R Z3119 u92 92) u116 116) u122 122) u128 128),(R (R (R (R Z3119 u92 92) u116 116) u122 122) u128 128)⟩⟩,⟨⟨Z664,Z4351,Z664,Z664⟩,⟨(R Z1472 u61 61),Z5049,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R (R u109 Z2345 109) u125 125),Z5814,(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,⟨Z3524,(R Z7234 u44 44),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3823,(R Z7520 u116 116),(R u65 Z69 65)⟩,⟨(R u114 Z897 114),Z4610,(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R Z1814 u100 100),(R Z5327 u93 93),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2661 u116 116),Z6822,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4035 u117 117),(R Z7787 u44 44),(R u7 Z339 7)⟩,⟨Z1114,(R Z4795 u117 117),Z1114,Z1114⟩,⟨(R u7 Z1993 7),(R Z5460 u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z2903 u64 64),Z6931,(R Z2903 u64 64),(R Z2903 u64 64)⟩⟩,⟨⟨Z515,Z4248,Z515,Z515⟩,⟨Z1288,(R Z4938 u93 93),Z1288,Z1288⟩,⟨(R Z2187 u122 122),Z5618,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3319,Z7094,Z3319,Z3319⟩⟩,⟨⟨(R Z702 u94 94),(R Z4387 u93 93),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u63 Z1560 63),Z5209,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u63 Z2409 63),Z6081,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3569,Z7278,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3861,(R Z7601 u44 44),(R Z189 u100 100)⟩,⟨Z943,(R Z4695 u117 117),Z943,Z943⟩,⟨(R u36 Z1841 36),Z5350,(R u36 Z1841 36),(R u36 Z1841 36)⟩,⟨(R Z2745 u61 61),Z6860,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨Z386,(R Z4067 u93 93),Z7824,Z386⟩,⟨(R u7 Z1146 7),(R Z4817 u93 93),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u36 Z2036 36),Z5491,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u57 Z2947 57),Z6975,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u28 Z552 28),Z4279,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u28 Z1347 28),(R Z4962 u117 117),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2232,Z5714,Z2232,Z2232⟩,⟨Z3386,Z7147,Z3386,Z3386⟩⟩,⟨⟨Z771,Z4429,Z771,Z771⟩,⟨Z1614,(R Z5232 u93 93),Z1614,Z1614⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z6713,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3613,Z7329,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3708,Z7399,(R u65 Z23 65)⟩,⟨(R Z806 u79 79),Z4464,(R Z806 u79 79),(R Z806 u79 79)⟩,⟨(R u65 Z1701 65),(R Z5273 u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 (R u114 Z2542 114) 121),Z6749,(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩⟩,⟨⟨Z294,Z3914,Z7655,Z294⟩,⟨Z1025,Z4736,Z1025,Z1025⟩,⟨(R Z1948 u46 46),(R Z5399 u117 117),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u63 Z2834 63),Z6886,(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨Z459,Z4115,Z459,Z459⟩,⟨(R Z1207 u20 20),Z4863,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R Z2081 u100 100),(R Z5544 u93 93),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u57 Z3032 57),(R Z7031 u44 44),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z598 u92 92),Z4318,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u28 Z1406 28),Z5016,(R u28 Z1406 28),(R u28 Z1406 28)⟩,⟨(R Z2289 u100 100),Z5781,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3471,(R Z7198 u44 44),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3763,(R Z7479 u44 44),(R u1 Z39 1)⟩,⟨(R u65 Z854 65),(R Z4576 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1760 u100 100),(R Z5308 u117 117),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2632,Z6786,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z322 71),(R Z3996 u93 93),Z7717,(R u71 Z322 71)⟩,⟨Z1078,Z4775,Z1078,Z1078⟩,⟨Z1972,(R Z5429 u93 93),Z1972,Z1972⟩,⟨Z2878,Z6910,Z2878,Z2878⟩⟩,⟨⟨Z485,Z4219,Z485,Z485⟩,⟨Z1232,Z4922,Z1232,Z1232⟩,⟨(R (R Z2159 u44 44) u46 46),(R Z5584 u93 93),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨(R u62 Z3192 62),Z7063,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R Z676 u46 46),Z4358,(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R u62 Z1509 62),Z5193,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u126 (R u109 Z2380 109) 126),(R Z5847 u117 117),(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩,⟨Z3533,Z7262,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3828,Z7547,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z904 84),Z4653,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u36 Z1819 36),(R Z5333 u93 93),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2665,Z6838,Z2665,Z2665⟩⟩,⟨⟨(R u7 Z343 7),Z4040,(R Z7793 u44 44),(R u7 Z343 7)⟩,⟨(R Z1124 u94 94),Z4800,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u71 Z2007 71),Z5466,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R Z2925 u116 116) u128 128),Z6940,(R (R Z2925 u116 116) u128 128),(R (R Z2925 u116 116) u128 128)⟩⟩,⟨⟨Z522,(R Z4259 u93 93),Z522,Z522⟩,⟨(R u28 Z1299 28),Z4943,(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2207,Z5623,Z2207,Z2207⟩,⟨Z3327,Z7110,Z3327,Z3327⟩⟩,⟨⟨(R u7 Z710 7),(R Z4403 u93 93),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1574,Z5215,Z1574,Z1574⟩,⟨(R Z2423 u45 45),Z6337,(R Z2423 u45 45),(R Z2423 u45 45)⟩,⟨Z3583,Z7286,Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3866,Z7612,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z950 84),Z4700,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1871,Z5368,Z1871,Z1871⟩,⟨(R u62 Z2781 62),(R Z6865 u44 44),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u1 Z402 1),Z4079,(R (R Z7828 u44 44) u116 116),(R u1 Z402 1)⟩,⟨(R u71 Z1158 71),(R Z4823 u93 93),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2044,Z5501,Z2044,Z2044⟩,⟨(R u121 Z2957 121),(R Z6980 u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u28 Z560 28),Z4294,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨Z1379,(R Z4969 u93 93),Z1379,Z1379⟩,⟨Z2236,Z5733,Z2236,Z2236⟩,⟨Z3422,Z7158,Z3422,Z3422⟩⟩,⟨⟨Z778,Z4435,Z778,Z778⟩,⟨(R u28 Z1623 28),Z5238,(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨Z2487,Z6723,Z2487,Z2487⟩,⟨Z3644,(R Z7339 u44 44),Z3644,Z3644⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3653,Z7367,(R u1 Z12 1)⟩,⟨Z784,Z4444,Z784,Z784⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),Z5245,(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨Z2498,(R Z6729 u116 116),Z2498,Z2498⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3876,(R Z7625 u116 116),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z997 84),(R Z4711 u117 117),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u109 Z1908 109),Z5375,(R u109 Z1908 109),(R u109 Z1908 109)⟩,⟨(R u126 Z2812 126),(R Z6874 u44 44),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u65 Z424 65),Z4088,(R Z7833 u44 44),(R u65 Z424 65)⟩,⟨(R u71 Z1169 71),Z4831,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2058,(R Z5512 u93 93),Z2058,Z2058⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7002,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z577,(R Z4299 u117 117),Z577,Z577⟩,⟨(R Z1388 u92 92),Z4980,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2241,Z5745,Z2241,Z2241⟩,⟨Z3443,(R (R Z7168 u44 44) u116 116),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3716,(R Z7440 u44 44),(R u65 Z28 65)⟩,⟨(R u1 Z814 1),(R Z4540 u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u36 Z1714 36),(R Z5281 u117 117),(R u36 Z1714 36),(R u36 Z1714 36)⟩,⟨(R (R (R u114 Z2607 114) u116 116) u122 122),Z6758,(R (R (R u114 Z2607 114) u116 116) u122 122),(R (R (R u114 Z2607 114) u116 116) u122 122)⟩⟩,⟨⟨(R u7 Z304 7),Z3982,Z7668,(R u7 Z304 7)⟩,⟨Z1041,Z4742,Z1041,Z1041⟩,⟨Z1954,Z5410,Z1954,Z1954⟩,⟨(R u63 Z2842 63),Z6892,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨Z472,Z4195,Z472,Z472⟩,⟨(R u84 Z1213 84),Z4873,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u121 Z2112 121),(R Z5554 u93 93),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z3048 121),Z7041,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u109 Z632 109),Z4332,(R u109 Z632 109),(R u109 Z632 109)⟩,⟨(R u28 (R Z1416 u20 20) 28),Z5026,(R u28 (R Z1416 u20 20) 28),(R u28 (R Z1416 u20 20) 28)⟩,⟨(R u109 Z2325 109),Z5799,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3498,Z7220,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3800,(R Z7488 u116 116),(R u65 Z62 65)⟩,⟨Z881,Z4594,Z881,Z881⟩,⟨(R u36 Z1773 36),Z5317,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2652,Z6809,Z2652,Z2652⟩⟩,⟨⟨(R u71 Z332 71),Z4012,Z7775,(R u71 Z332 71)⟩,⟨Z1092,(R Z4785 u93 93),Z1092,Z1092⟩,⟨Z1977,Z5438,Z1977,Z1977⟩,⟨Z2885,Z6917,Z2885,Z2885⟩⟩,⟨⟨Z490,Z4236,Z490,Z490⟩,⟨(R u57 Z1254 57),Z4928,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2173,Z5606,Z2173,Z2173⟩,⟨(R u63 Z3231 63),Z7075,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z683,Z4364,Z683,Z683⟩,⟨(R u62 Z1518 62),Z5199,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R u126 Z2390 126),Z5866,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3547,Z7267,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3835,(R (R Z7562 u44 44) u116 116),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u114 Z909 114),Z4662,(R u114 Z909 114),(R u114 Z909 114)⟩,⟨(R u36 Z1828 36),Z5341,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R (R Z2688 u20 20) u50 50),(R Z6852 u44 44),(R (R Z2688 u20 20) u50 50),(R (R Z2688 u20 20) u50 50)⟩⟩,⟨⟨(R u71 Z364 71),Z4056,(R Z7804 u44 44),(R u71 Z364 71)⟩,⟨(R u7 Z1132 7),Z4808,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2018 71),Z5474,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2933 57),(R Z6957 u116 116),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R Z541 u79 79),Z4270,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),Z4950,(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨Z2220,(R Z5643 u117 117),Z2220,Z2220⟩,⟨Z3355,Z7120,Z3355,Z3355⟩⟩,⟨⟨(R u7 Z720 7),(R Z4412 u93 93),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1604 u79 79) u127 127),(R Z5222 u93 93),(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨(R (R Z2452 u79 79) u127 127),Z6597,(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3594,Z7298,Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3670,(R Z7381 u116 116),(R u1 Z16 1)⟩,⟨Z798,(R Z4455 u117 117),Z798,Z798⟩,⟨(R u1 Z1672 1),Z5263,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2505 u128 128),Z6736,(R Z2505 u128 128),(R Z2505 u128 128)⟩⟩,⟨⟨Z268,Z3880,Z7634,Z268⟩,⟨(R (R u84 Z1017 84) u92 92),(R Z4716 u117 117),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨Z1927,Z5380,Z1927,Z1927⟩,⟨(R u126 Z2818 126),(R Z6878 u44 44),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z436,Z4103,(R Z7845 u44 44),Z436⟩,⟨(R u71 Z1175 71),Z4836,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2071,(R Z5518 u93 93),Z2071,Z2071⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7008,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z585,Z4304,Z585,Z585⟩,⟨(R Z1392 u92 92),(R Z4987 u117 117),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2274,Z5756,Z2274,Z2274⟩,⟨Z3452,Z7185,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3754,Z7460,(R u65 Z32 65)⟩,⟨(R u65 Z840 65),Z4547,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1743,(R Z5294 u117 117),Z1743,Z1743⟩,⟨(R (R (R u114 Z2612 114) u116 116) u122 122),(R Z6762 u116 116),(R (R (R u114 Z2612 114) u116 116) u122 122),(R (R (R u114 Z2612 114) u116 116) u122 122)⟩⟩,⟨⟨(R u7 Z314 7),Z3987,Z7672,(R u7 Z314 7)⟩,⟨(R Z1070 u93 93),Z4749,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z1961,(R Z5418 u93 93),Z1961,Z1961⟩,⟨Z2858,Z6896,Z2858,Z2858⟩⟩,⟨⟨Z478,Z4201,Z478,Z478⟩,⟨(R u84 Z1221 84),Z4886,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u121 (R u109 Z2121 109) 121),(R (R Z5568 u93 93) u117 117),(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R Z3069 u127 127),Z7048,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z654,Z4343,Z654,Z654⟩,⟨(R Z1469 u61 61),Z5039,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u109 Z2339 109),Z5809,(R u109 Z2339 109),(R u109 Z2339 109)⟩,⟨Z3505,Z7226,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3806,(R Z7510 u116 116),(R u65 Z66 65)⟩,⟨(R u84 Z891 84),Z4603,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1805,(R Z5323 u117 117),Z1805,Z1805⟩,⟨Z2658,(R Z6816 u116 116),Z2658,Z2658⟩⟩,⟨⟨(R u7 Z336 7),Z4030,Z7781,(R u7 Z336 7)⟩,⟨Z1102,Z4790,Z1102,Z1102⟩,⟨(R u7 Z1987 7),Z5455,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z2899 u64 64),Z6926,(R Z2899 u64 64),(R Z2899 u64 64)⟩⟩,⟨⟨Z497,Z4244,Z497,Z497⟩,⟨(R u121 Z1276 121),Z4934,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2183 u122 122),(R Z5613 u117 117),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7081,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z693,(R Z4380 u93 93),Z693,Z693⟩,⟨Z1554,Z5205,Z1554,Z1554⟩,⟨Z2401,Z6057,Z2401,Z2401⟩,⟨Z3564,(R Z7274 u44 44),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3858,Z7571,(R u84 Z179 84)⟩,⟨(R Z938 u20 20),Z4666,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u36 Z1837 36),Z5347,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R Z2741 u61 61),Z6857,(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨(R u71 Z368 71),Z4062,(R Z7821 u116 116),(R u71 Z368 71)⟩,⟨(R u7 Z1141 7),(R Z4813 u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2023 71),Z5479,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2940 57),Z6968,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z546,Z4275,Z546,Z546⟩,⟨Z1341,Z4957,Z1341,Z1341⟩,⟨Z2224,(R Z5648 u117 117),Z2224,Z2224⟩,⟨Z3382,Z7139,Z3382,Z3382⟩⟩,⟨⟨Z758,(R Z4416 u93 93),Z758,Z758⟩,⟨Z1609,(R Z5228 u93 93),Z1609,Z1609⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z6681 u116 116),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3609,(R Z7303 u44 44),Z3609,Z3609⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3675,(R (R Z7393 u44 44) u116 116),(R u65 Z20 65)⟩,⟨Z803,Z4461,Z803,Z803⟩,⟨(R u65 Z1695 65),Z5268,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2521 57),Z6743,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨Z291,Z3884,Z7642,Z291⟩,⟨(R (R (R u84 Z1021 84) u92 92) u116 116),Z4724,(R (R (R u84 Z1021 84) u92 92) u116 116),(R (R (R u84 Z1021 84) u92 92) u116 116)⟩,⟨Z1937,Z5387,Z1937,Z1937⟩,⟨(R u63 Z2830 63),(R Z6883 u116 116),(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨Z452,Z4111,(R (R Z7851 u44 44) u116 116),Z452⟩,⟨Z1197,(R Z4855 u117 117),Z1197,Z1197⟩,⟨(R Z2078 u100 100),(R (R Z5538 u93 93) u117 117),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7020 u116 116),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R Z595 u92 92),(R Z4315 u93 93),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R u28 Z1400 28),Z5009,(R u28 Z1400 28),(R u28 Z1400 28)⟩,⟨Z2281,Z5771,Z2281,Z2281⟩,⟨Z3458,Z7194,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3760,Z7471,(R u1 Z36 1)⟩,⟨(R u65 Z849 65),Z4570,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1756,Z5304,Z1756,Z1756⟩,⟨Z2619,Z6772,Z2619,Z2619⟩⟩,⟨⟨(R u71 Z318 71),Z3992,(R Z7701 u44 44),(R u71 Z318 71)⟩,⟨(R (R Z1075 u93 93) u117 117),Z4771,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z1966,(R Z5426 u93 93),Z1966,Z1966⟩,⟨(R (R Z2875 u117 117) u127 127),Z6900,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨Z482,Z4211,Z482,Z482⟩,⟨(R u84 Z1226 84),(R Z4899 u117 117),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u121 (R u109 Z2128 109) 121),(R Z5579 u93 93),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R (R (R Z3120 u92 92) u122 122) u128 128),Z7059,(R (R (R Z3120 u92 92) u122 122) u128 128),(R (R (R Z3120 u92 92) u122 122) u128 128)⟩⟩,⟨⟨Z669,Z4352,Z669,Z669⟩,⟨(R Z1473 u61 61),(R Z5051 u117 117),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R (R u109 Z2346 109) u125 125),(R Z5843 u117 117),(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,⟨Z3527,Z7258,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3825,Z7521,(R u65 Z70 65)⟩,⟨(R u114 Z899 114),Z4612,(R u114 Z899 114),(R u114 Z899 114)⟩,⟨(R Z1815 u100 100),(R Z5329 u93 93),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2662 u116 116),Z6828,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4036 u117 117),(R Z7789 u116 116),(R u7 Z340 7)⟩,⟨Z1118,Z4796,Z1118,Z1118⟩,⟨(R u7 Z1995 7),Z5461,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z2904 u64 64),Z6934,(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨Z517,Z4254,Z517,Z517⟩,⟨(R u28 Z1289 28),Z4939,(R u28 Z1289 28),(R u28 Z1289 28)⟩,⟨(R Z2188 u122 122),Z5620,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨Z3322,Z7100,Z3322,Z3322⟩⟩,⟨⟨(R Z703 u94 94),(R Z4388 u93 93),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u63 Z1562 63),Z5211,(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R u63 Z2411 63),Z6133,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3570,(R Z7283 u44 44),Z3570,Z3570⟩⟩⟩,⟨⟨⟨Z194,Z3862,Z7602,Z194⟩,⟨(R u84 Z945 84),(R Z4696 u117 117),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R (R u36 Z1842 36) u44 44),Z5363,(R (R u36 Z1842 36) u44 44),(R (R u36 Z1842 36) u44 44)⟩,⟨Z2772,(R Z6861 u116 116),Z2772,Z2772⟩⟩,⟨⟨Z387,(R Z4068 u93 93),(R Z7825 u116 116),Z387⟩,⟨(R u7 Z1148 7),(R Z4819 u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2038,Z5492,Z2038,Z2038⟩,⟨(R (R u57 Z2948 57) u61 61),Z6976,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u28 Z554 28),Z4280,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u28 Z1349 28),Z4963,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2233,Z5715,Z2233,Z2233⟩,⟨Z3388,Z7153,Z3388,Z3388⟩⟩,⟨⟨Z774,Z4431,Z774,Z774⟩,⟨(R u28 Z1617 28),(R Z5233 u93 93),(R u28 Z1617 28),(R u28 Z1617 28)⟩,⟨Z2481,Z6715,Z2481,Z2481⟩,⟨Z3615,Z7334,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3710,(R Z7421 u116 116),(R u65 Z24 65)⟩,⟨(R Z807 u79 79),Z4520,(R Z807 u79 79),(R Z807 u79 79)⟩,⟨(R u65 Z1703 65),Z5274,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2547 121),Z6751,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z295,Z3955,(R Z7656 u44 44),Z295⟩,⟨Z1027,(R Z4737 u93 93),Z1027,Z1027⟩,⟨(R Z1949 u46 46),Z5400,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u63 Z2836 63),Z6887,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨Z461,Z4116,Z461,Z461⟩,⟨(R Z1208 u20 20),Z4865,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R Z2082 u100 100),(R Z5546 u93 93),(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R u57 Z3033 57),(R (R Z7032 u44 44) u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z599,Z4319,Z599,Z599⟩,⟨(R u28 Z1407 28),Z5018,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R Z2290 u100 100),(R Z5783 u117 117),(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨Z3472,(R Z7200 u116 116),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3764,(R Z7481 u116 116),(R u1 Z40 1)⟩,⟨(R u65 Z856 65),Z4580,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1765,Z5310,Z1765,Z1765⟩,⟨Z2634,Z6788,Z2634,Z2634⟩⟩,⟨⟨(R u71 Z325 71),Z3998,(R (R Z7728 u44 44) u116 116),(R u71 Z325 71)⟩,⟨Z1079,Z4779,Z1079,Z1079⟩,⟨Z1973,Z5432,Z1973,Z1973⟩,⟨Z2879,Z6911,Z2879,Z2879⟩⟩,⟨⟨Z486,Z4220,Z486,Z486⟩,⟨Z1235,(R Z4923 u93 93),Z1235,Z1235⟩,⟨(R Z2160 u44 44),Z5598,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R (R u62 (R (R Z3194 u46 46) u61 61) 62) u64 64),(R Z7064 u44 44),(R (R u62 (R (R Z3194 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3194 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z677 u46 46),Z4359,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u62 Z1510 62),(R Z5194 u93 93),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u126 (R u109 Z2382 109) 126),(R Z5848 u117 117),(R u126 (R u109 Z2382 109) 126),(R u126 (R u109 Z2382 109) 126)⟩,⟨Z3534,(R Z7263 u116 116),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3829,(R Z7550 u116 116),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u114 (R u84 Z905 84) 114),Z4654,(R u114 (R u84 Z905 84) 114),(R u114 (R u84 Z905 84) 114)⟩,⟨(R u36 Z1821 36),(R Z5335 u93 93),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2671,Z6848,Z2671,Z2671⟩⟩,⟨⟨(R u7 Z344 7),Z4042,(R Z7796 u116 116),(R u7 Z344 7)⟩,⟨(R Z1126 u94 94),Z4802,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u71 Z2010 71),Z5468,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R Z2926 u116 116) u128 128),Z6941,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨Z523,(R Z4260 u93 93),Z523,Z523⟩,⟨(R u28 Z1300 28),Z4945,(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨(R Z2210 u44 44),Z5633,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3335,Z7111,Z3335,Z3335⟩⟩,⟨⟨(R u7 Z713 7),(R Z4404 u93 93),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1584,Z5217,Z1584,Z1584⟩,⟨(R u109 Z2428 109),(R Z6341 u116 116),(R u109 Z2428 109),(R u109 Z2428 109)⟩,⟨Z3585,(R Z7287 u44 44),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3868,Z7615,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z952 84),Z4701,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z1893 u45 45),(R Z5369 u117 117),(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R u62 Z2786 62),Z6866,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u65 Z415 65),Z4080,(R Z7829 u44 44),(R u65 Z415 65)⟩,⟨(R u71 Z1161 71),(R Z4824 u93 93),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u36 Z2047 36),(R Z5503 u117 117),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u121 Z2961 121),Z6981,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u28 Z563 28),Z4295,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨Z1381,(R Z4972 u93 93),Z1381,Z1381⟩,⟨Z2237,(R Z5734 u117 117),Z2237,Z2237⟩,⟨Z3424,(R Z7163 u44 44),Z3424,Z3424⟩⟩,⟨⟨Z779,Z4436,Z779,Z779⟩,⟨(R Z1630 u64 64),Z5240,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨Z2489,Z6724,Z2489,Z2489⟩,⟨Z3645,Z7340,Z3645,Z3645⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41633 ok41633)
