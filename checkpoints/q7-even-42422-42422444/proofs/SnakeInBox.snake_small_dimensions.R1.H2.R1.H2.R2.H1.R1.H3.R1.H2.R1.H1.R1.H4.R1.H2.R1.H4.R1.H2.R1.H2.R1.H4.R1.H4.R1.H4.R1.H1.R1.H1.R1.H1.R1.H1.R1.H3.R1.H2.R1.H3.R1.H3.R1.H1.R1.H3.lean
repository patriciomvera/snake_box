import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s33324 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1138794) (lf 972868784883023904) (lf 90117)) (node (lf 88859811120685952352403462) (lf 12482986042) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5033730061) (lf 1026943867457142880) (lf 5033730061) (lf 5033730061)) (node (lf 1007725) (lf 7305577260705321746440) (lf 1007725) (lf 1007725))) (node (node (lf 221195) (lf 9371720694350722990108) (lf 7231979452087373643814) (lf 221195)) (node (lf 35737416572945) (lf 837769592020877366) (lf 35737416572945) (lf 35737416572945)) (node (lf 66526963769431) (lf 1130507969470382092) (lf 66526963769431) (lf 66526963769431)) (node (lf 3211553) (lf 891813890416492552) (lf 3211553) (lf 3211553))) (node (node (lf 7748434236364146507923) (lf 14227767336) (lf 7969885257028256448574) (lf 7748434236364146507923)) (node (lf 9224227824150620029098) (lf 1116994970223034426) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15369789635) (lf 16845832224) (lf 15369789635) (lf 15369789635)) (node (lf 3424599) (lf 828755799320117260) (lf 3424599) (lf 3424599))) (node (node (lf 8117414155484147122316) (lf 125355869110316) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 14161600707) (lf 8486511190180933402696) (lf 14161600707) (lf 14161600707)) (node (lf 1007735) (lf 16442572848) (lf 1007735) (lf 1007735)) (node (lf 3539327) (lf 999881586956828694) (lf 3539327) (lf 3539327)))) (node (node (node (lf 1204359) (lf 900825487650652224) (lf 108859033698336) (lf 1204359)) (node (lf 58827831894059) (lf 116561655005256) (lf 58827831894059) (lf 58827831894059)) (node (lf 14966972615) (lf 137998776573974) (lf 14966972615) (lf 14966972615)) (node (lf 14093884496544365527102) (lf 7231817306008113594376) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 774704907479523466) (lf 8412535038512355262492) (lf 891813892698193962) (lf 774704907479523466)) (node (lf 34638307680295) (lf 9150485880549023481910) (lf 34638307680295) (lf 34638307680295)) (node (lf 1117015867454554312) (lf 138001058529300) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3195179) (lf 7969885227341442498568) (lf 3195179) (lf 3195179))) (node (node (lf 84023517546408279781031942) (lf 102260353220648) (lf 999907976310145094) (lf 84023517546408279781031942)) (node (lf 69823350956087) (lf 8265042170506912530496) (lf 69823350956087) (lf 69823350956087)) (node (lf 61029808365607) (lf 134702523777060) (lf 61029808365607) (lf 61029808365607)) (node (lf 3514795) (lf 7969885229540465754124) (lf 3514795) (lf 3514795))) (node (node (lf 12819095703) (lf 864785693569187884) (lf 12819095703) (lf 12819095703)) (node (lf 8412670170696942895236) (lf 1008922871206723668) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 2023635) (lf 1130525565012131902) (lf 2023635) (lf 2023635)) (node (lf 94560953106439) (lf 999881586956959766) (lf 94560953106439) (lf 94560953106439)))) (node (node (node (lf 2483134469) (lf 125353386082390) (lf 855785095276511268) (lf 2483134469)) (node (lf 59926672416811) (lf 139652204838996) (lf 59926672416811) (lf 59926672416811)) (node (lf 116562394103954) (lf 137997836353544) (lf 116562394103954) (lf 116562394103954)) (node (lf 3547567) (lf 6272631650169745866760) (lf 3547567) (lf 3547567))) (node (node (lf 1433739) (lf 9150485866255372320796) (lf 972881979022753840) (lf 1433739)) (node (lf 135802102669479) (lf 1144014369366687798) (lf 135802102669479) (lf 135802102669479)) (node (lf 69825498701911) (lf 138001058545686) (lf 69825498701911) (lf 69825498701911)) (node (lf 3522875) (lf 7231790286609372577804) (lf 3522875) (lf 3522875))) (node (node (lf 118757323341960) (lf 1026937269984591912) (lf 118757323341960) (lf 118757323341960)) (node (lf 140200551866543) (lf 1116998268757950528) (lf 140200551866543) (lf 140200551866543)) (node (lf 16711999689) (lf 1103489671985922086) (lf 16711999689) (lf 16711999689)) (node (lf 3162479) (lf 882786895388737556) (lf 3162479) (lf 3162479))) (node (node (lf 3422904355) (lf 1026915279752085548) (lf 3422904355) (lf 3422904355)) (node (lf 1035941177349128326) (lf 126450683035734) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 8523817079) (lf 1130522267282505802) (lf 8523817079) (lf 8523817079)) (node (lf 136347495235595) (lf 747682203089240090) (lf 136347495235595) (lf 136347495235595)))) (node (node (node (lf 73735) (lf 1144050653854679160) (lf 972867686848200740) (lf 73735)) (node (lf 3288719399) (lf 15033253984) (lf 3288719399) (lf 3288719399)) (node (lf 9003002017000365523092) (lf 1130522262853320712) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3260687) (lf 8191102041038283653128) (lf 3260687) (lf 3260687))) (node (node (lf 9731940489) (lf 1144000075715657756) (lf 909834889216999492) (lf 9731940489)) (node (lf 16711622839) (lf 8265006138411358617658) (lf 16711622839) (lf 16711622839)) (node (lf 1843297) (lf 138001058578458) (lf 1843297) (lf 1843297)) (node (lf 3342663) (lf 7305604284502109274124) (lf 3342663) (lf 3342663))) (node (node (lf 837756402512576650) (lf 1026943867054456872) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 106115624304824) (lf 8486457146985404858440) (lf 106115624304824) (lf 106115624304824)) (node (lf 893035) (lf 1130512369530224682) (lf 893035) (lf 893035)) (node (lf 3506553) (lf 8191237155624174780436) (lf 3506553) (lf 3506553))) (node (node (lf 10773348921001831055364) (lf 102266795671606) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 14564270277) (lf 1144050653250650198) (lf 14564270277) (lf 14564270277)) (node (lf 1144050661371723958) (lf 6124949611188743929864) (lf 1144050661371723958) (lf 1144050661371723958)) (node (lf 12886007872) (lf 891813891624452122) (lf 12886007872) (lf 12886007872))))) (node (node (node (node (lf 155659) (lf 17046757502) (lf 118753161773088) (lf 155659)) (node (lf 1035927981061849222) (lf 136351925076026) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1695823) (lf 9371981940512506298464) (lf 1695823) (lf 1695823)) (node (lf 2007261) (lf 5682272789415183171592) (lf 2007261) (lf 2007261))) (node (node (lf 1269899) (lf 116558702215196) (lf 8191237165519779430438) (lf 1269899)) (node (lf 11215908654132681310224) (lf 8486340043499488362550) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 66526426865737) (lf 972854493581082636) (lf 66526426865737) (lf 66526426865737)) (node (lf 3195173) (lf 101164197462024) (lf 3195173) (lf 3195173))) (node (node (lf 10537312403) (lf 15301640232) (lf 8191327250706466537534) (lf 10537312403)) (node (lf 9224227823600260169882) (lf 1116994970223067194) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1876069) (lf 134703462531104) (lf 1876069) (lf 1876069)) (node (lf 3359067) (lf 101164465389580) (lf 3359067) (lf 3359067))) (node (node (lf 2214846487) (lf 139649520484396) (lf 2214846487) (lf 2214846487)) (node (lf 8338874188302428700867) (lf 1026930673317609544) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1007715) (lf 107764488560708) (lf 1007715) (lf 1007715)) (node (lf 116557292929035) (lf 7969732112650693017622) (lf 116557292929035) (lf 116557292929035)))) (node (node (node (lf 1335435) (lf 1116998269764829248) (lf 828753601907441700) (lf 1335435)) (node (lf 90068884532267570048622602) (lf 125357748158536) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1843401) (lf 16845283376) (lf 1843401) (lf 1843401)) (node (lf 1148555360443547838) (lf 738665108095631368) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 647185) (lf 837755299711893532) (lf 7305793452179133595690) (lf 647185)) (node (lf 65425170161687) (lf 8412670160794827784246) (lf 65425170161687) (lf 65425170161687)) (node (lf 50033349713947) (lf 1130514567077117972) (lf 50033349713947) (lf 50033349713947)) (node (lf 3457325) (lf 909801898902110216) (lf 3457325) (lf 3457325))) (node (node (lf 819742003734659206) (lf 1144016568389681192) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 69823216705591) (lf 954868679890862144) (lf 69823216705591) (lf 69823216705591)) (node (lf 13208400242012121219110) (lf 1103489671851704356) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3424613) (lf 7305586274501646270484) (lf 3424613) (lf 3424613))) (node (node (lf 35736342749213) (lf 9150485875051465343020) (lf 35736342749213) (lf 35736342749213)) (node (lf 47833655337027) (lf 8412724220483030745172) (lf 47833655337027) (lf 47833655337027)) (node (lf 2056371) (lf 1130514570298343492) (lf 2056371) (lf 2056371)) (node (lf 1105960) (lf 972878684648833046) (lf 1105960) (lf 1105960)))) (node (node (node (lf 9463472261) (lf 9329000534) (lf 972878685588357156) (lf 9463472261)) (node (lf 59926672416805) (lf 15435874390) (lf 59926672416805) (lf 59926672416805)) (node (lf 12544308436063486623764) (lf 1130496974085505032) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3227913) (lf 7305649318299359805448) (lf 3227913) (lf 3227913))) (node (node (lf 1695879) (lf 9150539909450900865052) (lf 909835981346619440) (lf 1695879)) (node (lf 100617327796375) (lf 8486529194683838267446) (lf 100617327796375) (lf 100617327796375)) (node (lf 69825364451359) (lf 1130512368188047382) (lf 69825364451359) (lf 69825364451359)) (node (lf 3309887) (lf 8191020978444014092300) (lf 3309887) (lf 3309887))) (node (node (lf 1269787) (lf 1144030862041055272) (lf 1269787) (lf 1269787)) (node (lf 7084410014100092207262) (lf 8486529200181396406336) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 136354878750920) (lf 1130514568285077542) (lf 136354878750920) (lf 136354878750920)) (node (lf 3482023) (lf 828753600833699860) (lf 3482023) (lf 3482023))) (node (node (lf 12013838499) (lf 8412724198492798189612) (lf 12013838499) (lf 12013838499)) (node (lf 48933166964745) (lf 1026943867054456918) (lf 48933166964745) (lf 48933166964745)) (node (lf 8523800679) (lf 134703731294282) (lf 8523800679) (lf 8523800679)) (node (lf 94567060389932) (lf 891797393312579610) (lf 94567060389932) (lf 94567060389932)))) (node (node (node (lf 1122439) (lf 954848888546983964) (lf 7969759143044550311974) (lf 1122439)) (node (lf 4228243499) (lf 15301689444) (lf 4228243499) (lf 4228243499)) (node (lf 48934106488855) (lf 137997836992520) (lf 48934106488855) (lf 48934106488855)) (node (lf 3227925) (lf 7305676339897124077576) (lf 3227925) (lf 3227925))) (node (node (lf 1543675923) (lf 900814488306286632) (lf 909835988728627270) (lf 1543675923)) (node (lf 34638576115755) (lf 9371810782835944980538) (lf 34638576115755) (lf 34638576115755)) (node (lf 193520556818464) (lf 1130514567479771162) (lf 193520556818464) (lf 193520556818464)) (node (lf 3162443) (lf 101164465258508) (lf 3162443) (lf 3162443))) (node (node (lf 15944730714125) (lf 1144040757645852712) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953551032) (lf 109957203279944) (lf 12953551032) (lf 12953551032)) (node (lf 892973) (lf 138000118693930) (lf 892973) (lf 892973)) (node (lf 3391869) (lf 693636808134836246) (lf 3391869) (lf 3391869))) (node (node (lf 125355869642914) (lf 12214517814) (lf 125355869642914) (lf 125355869642914)) (node (lf 1777865) (lf 1117015860944044122) (lf 1777865) (lf 1777865)) (node (lf 1693419988264583256) (lf 7231754255613330292744) (lf 1693419988264583256) (lf 1693419988264583256)) (node (lf 14228217940) (lf 7969876230037792391194) (lf 14228217940) (lf 14228217940))))) (node (node (node (node (lf 548883) (lf 100064886997046) (lf 891817184522125344) (lf 548883)) (node (lf 22542605918217) (lf 12885606464) (lf 22542605918217) (lf 22542605918217)) (node (lf 6375989319) (lf 9371981942711529554020) (lf 6375989319) (lf 6375989319)) (node (lf 2089087) (lf 675614714117668872) (lf 2089087) (lf 2089087))) (node (node (lf 24740957921293) (lf 126454307012636) (lf 891803993067012134) (lf 24740957921293)) (node (lf 3691405331) (lf 864791189785149494) (lf 3691405331) (lf 3691405331)) (node (lf 136904298930389) (lf 1130488178797658132) (lf 136904298930389) (lf 136904298930389)) (node (lf 3260711) (lf 7969849198544423469064) (lf 3260711) (lf 3260711))) (node (node (lf 14295474325) (lf 17046683688) (lf 891820485741428804) (lf 14295474325)) (node (lf 12953559213) (lf 9150593969139103825978) (lf 12953559213) (lf 12953559213)) (node (lf 107598678076771388835266596) (lf 138003205521440) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3490139) (lf 855785093665898508) (lf 3490139) (lf 3490139))) (node (node (lf 4228112411) (lf 837764094731173932) (lf 4228112411) (lf 4228112411)) (node (lf 55531042054213) (lf 1117002666804592712) (lf 55531042054213) (lf 55531042054213)) (node (lf 679987) (lf 134705074077790) (lf 679987) (lf 679987)) (node (lf 819740903416971292) (lf 7231871356900223533078) (lf 819740903416971292) (lf 819740903416971292)))) (node (node (node (lf 1597603) (lf 109960223178824) (lf 8191102056431446442020) (lf 1597603)) (node (lf 6862972516324592599178) (lf 139651399532616) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 123159128375440) (lf 16845283438) (lf 123159128375440) (lf 123159128375440)) (node (lf 3195139) (lf 101164196823048) (lf 3195139) (lf 3195139))) (node (node (lf 647215) (lf 864776896133988380) (lf 104465953177648) (lf 647215)) (node (lf 11437512784544503480342) (lf 100061598629942) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 12765696388194831515674) (lf 137998642298900) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3260721) (lf 5682263784414951669772) (lf 3260721) (lf 3260721))) (node (node (lf 12416376969) (lf 954873077803057192) (lf 12416376969) (lf 12416376969)) (node (lf 106115691405495) (lf 9371900858127027437632) (lf 106115691405495) (lf 106115691405495)) (node (lf 16577781959) (lf 1130525563267301412) (lf 16577781959) (lf 16577781959)) (node (lf 3359079) (lf 7010456383720266088468) (lf 3359079) (lf 3359079))) (node (node (lf 10625756950164884652048) (lf 8486457131592242069548) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 56630687883331) (lf 1026937270387376212) (lf 56630687883331) (lf 56630687883331)) (node (lf 9224480056518695862450) (lf 134703328641092) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 109960223064104) (lf 8191210135125922136086) (lf 109960223064104) (lf 109960223064104)))) (node (node (node (lf 10000375941) (lf 9329000538) (lf 7969849213937586257956) (lf 10000375941)) (node (lf 103915460010125) (lf 15033172058) (lf 103915460010125) (lf 103915460010125)) (node (lf 121510330785941) (lf 138001058430984) (lf 121510330785941) (lf 121510330785941)) (node (lf 3178765) (lf 738665113061720072) (lf 3178765) (lf 3178765))) (node (node (lf 7600842271574581133446) (lf 1144000075715493916) (lf 972888576092618800) (lf 7600842271574581133446)) (node (lf 7010591510958326464662) (lf 9150620988537844842550) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 140202833862863) (lf 1103503964563554326) (lf 140202833862863) (lf 140202833862863)) (node (lf 3440961) (lf 7969669056758351577100) (lf 3440961) (lf 3440961))) (node (node (lf 85232590831888008332066826) (lf 126450683002920) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 9371810785588483047582) (lf 9371981922920320254016) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 61030076801099) (lf 1130525563401519142) (lf 61030076801099) (lf 61030076801099)) (node (lf 3473779) (lf 891794094777827348) (lf 3473779) (lf 3473779))) (node (node (lf 15235080355) (lf 1026915280154820652) (lf 15235080355) (lf 15235080355)) (node (lf 1477229061188665352) (lf 1035953265466703958) (lf 1477229061188665352) (lf 1477229061188665352)) (node (lf 7986798647) (lf 138003205701720) (lf 7986798647) (lf 7986798647)) (node (lf 1116987274648551468) (lf 828752501724708890) (lf 1116987274648551468) (lf 1116987274648551468)))) (node (node (node (lf 1122313) (lf 1035913683047612444) (lf 972868784883105830) (lf 1122313)) (node (lf 7449600047) (lf 136354877866086) (lf 7449600047) (lf 7449600047)) (node (lf 52232641372183) (lf 1130488178260787212) (lf 52232641372183) (lf 52232641372183)) (node (lf 3277079) (lf 855758700152225800) (lf 3277079) (lf 3277079))) (node (node (lf 10403094675) (lf 1026915279751708712) (lf 972888582535184458) (lf 10403094675)) (node (lf 11585104751532957909034) (lf 8412616119798322495546) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 15101305049) (lf 134701180551200) (lf 15101305049) (lf 15101305049)) (node (lf 3490125) (lf 972854491231813644) (lf 3490125) (lf 3490125))) (node (node (lf 121506572230805) (lf 100067101294636) (lf 121506572230805) (lf 121506572230805)) (node (lf 5033746499) (lf 109958277021768) (lf 5033746499) (lf 5033746499)) (node (lf 69826438324303) (lf 134703328297008) (lf 69826438324303) (lf 69826438324303)) (node (lf 3506557) (lf 8191048005539336503318) (lf 3506557) (lf 3506557))) (node (node (lf 1368103) (lf 126456051843126) (lf 1368103) (lf 1368103)) (node (lf 1663051) (lf 1144039658134208602) (lf 1663051) (lf 1663051)) (node (lf 1121531563521802424) (lf 630578722004631560) (lf 1121531563521802424) (lf 1121531563521802424)) (node (lf 1138778) (lf 90163174998048) (lf 1138778) (lf 1138778))))) (node (node (node (node (lf 1138821) (lf 1026922978950807610) (lf 107759522054176) (lf 1138821)) (node (lf 1333088032240467976) (lf 126456722931776) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 1695943) (lf 1117019159479009382) (lf 1695943) (lf 1695943)) (node (lf 69826438225983) (lf 8191029983444245594120) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 95118293049477) (lf 6863008536317934354460) (lf 101166478655530) (lf 95118293049477)) (node (lf 12550824099) (lf 8486367065097252634678) (lf 12550824099) (lf 12550824099)) (node (lf 16711885013) (lf 1130494775867523092) (lf 16711885013) (lf 16711885013)) (node (lf 3424553) (lf 7969876220142187741192) (lf 3424553) (lf 3424553))) (node (node (lf 47832446984211) (lf 1144014369366392872) (lf 8191264204709729747014) (lf 47832446984211)) (node (lf 1564735) (lf 9371981919621785370682) (lf 1564735) (lf 1564735)) (node (lf 15369543845) (lf 1130494776941264932) (lf 15369543845) (lf 15369543845)) (node (lf 3375457) (lf 7231979437793722482700) (lf 3375457) (lf 3375457))) (node (node (lf 6375858207) (lf 9371783753541599313964) (lf 6375858207) (lf 6375858207)) (node (lf 125908377182341) (lf 1026937269984608340) (lf 125908377182341) (lf 125908377182341)) (node (lf 2007267) (lf 1130512370872401982) (lf 2007267) (lf 2007267)) (node (lf 85771235967004) (lf 828755799991205910) (lf 85771235967004) (lf 85771235967004)))) (node (node (node (lf 1409359877) (lf 1026937272333533268) (lf 101166076002340) (lf 1409359877)) (node (lf 837765199679471754) (lf 125358553464916) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 6107619411) (lf 1103464381204840456) (lf 6107619411) (lf 6107619411)) (node (lf 3285391) (lf 909801896485847048) (lf 3285391) (lf 3285391))) (node (node (lf 1302673) (lf 864776897476165660) (lf 118759604551728) (lf 1302673)) (node (lf 105015777091751) (lf 1116992771199778870) (lf 105015777091751) (lf 105015777091751)) (node (lf 123160135106716) (lf 1130493676490096662) (lf 123160135106716) (lf 123160135106716)) (node (lf 3522871) (lf 6272559594774731063308) (lf 3522871) (lf 3522871))) (node (node (lf 14563844233) (lf 109958276907048) (lf 14563844233) (lf 14563844233)) (node (lf 140200686117047) (lf 1116998268757917760) (lf 140200686117047) (lf 140200686117047)) (node (lf 1892581) (lf 137999849750566) (lf 1892581) (lf 1892581)) (node (lf 3359083) (lf 738671705165398036) (lf 3359083) (lf 3359083))) (node (node (lf 1335331) (lf 1008900880974135340) (lf 1335331) (lf 1335331)) (node (lf 927851487757353094) (lf 1117009263874359380) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 2040053) (lf 1103503967784779846) (lf 2040053) (lf 2040053)) (node (lf 126450682626059) (lf 7969885235038023893014) (lf 126450682626059) (lf 126450682626059)))) (node (node (node (lf 13221666949) (lf 1117015861950873696) (lf 7969885242734605287460) (lf 13221666949)) (node (lf 846771849111306380) (lf 16643981402) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 121510330671253) (lf 1103490769484300296) (lf 121510330671253) (lf 121510330671253)) (node (lf 3293453) (lf 7231871349203642138632) (lf 3293453) (lf 3293453))) (node (node (lf 3288473613) (lf 9150593952646429409308) (lf 972881985465417790) (lf 3288473613)) (node (lf 9076653869361651826838) (lf 7379562422871689527354) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 139653010940062) (lf 1130493676758532122) (lf 139653010940062) (lf 139653010940062)) (node (lf 3162439) (lf 693631311650439180) (lf 3162439) (lf 3162439))) (node (node (lf 6862900449933387776138) (lf 126450683035688) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 175926223028272) (lf 954873077937373256) (lf 175926223028272) (lf 175926223028272)) (node (lf 109412288176133265261609034) (lf 138000118186026) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3408249) (lf 101165002768404) (lf 3408249) (lf 3408249))) (node (node (lf 1351717) (lf 9371981911925203976236) (lf 1351717) (lf 1351717)) (node (lf 1646791) (lf 1117019159478976598) (lf 1646791) (lf 1646791)) (node (lf 16712130743) (lf 5534653800828964536328) (lf 16712130743) (lf 16712130743)) (node (lf 12214919222) (lf 765696602269892634) (lf 12214919222) (lf 12214919222)))) (node (node (node (lf 9740205152083120300038) (lf 774704903854850076) (lf 909828290939273254) (lf 9740205152083120300038)) (node (lf 104465350082726) (lf 139654620758136) (lf 104465350082726) (lf 104465350082726)) (node (lf 53332287348821) (lf 1130494775330652172) (lf 53332287348821) (lf 53332287348821)) (node (lf 3195163) (lf 972852292208689160) (lf 3195163) (lf 3195163))) (node (node (lf 12013723795) (lf 1144008871808172072) (lf 7305793463174249873470) (lf 12013723795)) (node (lf 103916399583387) (lf 954865381355978810) (lf 103916399583387) (lf 103916399583387)) (node (lf 7181492323) (lf 138000118136864) (lf 7181492323) (lf 7181492323)) (node (lf 3473749) (lf 7010510422517748121612) (lf 3473749) (lf 3473749))) (node (node (lf 846763051944411276) (lf 116559775957036) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 13624713411) (lf 109958277054536) (lf 13624713411) (lf 13624713411)) (node (lf 13503584176538449985582) (lf 134704670638128) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3408255) (lf 855766396733489174) (lf 3408255) (lf 3408255))) (node (node (lf 56628540137507) (lf 105565599039546) (lf 56628540137507) (lf 56628540137507)) (node (lf 113263322349706) (lf 136347495776346) (lf 113263322349706) (lf 113263322349706)) (node (lf 1007707) (lf 6051198663690790535176) (lf 1007707) (lf 1007707)) (node (lf 15435874311) (lf 101166210138144) (lf 15435874311) (lf 15435874311)))))) (node (node (node (node (node (lf 155653) (lf 16644104312) (lf 891806189405683744) (lf 155653)) (node (lf 127005338427555) (lf 123157785346106) (lf 127005338427555) (lf 127005338427555)) (node (lf 182526178574404) (lf 9150612004428334268512) (lf 182526178574404) (lf 182526178574404)) (node (lf 208915397509228) (lf 7969660047360073564168) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 352267) (lf 100066027552796) (lf 7969849215037097885734) (lf 352267)) (node (lf 91880723694654925561987088) (lf 837769592289312822) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 66526426882121) (lf 1103490769752735756) (lf 66526426882121) (lf 66526426882121)) (node (lf 3244321) (lf 909828288926007304) (lf 3244321) (lf 3244321))) (node (node (lf 1220629) (lf 704552) (lf 8191246185913173721150) (lf 1220629)) (node (lf 9224227824150620029082) (lf 1144016568389910586) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15369789603) (lf 138001460477984) (lf 15369789603) (lf 15369789603)) (node (lf 3490135) (lf 7305676342096147333132) (lf 3490135) (lf 3490135))) (node (node (lf 990895282651824268) (lf 126455380754476) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 15235342531) (lf 9150593976835685220424) (lf 15235342531) (lf 15235342531)) (node (lf 974947) (lf 16845226032) (lf 974947) (lf 974947)) (node (lf 9060024331) (lf 6125057705276382412822) (lf 9060024331) (lf 9060024331)))) (node (node (node (lf 1335431) (lf 1035933476472012864) (lf 999917870841004064) (lf 1335431)) (node (lf 58827831861283) (lf 13422477384) (lf 58827831861283) (lf 58827831861283)) (node (lf 15101190345) (lf 16845283360) (lf 15101190345) (lf 15101190345)) (node (lf 140204310257855) (lf 7305604282303086018568) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 774704907278172292) (lf 9371765730346996776988) (lf 909828291207708714) (lf 774704907278172292)) (node (lf 34638307680279) (lf 9371846809433940754486) (lf 34638307680279) (lf 34638307680279)) (node (lf 52232909905995) (lf 1130507970007253012) (lf 52232909905995) (lf 52232909905995)) (node (lf 3244331) (lf 8191246156226359771144) (lf 3244331) (lf 3244331))) (node (node (lf 12282159251) (lf 102260621656104) (lf 8191327257303536304202) (lf 12282159251)) (node (lf 69823350956063) (lf 8412616123096857378880) (lf 69823350956063) (lf 69823350956063)) (node (lf 65428391780391) (lf 101166076616740) (lf 65428391780391) (lf 65428391780391)) (node (lf 3539297) (lf 8191264172823892541452) (lf 3539297) (lf 3539297))) (node (node (lf 14966579351) (lf 9371810775139363586092) (lf 14966579351) (lf 14966579351)) (node (lf 1026937276495052932) (lf 1026937269984641108) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 2023603) (lf 138001460871230) (lf 2023603) (lf 2023603)) (node (lf 94567060045864) (lf 855785094336987158) (lf 94567060045864) (lf 94567060045864)))) (node (node (node (lf 4630618117) (lf 126452897726550) (lf 882806693040783396) (lf 4630618117)) (node (lf 24741897609229) (lf 737366) (lf 24741897609229) (lf 24741897609229)) (node (lf 1744981) (lf 1130493675550572552) (lf 1744981) (lf 1744981)) (node (lf 3383707) (lf 738665108900970504) (lf 3383707) (lf 3383707))) (node (node (lf 1695883) (lf 954848888681562140) (lf 891820483057057840) (lf 1695883)) (node (lf 135802102669463) (lf 8412724203990356328502) (lf 135802102669463) (lf 135802102669463)) (node (lf 69825498701855) (lf 1130507970141470742) (lf 69825498701855) (lf 69825498701855)) (node (lf 3162431) (lf 7305577262904345001996) (lf 3162431) (lf 3162431))) (node (node (lf 118759605059732) (lf 1035944469373550632) (lf 118759605059732) (lf 118759605059732)) (node (lf 140200551866527) (lf 1144019866924826688) (lf 140200551866527) (lf 140200551866527)) (node (lf 2040037) (lf 1130511269750145062) (lf 2040037) (lf 2040037)) (node (lf 3285391) (lf 891794094777696276) (lf 3285391) (lf 3285391))) (node (node (lf 6644129827) (lf 1035922479141044268) (lf 6644129827) (lf 6644129827)) (node (lf 1646665) (lf 7114276950) (lf 1646665) (lf 1646665)) (node (lf 8121147495) (lf 999910175803162698) (lf 8121147495) (lf 8121147495)) (node (lf 11543863340) (lf 101165404782618) (lf 11543863340) (lf 11543863340)))) (node (node (node (lf 188423) (lf 774704900767809564) (lf 828755801064947750) (lf 188423)) (node (lf 4228259887) (lf 136354475212896) (lf 4228259887) (lf 4228259887)) (node (lf 9003002018649834291348) (lf 1103503963624030216) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3293455) (lf 747672312316477448) (lf 3293455) (lf 3293455))) (node (node (lf 1187981) (lf 9372062967922403770396) (lf 972885284000301124) (lf 1187981)) (node (lf 16711688377) (lf 8412580091001303466042) (lf 16711688377) (lf 16711688377)) (node (lf 53332690018337) (lf 1130507970409906202) (lf 53332690018337) (lf 53332690018337)) (node (lf 3408201) (lf 7969687071156861091852) (lf 3408201) (lf 3408201))) (node (node (lf 1286173) (lf 1035951066443415592) (lf 1286173) (lf 1286173)) (node (lf 106115624304824) (lf 954873079279550536) (lf 106115624304824) (lf 106115624304824)) (node (lf 7315742765) (lf 1130514568553513002) (lf 7315742765) (lf 7315742765)) (node (lf 3187075) (lf 7969885233938512265236) (lf 3187075) (lf 3187075))) (node (node (lf 125905692565667) (lf 105565330604086) (lf 125905692565667) (lf 125905692565667)) (node (lf 1646789) (lf 1026943867054456922) (lf 1646789) (lf 1646789)) (node (lf 2039929) (lf 6272523563778688778248) (lf 2039929) (lf 2039929)) (node (lf 13422878792) (lf 999900282681540634) (lf 13422878792) (lf 13422878792))))) (node (node (node (node (lf 286731) (lf 837769595577647158) (lf 104465953177632) (lf 286731)) (node (lf 1035927981531652230) (lf 139650460008506) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 5302214727) (lf 1117015860944126048) (lf 5302214727) (lf 5302214727)) (node (lf 2007229) (lf 675614713043927048) (lf 2007229) (lf 2007229))) (node (node (lf 1400971) (lf 10469687324) (lf 7453376409769309945894) (lf 1400971)) (node (lf 1466419) (lf 837769593363054646) (lf 1466419) (lf 1466419)) (node (lf 66526963769417) (lf 1130525561656688652) (lf 66526963769417) (lf 66526963769417)) (node (lf 3162407) (lf 7231979435594699227144) (lf 3162407) (lf 3162407))) (node (node (lf 14295408787) (lf 15435874344) (lf 7453376426261984362564) (lf 14295408787)) (node (lf 12953559227) (lf 1144016568389943354) (lf 12953559227) (lf 12953559227)) (node (lf 13134604257418382426180) (lf 138001997414432) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3391835) (lf 882782497342357516) (lf 3391835) (lf 3391835))) (node (node (lf 4228128799) (lf 819749695953223724) (lf 4228128799) (lf 4228128799)) (node (lf 1613893) (lf 9150611991234194735176) (lf 1613893) (lf 1613893)) (node (lf 1007699) (lf 134703463465030) (lf 1007699) (lf 1007699)) (node (lf 85770966990876) (lf 8191093041535610290198) (lf 85770966990876) (lf 85770966990876)))) (node (node (node (lf 1597579) (lf 1144019867529101376) (lf 7231871364596804927524) (lf 1597579)) (node (lf 90068884532267569981440010) (lf 126457259802696) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 15101141137) (lf 138001460928574) (lf 15101141137) (lf 15101141137)) (node (lf 140204511576254) (lf 747672307484590088) (lf 140204511576254) (lf 140204511576254))) (node (node (lf 253963) (lf 9371783744745506291740) (lf 7969876238833885413418) (lf 253963)) (node (lf 11437260579116744491030) (lf 8486457137089800208438) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 12765696389844703002698) (lf 1103500665894404116) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3178801) (lf 8191327221019652587528) (lf 3178801) (lf 3178801))) (node (node (lf 10134659209) (lf 105559156588584) (lf 10134659209) (lf 10134659209)) (node (lf 96111964126363120197550110) (lf 954868680159297600) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 13208400238163494748198) (lf 1103490771363348516) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3457381) (lf 6051225691885624573972) (lf 3457381) (lf 3457381))) (node (node (lf 53328528777233) (lf 9371846803936382615596) (lf 53328528777233) (lf 53328528777233)) (node (lf 47834058006599) (lf 9150593983432754987092) (lf 47834058006599) (lf 47834058006599)) (node (lf 1859795) (lf 1103500669115629636) (lf 1859795) (lf 1859795)) (node (lf 100059182333963) (lf 101165136986134) (lf 100059182333963) (lf 100059182333963)))) (node (node (node (lf 10000343173) (lf 136348502523990) (lf 999900283352629284) (lf 10000343173)) (node (lf 11068532859376786243596) (lf 868438) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 12544308434414017740820) (lf 134699301601288) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3260681) (lf 7453223270889304653832) (lf 3260681) (lf 3260681))) (node (node (lf 1433759) (lf 85767947468828) (lf 972886377069330480) (lf 1433759)) (node (lf 105015642742935) (lf 1026920777712959542) (lf 105015642742935) (lf 105015642742935)) (node (lf 105785658228184424664121374) (lf 1130514567211335702) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3350935) (lf 666609718046916620) (lf 3350935) (lf 3350935))) (node (node (lf 50031738724379) (lf 6040502312) (lf 50031738724379) (lf 50031738724379)) (node (lf 9371810785588751548590) (lf 1026926275271098432) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 61030211084363) (lf 1103500667102363686) (lf 61030211084363) (lf 61030211084363)) (node (lf 3359091) (lf 7231871355800711905300) (lf 3359091) (lf 3359091))) (node (node (lf 15235063971) (lf 1008900881645305900) (lf 15235063971) (lf 15235063971)) (node (lf 48933166948361) (lf 123152416637014) (lf 48933166948361) (lf 48933166948361)) (node (lf 8523800663) (lf 138002266177610) (lf 8523800663) (lf 8523800663)) (node (lf 94567328858156) (lf 972862187813208090) (lf 94567328858156) (lf 94567328858156)))) (node (node (node (lf 1237127) (lf 85767678656540) (lf 101166210220070) (lf 1237127)) (node (lf 7449468971) (lf 136354743648356) (lf 7449468971) (lf 7449468971)) (node (lf 52232641470535) (lf 1103463281961631756) (lf 52232641470535) (lf 52232641470535)) (node (lf 3162391) (lf 7453250292487068925960) (lf 3162391) (lf 3162391))) (node (node (lf 1812111379) (lf 954857684640038952) (lf 972886383511928902) (lf 1812111379)) (node (lf 34638576115739) (lf 7822320309438543102010) (lf 34638576115739) (lf 34638576115739)) (node (lf 193520556769312) (lf 1130522264061280282) (lf 193520556769312) (lf 193520556769312)) (node (lf 3195211) (lf 855760899175350284) (lf 3195211) (lf 3195211))) (node (node (lf 18143888187405) (lf 136347495776296) (lf 18143888187405) (lf 18143888187405)) (node (lf 1597507) (lf 1008916274136924232) (lf 1597507) (lf 1597507)) (node (lf 69826438324327) (lf 16443179056) (lf 69826438324327) (lf 69826438324327)) (node (lf 3416479) (lf 828747003898052630) (lf 3416479) (lf 3416479))) (node (node (lf 1026915284114751620) (lf 12214550582) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14564270217) (lf 1144037459110920282) (lf 14564270217) (lf 14564270217)) (node (lf 206716307144792) (lf 7305541231908302716936) (lf 206716307144792) (lf 206716307144792)) (node (lf 1106006) (lf 7969885237237047148570) (lf 1106006) (lf 1106006))))) (node (node (node (node (lf 548899) (lf 100064887128118) (lf 972881979022753824) (lf 548899)) (node (lf 26940786663433) (lf 12885639232) (lf 26940786663433) (lf 26940786663433)) (node (lf 7449731143) (lf 1117018059967381604) (lf 7449731143) (lf 7449731143)) (node (lf 69826975227999) (lf 828744803935240200) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 3020136461) (lf 10469851164) (lf 7969903258232626429990) (lf 3020136461)) (node (lf 12550856883) (lf 864791190053584950) (lf 12550856883) (lf 12550856883)) (node (lf 15101272277) (lf 137998641659924) (lf 15101272277) (lf 15101272277)) (node (lf 3309863) (lf 8191210127429340741640) (lf 3309863) (lf 3309863))) (node (node (lf 14295408773) (lf 837769590141796392) (lf 8191327254005001420868) (lf 14295408773)) (node (lf 12953559197) (lf 9371954898024021098554) (lf 12953559197) (lf 12953559197)) (node (lf 13134604257418382180388) (lf 134705073340448) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3277151) (lf 882806691430170636) (lf 3277151) (lf 3277151))) (node (node (lf 6375596059) (lf 8264979109117012951084) (lf 6375596059) (lf 6375596059)) (node (lf 6778691653) (lf 9372062992111659581512) (lf 6778691653) (lf 6778691653)) (node (lf 111830139851395718072385586) (lf 138003608961118) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 954848891969896476) (lf 7305658333195195957270) (lf 954848891969896476) (lf 954848891969896476)))) (node (node (node (lf 7158066364012550996100) (lf 1026930675263766600) (lf 828755800930730020) (lf 7158066364012550996100)) (node (lf 783720904639398026) (lf 14227783764) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1728595) (lf 1130480481410842632) (lf 1728595) (lf 1728595)) (node (lf 3219847) (lf 855758700152094728) (lf 3219847) (lf 3219847))) (node (node (lf 81605370723245044590002182) (lf 864776896402423836) (lf 107764488110128) (lf 81605370723245044590002182)) (node (lf 105015777091763) (lf 1008906378532274230) (lf 105015777091763) (lf 105015777091763)) (node (lf 15101305045) (lf 1130488178931875862) (lf 15101305045) (lf 15101305045)) (node (lf 3309873) (lf 666609712812425228) (lf 3309873) (lf 3309873))) (node (node (lf 14563860617) (lf 1008916274136809512) (lf 14563860617) (lf 14563860617)) (node (lf 106115691405487) (lf 105559156768832) (lf 106115691405487) (lf 106115691405487)) (node (lf 16577781927) (lf 137999716040740) (lf 16577781927) (lf 16577781927)) (node (lf 3408231) (lf 7231817312605183361044) (lf 3408231) (lf 3408231))) (node (node (lf 10625756967207516225564) (lf 954857686116761644) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 98530627489893313900199942) (lf 9150611997831264501844) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 991349) (lf 138001863524420) (lf 991349) (lf 991349)) (node (lf 9060401192) (lf 7305793441184017317910) (lf 9060401192) (lf 9060401192)))) (node (node (node (lf 11074117765) (lf 136348770959450) (lf 7305793448880598712356) (lf 11074117765)) (node (lf 103365704237220) (lf 15301640282) (lf 103365704237220) (lf 103365704237220)) (node (lf 117112149942421) (lf 1130507969201946632) (lf 117112149942421) (lf 117112149942421)) (node (lf 3195149) (lf 747672308155727880) (lf 3195149) (lf 3195149))) (node (node (lf 1187857) (lf 1008892084881145884) (lf 999917870841004080) (lf 1187857)) (node (lf 9076653869361651925158) (lf 9371981917422762115126) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 140202833862815) (lf 1130525562327777302) (lf 140202833862815) (lf 140202833862815)) (node (lf 3506497) (lf 6051225687487578062860) (lf 3506497) (lf 3506497))) (node (node (lf 85232590957989897477251082) (lf 136347495612456) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 9371806279240076607646) (lf 1116998268758081600) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 61030076801067) (lf 134701315375142) (lf 61030076801067) (lf 61030076801067)) (node (lf 3506547) (lf 855785094202769428) (lf 3506547) (lf 3506547))) (node (node (lf 12013887651) (lf 9150611975841031946284) (lf 12013887651) (lf 12013887651)) (node (lf 1477229061188648968) (lf 125351439925334) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 7986667575) (lf 134705073471582) (lf 7986667575) (lf 7986667575)) (node (lf 1116987274916986924) (lf 828753601236353050) (lf 1116987274916986924) (lf 1116987274916986924)))) (node (node (node (lf 9740061023700435124228) (lf 1116978477548240924) (lf 855785095410728998) (lf 9740061023700435124228)) (node (lf 11745452199) (lf 139653412798566) (lf 11745452199) (lf 11745452199)) (node (lf 103367511432038939215151174) (lf 137998104789004) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3293463) (lf 882780298319101960) (lf 3293463) (lf 3293463))) (node (node (lf 12013707411) (lf 1035922479140667432) (lf 999917876880851032) (lf 12013707411)) (node (lf 11585104751532957909018) (lf 8486403096093294919738) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 123709958095064) (lf 137999715434528) (lf 123709958095064) (lf 123709958095064)) (node (lf 3375445) (lf 828752500785184780) (lf 3375445) (lf 3375445))) (node (node (lf 121506572230797) (lf 102266124582956) (lf 121506572230797) (lf 121506572230797)) (node (lf 5570650179) (lf 1117002666804428872) (lf 5570650179) (lf 5570650179)) (node (lf 69826438291535) (lf 134703462531120) (lf 69826438291535) (lf 69826438291535)) (node (lf 3539325) (lf 738672804677025814) (lf 3539325) (lf 3539325))) (node (node (lf 30239321546787) (lf 12214681654) (lf 30239321546787) (lf 30239321546787)) (node (lf 7181393995) (lf 126450951569498) (lf 7181393995) (lf 7181393995)) (node (lf 2056315) (lf 5534689829625983565832) (lf 2056315) (lf 2056315)) (node (lf 15033491552) (lf 101166075904032) (lf 15033491552) (lf 15033491552))))) (node (node (node (node (lf 1204357) (lf 1035930178205564986) (lf 909835981346619424) (lf 1204357)) (node (lf 1333091880732491784) (lf 12885770304) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 1827023) (lf 9372063008604333998182) (lf 1827023) (lf 1827023)) (node (lf 14093884496544902529118) (lf 675614718278418440) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 6346382602072256233604) (lf 7084369465202851627036) (lf 891806189405732906) (lf 6346382602072256233604)) (node (lf 12550824083) (lf 864791191127326774) (lf 12550824083) (lf 12550824083)) (node (lf 15101272265) (lf 1130496974890811412) (lf 15101272265) (lf 15101272265)) (node (lf 3457321) (lf 8191237149027105013768) (lf 3457321) (lf 3457321))) (node (node (lf 10256632915856606773254) (lf 864793387331960872) (lf 909835983762571334) (lf 10256632915856606773254)) (node (lf 35738356244535) (lf 1144016568390074426) (lf 35738356244535) (lf 35738356244535)) (node (lf 1099004218327990436) (lf 1130496975964553252) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3408225) (lf 7969849200743446724620) (lf 3408225) (lf 3408225))) (node (node (lf 10671579287) (lf 864785692495446060) (lf 10671579287) (lf 10671579287)) (node (lf 1026937276696404162) (lf 116555346788436) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 2007219) (lf 1130514569895690302) (lf 2007219) (lf 2007219)) (node (lf 1116978478555529244) (lf 882787994900496406) (lf 1116978478555529244) (lf 1116978478555529244)))) (node (node (node (lf 2483101701) (lf 1117009264881107028) (lf 882795691481890852) (lf 2483101701)) (node (lf 1417261) (lf 126458065109076) (lf 1417261) (lf 1417261)) (node (lf 6107586627) (lf 1130485978969063432) (lf 6107586627) (lf 6107586627)) (node (lf 3318163) (lf 972852292208558088) (lf 3318163) (lf 3318163))) (node (node (lf 1433745) (lf 9150449837458353291292) (lf 12348932144) (lf 1433745)) (node (lf 105015777091735) (lf 1144014369366655030) (lf 105015777091735) (lf 105015777091735)) (node (lf 1826911) (lf 1130494776001740822) (lf 1826911) (lf 1826911)) (node (lf 3359035) (lf 666609713886167052) (lf 3359035) (lf 3359035))) (node (node (lf 14564139157) (lf 1117002666804314152) (lf 14564139157) (lf 14564139157)) (node (lf 140200686117039) (lf 1144019866924793920) (lf 140200686117039) (lf 140200686117039)) (node (lf 15504023753) (lf 134702523793446) (lf 15504023753) (lf 15504023753)) (node (lf 3391851) (lf 747678904554356756) (lf 3391851) (lf 3391851))) (node (node (lf 2617548835) (lf 1026915279752052780) (lf 2617548835) (lf 2617548835)) (node (lf 8486430125394151096454) (lf 9372062998708729348180) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 2007269) (lf 1130525565549002822) (lf 2007269) (lf 2007269)) (node (lf 9060565032) (lf 8191246163922941165590) (lf 9060565032) (lf 9060565032)))) (node (node (node (lf 13221798021) (lf 1144037459715145824) (lf 8191246171619522560036) (lf 13221798021)) (node (lf 103365704188044) (lf 17046683738) (lf 103365704188044) (lf 103365704188044)) (node (lf 9003002018649834406084) (lf 1130512367248523272) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3162383) (lf 7305658325498614562824) (lf 3162383) (lf 3162383))) (node (node (lf 2214731785) (lf 9371954881531346681884) (lf 999903583229689918) (lf 2214731785)) (node (lf 9076653868811560468630) (lf 7822284280641524072506) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1144037465621381278) (lf 1130494776270176282) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3227975) (lf 828747003226963980) (lf 3227975) (lf 3227975))) (node (node (lf 711654513434574986) (lf 7114276904) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 175926223028256) (lf 954873078205808712) (lf 175926223028256) (lf 175926223028256)) (node (lf 109412288176133265261609002) (lf 138001058709546) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3424633) (lf 7305766418486741418004) (lf 3424633) (lf 3424633))) (node (node (lf 55528357437477) (lf 1116987273641803820) (lf 55528357437477) (lf 55528357437477)) (node (lf 13490512009) (lf 1144040757645852758) (lf 13490512009) (lf 13490512009)) (node (lf 17114783975) (lf 5682227753418909384712) (lf 17114783975) (lf 17114783975)) (node (lf 12214951990) (lf 828755800259641370) (lf 12214951990) (lf 12214951990)))) (node (node (node (lf 900799099506311300) (lf 8264916049926136627228) (lf 972878685722574886) (lf 900799099506311300)) (node (lf 35737416622121) (lf 7084387493895012302902) (lf 35737416622121) (lf 35737416622121)) (node (lf 48934106603593) (lf 1130496974353940492) (lf 48934106603593) (lf 48934106603593)) (node (lf 3244315) (lf 74774173057032) (lf 3244315) (lf 3244315))) (node (node (lf 14161207443) (lf 12214255656) (lf 7969876249829001691198) (lf 14161207443)) (node (lf 105015911276715) (lf 9150539925943575281722) (lf 105015911276715) (lf 105015911276715)) (node (lf 6913024067) (lf 16442064928) (lf 6913024067) (lf 6913024067)) (node (lf 3490133) (lf 7231871351402665394188) (lf 3490133) (lf 3490133))) (node (node (lf 990878240020267148) (lf 11543429164) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 14161584323) (lf 1117002666804461640) (lf 14161584323) (lf 14161584323)) (node (lf 13503584176538181550126) (lf 138003205521456) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 3441023) (lf 882787994900365334) (lf 3441023) (lf 3441023))) (node (node (lf 88858040197222780681601030) (lf 109963645616186) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13826089098) (lf 139646433312858) (lf 13826089098) (lf 13826089098)) (node (lf 1007675) (lf 6124985639985762959368) (lf 1007675) (lf 1007675)) (node (lf 15436144742) (lf 855775192826560544) (lf 15436144742) (lf 15436144742)))))) (node (node (node (node (node (lf 286725) (lf 16643981323) (lf 107756703318048) (lf 286725)) (node (lf 819750800901554310) (lf 126456320278586) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1495254454881517580) (lf 9371972933313251541088) (lf 1495254454881517580) (lf 1495254454881517580)) (node (lf 2056413) (lf 8191020976244990836744) (lf 2056413) (lf 2056413))) (node (node (lf 614411) (lf 105563585773596) (lf 7305793449980110340134) (lf 614411)) (node (lf 11215841098488869093392) (lf 8264979114614571089974) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 53332287332425) (lf 1130514566540247052) (lf 53332287332425) (lf 53332287332425)) (node (lf 3277089) (lf 972878683709308936) (lf 3277089) (lf 3277089))) (node (node (lf 1243008891726479364) (lf 737320) (lf 891817187206545470) (lf 1243008891726479364)) (node (lf 9224227824150619963546) (lf 1035930175722438714) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15504007363) (lf 134703328296992) (lf 15504007363) (lf 15504007363)) (node (lf 3178841) (lf 7453250294686092181516) (lf 3178841) (lf 3178841))) (node (node (lf 1302559) (lf 11543593004) (lf 1302559) (lf 1302559)) (node (lf 14161633475) (lf 9371954905720602493000) (lf 14161633475) (lf 14161633475)) (node (lf 974931) (lf 138001461477438) (lf 974931) (lf 974931)) (node (lf 1105931) (lf 738672805482364950) (lf 1105931) (lf 1105931)))) (node (node (node (lf 1597575) (lf 105560230330375) (lf 118754638495776) (lf 1597575)) (node (lf 90067113590792198824411146) (lf 13422510152) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1695945) (lf 137999850315814) (lf 1695945) (lf 1695945)) (node (lf 140204511772894) (lf 7453178234893030866952) (lf 140204511772894) (lf 140204511772894))) (node (node (lf 139271) (lf 7084387479601361141788) (lf 972878685991010346) (lf 139271)) (node (lf 34638307581975) (lf 954863182332723254) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232909905947) (lf 1103489670777962516) (lf 52232909905947) (lf 52232909905947)) (node (lf 3309867) (lf 891787500392595464) (lf 3309867) (lf 3309867))) (node (node (lf 12282224791) (lf 1035930175722176552) (lf 12282224791) (lf 12282224791)) (node (lf 34638576148527) (lf 9150485886046581620800) (lf 34638576148527) (lf 34638576148527)) (node (lf 61029808136231) (lf 138001058660388) (lf 61029808136231) (lf 61029808136231)) (node (lf 3375461) (lf 8191327223218675843084) (lf 3375461) (lf 3375461))) (node (node (lf 14966841503) (lf 8412616112101741101100) (lf 14966841503) (lf 14966841503)) (node (lf 1026937276696404100) (lf 116555346821204) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 2056419) (lf 1103490773510832196) (lf 2056419) (lf 2056419)) (node (lf 94560953106443) (lf 882806692101259286) (lf 94560953106443) (lf 94560953106443)))) (node (node (node (lf 2483200005) (lf 126450683002891) (lf 891813892295540772) (lf 2483200005)) (node (lf 59926403964941) (lf 15033172054) (lf 59926403964941) (lf 59926403964941)) (node (lf 48933972254741) (lf 747672313188892680) (lf 48933972254741) (lf 48933972254741)) (node (lf 3178761) (lf 828752500516749320) (lf 3178761) (lf 3178761))) (node (node (lf 1302663) (lf 954848888949997596) (lf 972885277557686320) (lf 1302663)) (node (lf 105015642841255) (lf 9150593966940080570422) (lf 105015642841255) (lf 105015642841255)) (node (lf 69825364451415) (lf 1103489670912180246) (lf 69825364451415) (lf 69825364451415)) (node (lf 3244351) (lf 7453151215494289850380) (lf 3244351) (lf 3244351))) (node (node (lf 118759605059720) (lf 116555346772008) (lf 118759605059720) (lf 118759605059720)) (node (lf 140200551833775) (lf 9150593972437638709312) (lf 140200551833775) (lf 140200551833775)) (node (lf 1876169) (lf 1103490771497566246) (lf 1876169) (lf 1876169)) (node (lf 3309935) (lf 972858889278324756) (lf 3309935) (lf 3309935))) (node (node (lf 11208532131) (lf 94565114265644) (lf 11208532131) (lf 11208532131)) (node (lf 48933166964805) (lf 136347495645270) (lf 48933166964805) (lf 48933166964805)) (node (lf 8121147479) (lf 1103503968053215306) (lf 8121147479) (lf 8121147479)) (node (lf 819749699509993516) (lf 855768595756744730) (lf 819749699509993516) (lf 819749699509993516)))) (node (node (node (lf 319495) (lf 10469310492) (lf 7231889380094826070054) (lf 319495)) (node (lf 7449485359) (lf 139653010145376) (lf 7449485359) (lf 7449485359)) (node (lf 52232775721031) (lf 1130525561388253192) (lf 52232775721031) (lf 52232775721031)) (node (lf 3326223) (lf 765686706665242632) (lf 3326223) (lf 3326223))) (node (node (lf 1187977) (lf 11543085096) (lf 999906881764573252) (lf 1187977)) (node (lf 136352328261814) (lf 8486367067296275890234) (lf 136352328261814) (lf 136352328261814)) (node (lf 193520556818520) (lf 1130511268944838682) (lf 193520556818520) (lf 193520556818520)) (node (lf 3457353) (lf 738667307118886924) (lf 3457353) (lf 3457353))) (node (node (lf 18143888236565) (lf 1117015860944044072) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953567420) (lf 9150539933640156676168) (lf 12953567420) (lf 12953567420)) (node (lf 893029) (lf 1130525563669954602) (lf 893029) (lf 893029)) (node (lf 3219847) (lf 8191246162823429537812) (lf 3219847) (lf 3219847))) (node (node (lf 125905692565637) (lf 109963377180726) (lf 125905692565637) (lf 125905692565637)) (node (lf 13490495625) (lf 1035951066443415642) (lf 13490495625) (lf 13490495625)) (node (lf 1693419988264583256) (lf 630578717843881992) (lf 1693419988264583256) (lf 1693419988264583256)) (node (lf 13422911560) (lf 7969849208440028119066) (lf 13422911560) (lf 13422911560))))) (node (node (node (node (lf 548875) (lf 864791188308672523) (lf 107764488110112) (lf 548875)) (node (lf 8486322024707295297670) (lf 109964048269376) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6375989323) (lf 1144037459111002208) (lf 6375989323) (lf 6375989323)) (node (lf 1810621) (lf 6051207670890045292552) (lf 1810621) (lf 1810621))) (node (node (lf 1663115) (lf 10469720092) (lf 7969885243834116915238) (lf 1663115)) (node (lf 3959873587) (lf 7379562420672666271798) (lf 3959873587) (lf 3959873587)) (node (lf 12691792317210438565960) (lf 137998105427980) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3211559) (lf 7305766411889671651336) (lf 3211559) (lf 3211559))) (node (node (lf 117108525670547) (lf 868392) (lf 7969885260326791331908) (lf 117108525670547)) (node (lf 12685107373) (lf 8486511182484352008250) (lf 12685107373) (lf 12685107373)) (node (lf 13134604257418382426148) (lf 138002265882656) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3440987) (lf 891789696731316236) (lf 3440987) (lf 3440987))) (node (node (lf 6375612447) (lf 7084387488397454164012) (lf 6375612447) (lf 6375612447)) (node (lf 5704851525) (lf 1035937872572366920) (lf 5704851525) (lf 5704851525)) (node (lf 811091) (lf 138002266783818) (lf 811091) (lf 811091)) (node (lf 10470088732) (lf 747680004737122326) (lf 10470088732) (lf 10470088732)))) (node (node (node (lf 1335443) (lf 1144019866924613643) (lf 7305658340891777351716) (lf 1335443)) (node (lf 96218878664867) (lf 13422641224) (lf 96218878664867) (lf 96218878664867)) (node (lf 1646737) (lf 138002266234954) (lf 1646737) (lf 1646737)) (node (lf 3162371) (lf 765686706262507528) (lf 3162371) (lf 3162371))) (node (node (lf 385055) (lf 7379562406379015110684) (lf 7453376411968333201450) (lf 385055)) (node (lf 11437512784544503578662) (lf 9150539923744552026166) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 12765696389844703002650) (lf 1130522263658627092) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3211569) (lf 972852293685411848) (lf 3211569) (lf 3211569))) (node (node (lf 12416376981) (lf 1116998268757737512) (lf 12416376981) (lf 12416376981)) (node (lf 96114251527134608856825886) (lf 8265096213702441074752) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 15504007367) (lf 1130514568150859812) (lf 15504007367) (lf 15504007367)) (node (lf 3506533) (lf 6125012668180596998164) (lf 3506533) (lf 3506533))) (node (node (lf 53330676293661) (lf 954857684774584364) (lf 53330676293661) (lf 53330676293661)) (node (lf 56630151028807) (lf 9371954912317672259668) (lf 56630151028807) (lf 56630151028807)) (node (lf 1859763) (lf 1103503967650562116) (lf 1859763) (lf 1859763)) (node (lf 102263641554984) (lf 7305766419586253045782) (lf 102263641554984) (lf 102263641554984)))) (node (node (node (lf 11074084997) (lf 139647037456470) (lf 101166076510244) (lf 11074084997)) (node (lf 103915460059301) (lf 16643981398) (lf 103915460059301) (lf 103915460059301)) (node (lf 12544308436063486509076) (lf 137997836484616) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3293449) (lf 7969732104954111623176) (lf 3293449) (lf 3293449))) (node (node (lf 1695903) (lf 1008892084881113116) (lf 999907975236206640) (lf 1695903)) (node (lf 135802505322647) (lf 9371972910223507357750) (lf 135802505322647) (lf 135802505322647)) (node (lf 105785658228184424395685918) (lf 1103500666028621846) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3375425) (lf 675616912067182604) (lf 3375425) (lf 3375425))) (node (node (lf 50031738740763) (lf 123151745466408) (lf 50031738740763) (lf 50031738740763)) (node (lf 9371810785588751548574) (lf 9371972915721065496640) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 61030211084331) (lf 1130522264866586662) (lf 61030211084331) (lf 61030211084331)) (node (lf 3391859) (lf 7305658332095684329492) (lf 3391859) (lf 3391859))) (node (node (lf 11476983971) (lf 9150593961442522431532) (lf 11476983971) (lf 11476983971)) (node (lf 1477229061188665412) (lf 1117015860944044118) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 8523800631) (lf 1103503968992739416) (lf 8523800631) (lf 8523800631)) (node (lf 1035922481624170540) (lf 6272631660065350516762) (lf 1035922481624170540) (lf 1035922481624170540)))) (node (node (node (lf 1368199) (lf 1008892084880736284) (lf 882796790993518630) (lf 1368199)) (node (lf 4228243495) (lf 139653278580836) (lf 4228243495) (lf 4228243495)) (node (lf 47834326425623) (lf 1130484879725854732) (lf 47834326425623) (lf 47834326425623)) (node (lf 3211543) (lf 7969759126551875895304) (lf 3211543) (lf 3211543))) (node (node (lf 1812127763) (lf 94563771711528) (lf 999907981276201030) (lf 1812127763)) (node (lf 34638576050203) (lf 900822185827434554) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101321437) (lf 1130525562596212762) (lf 15101321437) (lf 15101321437)) (node (lf 3260747) (lf 882782497342226444) (lf 3260747) (lf 3260747))) (node (node (lf 86322065875085) (lf 139646433312808) (lf 86322065875085) (lf 86322065875085)) (node (lf 4765294659) (lf 1026930672914841672) (lf 4765294659) (lf 4765294659)) (node (lf 61030076833871) (lf 16845832240) (lf 61030076833871) (lf 61030076833871)) (node (lf 3441021) (lf 7010456384819777716246) (lf 3441021) (lf 3441021))) (node (node (lf 125355399856260) (lf 123157516910646) (lf 125355399856260) (lf 125355399856260)) (node (lf 1646729) (lf 125351439925338) (lf 1646729) (lf 1646729)) (node (lf 16712130745) (lf 7453115184498247565320) (lf 16712130745) (lf 16712130745)) (node (lf 1138774) (lf 8191327230915257237530) (lf 1138774) (lf 1138774))))) (node (node (node (node (lf 77978150488493595035746308) (lf 864793387331960843) (lf 891820483057057824) (lf 77978150488493595035746308)) (node (lf 26940786647049) (lf 123158187999296) (lf 26940786647049) (lf 26940786647049)) (node (lf 7449862223) (lf 1144039658134257764) (lf 7449862223) (lf 7449862223)) (node (lf 69826975227967) (lf 7231799291609604079624) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 80999653353768227677749252) (lf 136349911810076) (lf 8191327237512327004198) (lf 80999653353768227677749252)) (node (lf 12282388643) (lf 8265006136212335362102) (lf 12282388643) (lf 12282388643)) (node (lf 136903762026697) (lf 1103472078591655956) (lf 136903762026697) (lf 136903762026697)) (node (lf 3326247) (lf 7305793433487435923464) (lf 3326247) (lf 3326247))) (node (node (lf 954848892909928580) (lf 864791188308672552) (lf 972885279034245188) (lf 954848892909928580)) (node (lf 12684992669) (lf 1026922976736215098) (lf 12684992669) (lf 12684992669)) (node (lf 15369789637) (lf 138003608223776) (lf 15369789637) (lf 15369789637)) (node (lf 3318163) (lf 972878683977744396) (lf 3318163) (lf 3318163))) (node (node (lf 4228112407) (lf 8486340038001930223660) (lf 4228112407) (lf 4228112407)) (node (lf 125908377182403) (lf 116554273046612) (lf 125908377182403) (lf 125908377182403)) (node (lf 2023669) (lf 16845832302) (lf 2023669) (lf 2023669)) (node (lf 85771235803164) (lf 7969741119849947774998) (lf 85771235803164) (lf 85771235803164)))) (node (node (node (lf 1089541) (lf 116557292945492) (lf 7305676355290286866468) (lf 1089541)) (node (lf 837765199746654346) (lf 14227816532) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 5839167571) (lf 1103463281693196296) (lf 5839167571) (lf 5839167571)) (node (lf 3227907) (lf 882780298318970888) (lf 3227907) (lf 3227907))) (node (node (lf 1187979) (lf 8412580074508629049372) (lf 108863999754288) (lf 1187979)) (node (lf 101717107957927) (lf 1026920777310191670) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101304989) (lf 137998775877654) (lf 15101304989) (lf 15101304989)) (node (lf 3359031) (lf 6051198665889813790732) (lf 3359031) (lf 3359031))) (node (node (lf 14564139159) (lf 1026930672914726952) (lf 14564139159) (lf 14564139159)) (node (lf 106115691405471) (lf 1008911876090413120) (lf 106115691405471) (lf 106115691405471)) (node (lf 15503777959) (lf 1130496976098770982) (lf 15503777959) (lf 15503777959)) (node (lf 3424615) (lf 7305604288900155785236) (lf 3424615) (lf 3424615))) (node (node (lf 87046201075363972919820304) (lf 9150539918246993887276) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 98531217785703672605851654) (lf 9150621005030519259220) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 958565) (lf 1130514570432561222) (lf 958565) (lf 958565)) (node (lf 123154362794024) (lf 7969876227838769135638) (lf 123154362794024) (lf 123154362794024)))) (node (node (node (lf 13221601413) (lf 139647037456474) (lf 7969876235535350530084) (lf 13221601413)) (node (lf 95119165653132) (lf 15435874394) (lf 95119165653132) (lf 95119165653132)) (node (lf 121510599237829) (lf 1103489669972656136) (lf 121510599237829) (lf 121510599237829)) (node (lf 3244301) (lf 828753600028393480) (lf 3244301) (lf 3244301))) (node (node (lf 1140957193) (lf 1144000075715526684) (lf 882809992917844030) (lf 1140957193)) (node (lf 9076653869361651925142) (lf 1144014369366818870) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 139653010940110) (lf 137998776516630) (lf 139653010940110) (lf 139653010940110)) (node (lf 3522881) (lf 6125012663782550487052) (lf 3522881) (lf 3522881))) (node (node (lf 85232590957989897410068490) (lf 139646433148968) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1581121) (lf 1144019866924957760) (lf 1581121) (lf 1581121)) (node (lf 61030076604459) (lf 137999850258470) (lf 61030076604459) (lf 61030076604459)) (node (lf 3252619) (lf 891813891221798932) (lf 3252619) (lf 3252619))) (node (node (lf 15235113123) (lf 9371972904725949218860) (lf 15235113123) (lf 15235113123)) (node (lf 13490512069) (lf 1117018059967332438) (lf 13490512069) (lf 13490512069)) (node (lf 17114800375) (lf 138003608354910) (lf 17114800375) (lf 17114800375)) (node (lf 1144008872412823596) (lf 7453232287984164061210) (lf 1144008872412823596) (lf 1144008872412823596)))) (node (node (node (lf 9740205138888510980100) (lf 94568469331996) (lf 882806693175001126) (lf 9740205138888510980100)) (node (lf 12819226795) (lf 16643981418) (lf 12819226795) (lf 12819226795)) (node (lf 103367511432038939215151126) (lf 1103472078054785036) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3326231) (lf 891787497708060680) (lf 3326231) (lf 3326231))) (node (node (lf 14161191059) (lf 94565113888808) (lf 118759604731992) (lf 14161191059)) (node (lf 105016045559979) (lf 9150485882748046737466) (lf 105016045559979) (lf 105016045559979)) (node (lf 6913040483) (lf 134701314785312) (lf 6913040483) (lf 6913040483)) (node (lf 3391829) (lf 7969732107153134878732) (lf 3391829) (lf 3391829))) (node (node (lf 103914386137229) (lf 105564659515436) (lf 103914386137229) (lf 103914386137229)) (node (lf 6644392003) (lf 1144024264971305032) (lf 6644392003) (lf 6644392003)) (node (lf 69826438291503) (lf 138001997414448) (lf 69826438291503) (lf 69826438291503)) (node (lf 3359103) (lf 747680004065984534) (lf 3359103) (lf 3359103))) (node (node (lf 30239724216359) (lf 136351656640566) (lf 30239724216359) (lf 30239724216359)) (node (lf 58829979639883) (lf 1117019159478976602) (lf 58829979639883) (lf 58829979639883)) (node (lf 1040507) (lf 5682263782215928414216) (lf 1040507) (lf 1040507)) (node (lf 15033524320) (lf 891802890870751264) (lf 15033524320) (lf 15033524320))))) (node (node (node (node (lf 1335429) (lf 102263910383674) (lf 972886377069330464) (lf 1335429)) (node (lf 1400875) (lf 136352327729216) (lf 1400875) (lf 1400875)) (node (lf 13893198023) (lf 1144050653250650218) (lf 13893198023) (lf 13893198023)) (node (lf 14093884496544902529086) (lf 693629111553441800) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 702640716170477700) (lf 7822239228152575868956) (lf 972870983906361386) (lf 702640716170477700)) (node (lf 837769598262853778) (lf 9371810780636921724982) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 16711950553) (lf 137998641790996) (lf 16711950553) (lf 16711950553)) (node (lf 3522857) (lf 882780301137838088) (lf 3522857) (lf 3522857))) (node (node (lf 10256777031044682629126) (lf 900822184887795752) (lf 8191327255104513048646) (lf 10256777031044682629126)) (node (lf 35738356244527) (lf 7822320312737077985344) (lf 35738356244527) (lf 35738356244527)) (node (lf 1892455) (lf 134701180649508) (lf 1892455) (lf 1892455)) (node (lf 3440993) (lf 7305793435686459179020) (lf 3440993) (lf 3440993))) (node (node (lf 12819095707) (lf 8265006130714777223212) (lf 12819095707) (lf 12819095707)) (node (lf 954873085387358340) (lf 1117009263874195540) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 2056439) (lf 1103500668712976446) (lf 2056439) (lf 2056439)) (node (lf 1116978478823964700) (lf 891795194289455126) (lf 1116978478823964700) (lf 1116978478823964700)))) (node (node (node (lf 4630585349) (lf 9060434006) (lf 891802890870849572) (lf 4630585349)) (node (lf 26941055131685) (lf 14227947604) (lf 26941055131685) (lf 26941055131685)) (node (lf 14295916739) (lf 1130488177992351752) (lf 14295916739) (lf 14295916739)) (node (lf 3449251) (lf 74774172925960) (lf 3449251) (lf 3449251))) (node (node (lf 1695889) (lf 9371810766343270563868) (lf 882809985133166640) (lf 1695889)) (node (lf 135802505339063) (lf 100062672404534) (lf 135802505339063) (lf 135802505339063)) (node (lf 53332690034775) (lf 1130496975025029142) (lf 53332690034775) (lf 53332690034775)) (node (lf 3391803) (lf 828743704692031500) (lf 3391803) (lf 3391803))) (node (node (lf 14564139145) (lf 116554004594728) (lf 14564139145) (lf 14564139145)) (node (lf 140200686117023) (lf 1026926274868363328) (lf 140200686117023) (lf 140200686117023)) (node (lf 2040039) (lf 138001058676774) (lf 2040039) (lf 2040039)) (node (lf 3441003) (lf 101165002129428) (lf 3441003) (lf 3441003))) (node (node (lf 2885984291) (lf 1116987273641639980) (lf 2885984291) (lf 2885984291)) (node (lf 1035937878814244998) (lf 123151745499222) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 2007253) (lf 134703462858822) (lf 2007253) (lf 2007253)) (node (lf 9329000488) (lf 8191327228716233981974) (lf 9329000488) (lf 9329000488)))) (node (node (node (lf 7231862348606289805445) (lf 136348770959466) (lf 891802893555384356) (lf 7231862348606289805445)) (node (lf 1433647) (lf 125359358771296) (lf 1433647) (lf 1433647)) (node (lf 9003002018649834406036) (lf 1130514566271811592) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3211535) (lf 7453232278088559411208) (lf 3211535) (lf 3211535))) (node (node (lf 3288473609) (lf 8486529180390187106332) (lf 104465953570878) (lf 3288473609)) (node (lf 12953526455) (lf 864793388808405050) (lf 12953526455) (lf 12953526455)) (node (lf 1144037465621381278) (lf 1130496975293464602) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3260743) (lf 7010456379322219577356) (lf 3260743) (lf 3260743))) (node (node (lf 837756402579759242) (lf 136347495645224) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 175926222913568) (lf 8265096218100487585864) (lf 175926222913568) (lf 175926222913568)) (node (lf 109412288167125515646877738) (lf 1130507971483648042) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3449251) (lf 7305793440084505690132) (lf 3449251) (lf 3449251))) (node (node (lf 10773096719422698307588) (lf 1144008871808679980) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 14564270279) (lf 136347495776342) (lf 14564270279) (lf 14564270279)) (node (lf 17114783927) (lf 630578716770140168) (lf 17114783927) (lf 17114783927)) (node (lf 12483354682) (lf 972862187813339162) (lf 12483354682) (lf 12483354682)))) (node (node (node (lf 1138699) (lf 8412490002516081475612) (lf 999900283486847014) (lf 1138699)) (node (lf 35737416605737) (lf 7379535399074901999670) (lf 35737416605737) (lf 35737416605737)) (node (lf 66526426882133) (lf 137998104920076) (lf 66526426882133) (lf 66526426882133)) (node (lf 3277083) (lf 855785093397463048) (lf 3277083) (lf 3277083))) (node (node (lf 12013756563) (lf 12885426216) (lf 882809987951788094) (lf 12013756563)) (node (lf 105015911276699) (lf 9371900854828492554298) (lf 105015911276699) (lf 105015911276699)) (node (lf 6913024035) (lf 16844718112) (lf 6913024035) (lf 6913024035)) (node (lf 3539285) (lf 7305658327697637818380) (lf 3539285) (lf 3539285))) (node (node (lf 990895282651873428) (lf 11543461932) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 15235326147) (lf 1144024264971337800) (lf 15235326147) (lf 15235326147)) (node (lf 110621361574202983892762670) (lf 134705073340464) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (node (lf 3473791) (lf 891795194289324054) (lf 3473791) (lf 3473791))) (node (node (lf 88859811084653856798556166) (lf 116560715481146) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13624688778) (lf 1144050653250650202) (lf 13624688778) (lf 13624688778)) (node (lf 2089211) (lf 666607514862911496) (lf 2089211) (lf 2089211)) (node (lf 15435874315) (lf 882796790993436704) (lf 15435874315) (lf 15435874315)))))) (node (node (node (node (node (lf 548869) (lf 16644137080) (lf 108856349163552) (lf 548869)) (node (lf 1035923583015338118) (lf 12483117114) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 182526178525196) (lf 9150621011627589025888) (lf 182526178525196) (lf 182526178525196)) (node (lf 2056381) (lf 666607519023661064) (lf 2056381) (lf 2056381))) (node (node (lf 1155211) (lf 109961632350236) (lf 7969876236634862157862) (lf 1155211)) (node (lf 11215908654132681342992) (lf 8412553067204515938358) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 66526963769429) (lf 1103500665357533196) (lf 66526963769429) (lf 66526963769429)) (node (lf 3293473) (lf 999900281473581064) (lf 3293473) (lf 3293473))) (node (node (lf 10182981046450943836164) (lf 15033172008) (lf 7969903271426765963326) (lf 10182981046450943836164)) (node (lf 9224218816401005428890) (lf 102261695660090) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1035953273856082082) (lf 138001863180320) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3277145) (lf 7969759128750899150860) (lf 3277145) (lf 3277145))) (node (node (lf 2214846491) (lf 136350985551916) (lf 2214846491) (lf 2214846491)) (node (lf 15235375299) (lf 8486529204579442917448) (lf 15235375299) (lf 15235375299)) (node (lf 974899) (lf 134703329247300) (lf 974899) (lf 974899)) (node (lf 102263909990407) (lf 828752501456273430) (lf 102263909990407) (lf 102263909990407)))) (node (node (node (lf 1204363) (lf 105562176831552) (lf 6272640672762163413028) (lf 1204363)) (node (lf 90068884478223274941366282) (lf 123158724870216) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1843407) (lf 138000118751274) (lf 1843407) (lf 1843407)) (node (lf 140204511772862) (lf 7969687068957837836296) (lf 140204511772862) (lf 140204511772862))) (node (node (lf 253969) (lf 837755298638151708) (lf 7969849217236121141290) (lf 253969)) (node (lf 65425170161703) (lf 954863182601158710) (lf 65425170161703) (lf 65425170161703)) (node (lf 52232909840411) (lf 1103490770289606676) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326251) (lf 7969903241739952013320) (lf 3326251) (lf 3326251))) (node (node (lf 100615985488019) (lf 102261695397928) (lf 100615985488019) (lf 100615985488019)) (node (lf 34638576148511) (lf 9371846814931498893376) (lf 34638576148511) (lf 34638576148511)) (node (lf 13208400242012121219142) (lf 1130507971080994852) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3391845) (lf 7231799298206673846292) (lf 3391845) (lf 3391845))) (node (node (lf 999903581552459926) (lf 900814490588217388) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1630279) (lf 1117009263874228308) (lf 1630279) (lf 1630279)) (node (lf 2056403) (lf 1103492972534120516) (lf 2056403) (lf 2056403)) (node (lf 94567328481320) (lf 891813891356016662) (lf 94567328481320) (lf 94567328481320)))) (node (node (node (lf 4630683653) (lf 126453166162006) (lf 909828290805055524) (lf 4630683653)) (node (lf 26941055082509) (lf 15301640278) (lf 26941055082509) (lf 26941055082509)) (node (lf 12544308436063486623812) (lf 1130494775062216712) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3211529) (lf 7231862342004387381256) (lf 3211529) (lf 3211529))) (node (node (lf 1433735) (lf 8486457122796149047324) (lf 999906875724562480) (lf 1433735)) (node (lf 105015642841239) (lf 9371954895824997842998) (lf 105015642841239) (lf 105015642841239)) (node (lf 69825364451407) (lf 1130511268676403222) (lf 69825364451407) (lf 69825364451407)) (node (lf 3277119) (lf 7969660049559096819724) (lf 3277119) (lf 3277119))) (node (node (lf 118759605043336) (lf 1117009263874179112) (lf 118759605043336) (lf 118759605043336)) (node (lf 140200551833759) (lf 9371954901322555981888) (lf 140200551833759) (lf 140200551833759)) (node (lf 2040009) (lf 1130512369261789222) (lf 2040009) (lf 2040009)) (node (lf 3342703) (lf 828752501322055700) (lf 3342703) (lf 3342703))) (node (node (lf 11476967587) (lf 1116987273641672748) (lf 11476967587) (lf 11476967587)) (node (lf 40136939708425) (lf 139646433181782) (lf 40136939708425) (lf 40136939708425)) (node (lf 8121147447) (lf 1130525565817438282) (lf 8121147447) (lf 8121147447)) (node (lf 837764098019508268) (lf 882790193923620890) (lf 837764098019508268) (lf 837764098019508268)))) (node (node (node (lf 581639) (lf 864776894657396764) (lf 7305676356389798494246) (lf 581639)) (node (lf 3154468903) (lf 126459138850916) (lf 3154468903) (lf 3154468903)) (node (lf 52232775720983) (lf 134699302109192) (lf 52232775720983) (lf 52232775720983)) (node (lf 3195157) (lf 7231889363602151653384) (lf 3195157) (lf 3195157))) (node (node (lf 1204243) (lf 837764092583575592) (lf 107764488454212) (lf 1204243)) (node (lf 1531963) (lf 864793390150582330) (lf 1531963) (lf 1531963)) (node (lf 1585320401457315872) (lf 1130512368456482842) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3490121) (lf 747674506507845644) (lf 3490121) (lf 3490121))) (node (node (lf 18143888236557) (lf 1035953265466703912) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953567416) (lf 9371900862525073948744) (lf 12953567416) (lf 12953567416)) (node (lf 7315693613) (lf 134701583810602) (lf 7315693613) (lf 7315693613)) (node (lf 3375485) (lf 8191327227616722354196) (lf 3375485) (lf 3375485))) (node (node (lf 94569074278532) (lf 116560447045686) (lf 94569074278532) (lf 94569074278532)) (node (lf 13490495625) (lf 123152416637018) (lf 13490495625) (lf 13490495625)) (node (lf 206716307161204) (lf 828739306377019400) (lf 206716307161204) (lf 206716307161204)) (node (lf 14228185172) (lf 7305793443383040573466) (lf 14228185172) (lf 14228185172))))) (node (node (node (node (lf 286739) (lf 100064886964278) (lf 108863999754272) (lf 286739)) (node (lf 26940786663461) (lf 116561118134336) (lf 26940786663461) (lf 26940786663461)) (node (lf 7449731147) (lf 9372063005305799114848) (lf 7449731147) (lf 7449731147)) (node (lf 137455329837244) (lf 6124994647185017716744) (lf 137455329837244) (lf 137455329837244))) (node (node (lf 1155085) (lf 125354795368476) (lf 8191246172719034187814) (lf 1155085)) (node (lf 3691405347) (lf 7822284278442500816950) (lf 3691405347) (lf 3691405347)) (node (lf 12691900407449987498056) (lf 1130485979774369812) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3227943) (lf 7453340364479616499720) (lf 3227943) (lf 3227943))) (node (node (lf 10537312389) (lf 16643981352) (lf 8191246189211708604484) (lf 10537312389)) (node (lf 12685107357) (lf 1008908578226700346) (lf 12685107357) (lf 12685107357)) (node (lf 13134604253569890156580) (lf 134704670638112) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3473755) (lf 972854491231944716) (lf 3473755) (lf 3473755))) (node (node (lf 2080595991) (lf 7379535393577343860780) (lf 2080595991) (lf 2080595991)) (node (lf 6778593349) (lf 9150620998433449492552) (lf 6778593349) (lf 6778593349)) (node (lf 811059) (lf 134704671424600) (lf 811059) (lf 811059)) (node (lf 10470121500) (lf 828753600967917590) (lf 10470121500) (lf 10470121500)))) (node (node (node (lf 1597587) (lf 954873077803057159) (lf 7969741127546529169444) (lf 1597587)) (node (lf 102815948431523) (lf 136352864600136) (lf 102815948431523) (lf 102815948431523)) (node (lf 1843345) (lf 138003608412254) (lf 1843345) (lf 1843345)) (node (lf 3187075) (lf 74770012176392) (lf 3187075) (lf 3187075))) (node (node (lf 647199) (lf 7822284264148849655836) (lf 7969885246033140170794) (lf 647199)) (node (lf 11437512780695877238806) (lf 9371900852629469298742) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 12765696389844702937114) (lf 1130525562193559572) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3244337) (lf 5534689831825006821388) (lf 3244337) (lf 3244337))) (node (node (lf 14563860629) (lf 1144019866924613672) (lf 14563860629) (lf 14563860629)) (node (lf 96114251522628260181950494) (lf 9150539929242110165056) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 15504007335) (lf 1103500666968145956) (lf 15504007335) (lf 15504007335)) (node (lf 3539301) (lf 828747003763834900) (lf 3539301) (lf 3539301))) (node (node (lf 10625612834976808796176) (lf 8412670155297269645356) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 56630687899719) (lf 8486529211176512684116) (lf 56630687899719) (lf 56630687899719)) (node (lf 1728691) (lf 1130525565414785092) (lf 1728691) (lf 1728691)) (node (lf 102263909990440) (lf 7969849206241004863510) (lf 102263909990440) (lf 102263909990440)))) (node (node (node (lf 13221568645) (lf 123154631229530) (lf 7231979450987862016036) (lf 13221568645)) (node (lf 95119232770189) (lf 17046683734) (lf 95119232770189) (lf 95119232770189)) (node (lf 119311307530437) (lf 134702523547656) (lf 119311307530437) (lf 119311307530437)) (node (lf 3326217) (lf 8191093033839028895752) (lf 3326217) (lf 3326217))) (node (node (lf 1695919) (lf 1116978477548617756) (lf 108859033698352) (lf 1695919)) (node (lf 135801968320663) (lf 1035927976967716918) (lf 135801968320663) (lf 135801968320663)) (node (lf 105785658223678075989245982) (lf 1130522263792844822) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3408193) (lf 7231799293808627335180) (lf 3408193) (lf 3408193))) (node (node (lf 85231410240267290920763402) (lf 125351037157416) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 9371810785588751483038) (lf 1035933474525855808) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 59930564976683) (lf 1103503965637296166) (lf 59930564976683) (lf 59930564976683)) (node (lf 3424627) (lf 882786895388868628) (lf 3424627) (lf 3424627))) (node (node (lf 12013854883) (lf 8486529189186280128556) (lf 12013854883) (lf 12013854883)) (node (lf 12101460469257547055112) (lf 1144037459110920278) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 7986798679) (lf 134704670818392) (lf 7986798679) (lf 7986798679)) (node (lf 94567328989228) (lf 738675004505620506) (lf 94567328989228) (lf 94567328989228)))) (node (node (node (lf 1630343) (lf 1026906483658653724) (lf 891803990382477350) (lf 1630343)) (node (lf 7449468967) (lf 15435907174) (lf 7449468967) (lf 7449468967)) (node (lf 65427317907527) (lf 1130485979237498892) (lf 65427317907527) (lf 65427317907527)) (node (lf 3227927) (lf 101164196954120) (lf 3227927) (lf 3227927))) (node (node (lf 10134659219) (lf 94564040146984) (lf 108864000081990) (lf 10134659219)) (node (lf 32439015923739) (lf 900822186095870010) (lf 32439015923739) (lf 32439015923739)) (node (lf 15101321433) (lf 137999044952090) (lf 15101321433) (lf 15101321433)) (node (lf 3457357) (lf 891789696731185164) (lf 3457357) (lf 3457357))) (node (node (lf 103914386186389) (lf 1144050653250650152) (lf 103914386186389) (lf 103914386186389)) (node (lf 5033730115) (lf 1035937872303800392) (lf 5033730115) (lf 5033730115)) (node (lf 61030076833839) (lf 138001460478000) (lf 61030076833839) (lf 61030076833839)) (node (lf 3473789) (lf 7969687076654419230742) (lf 3473789) (lf 3473789))) (node (node (lf 125355869642884) (lf 125356540198966) (lf 125355869642884) (lf 125355869642884)) (node (lf 14564270217) (lf 1117018059967332442) (lf 14564270217) (lf 14564270217)) (node (lf 16711884985) (lf 7969624018563054534664) (lf 16711884985) (lf 16711884985)) (node (lf 1106010) (lf 747687700647411744) (lf 1106010) (lf 1106010))))) (node (node (node (node (lf 1106053) (lf 102263910252602) (lf 972885277557686304) (lf 1106053)) (node (lf 1333091880732508196) (lf 125357211287616) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 1695947) (lf 9372063007504822370404) (lf 1695947) (lf 1695947)) (node (lf 69826975096895) (lf 7305586267904576503816) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 95118293082253) (lf 139648446742556) (lf 972868786359828518) (lf 95118293082253)) (node (lf 12282388627) (lf 8412580088802280210486) (lf 12282388627) (lf 12282388627)) (node (lf 14564368585) (lf 1130493676355878932) (lf 14564368585) (lf 14564368585)) (node (lf 3408169) (lf 7453367386077380771848) (lf 3408169) (lf 3408169))) (node (node (lf 1237015) (lf 1035927976698888232) (lf 7969903275824812474438) (lf 1237015)) (node (lf 864795044787617948) (lf 9371972912422530613306) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 15369789605) (lf 16845226016) (lf 15369789605) (lf 15369789605)) (node (lf 3342687) (lf 101164465897484) (lf 3342687) (lf 3342687))) (node (node (lf 6375596055) (lf 837764095804915756) (lf 6375596055) (lf 6375596055)) (node (lf 125908377215173) (lf 1008922871206690900) (lf 125908377215173) (lf 125908377215173)) (node (lf 2056437) (lf 1130511271360757822) (lf 2056437) (lf 2056437)) (node (lf 85771235835932) (lf 8191102048734865047574) (lf 85771235835932) (lf 85771235835932)))) (node (node (node (lf 872488965) (lf 1008922873824018516) (lf 7969759141945038684196) (lf 872488965)) (node (lf 837764100167843978) (lf 123159530176596) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 6107603027) (lf 1130484879457419272) (lf 6107603027) (lf 6107603027)) (node (lf 3252619) (lf 891787497707929608) (lf 3252619) (lf 3252619))) (node (node (lf 1187975) (lf 8486367050803601473564) (lf 111063023042608) (lf 1187975)) (node (lf 101717107957911) (lf 1035927976699150390) (lf 101717107957911) (lf 101717107957911)) (node (lf 14832803997) (lf 1103472078725873686) (lf 14832803997) (lf 14832803997)) (node (lf 3408183) (lf 6124985642184786214924) (lf 3408183) (lf 3408183))) (node (node (lf 12416360585) (lf 1035937872303685672) (lf 12416360585) (lf 12416360585)) (node (lf 140200686117051) (lf 105560230510656) (lf 140200686117051) (lf 140200686117051)) (node (lf 1108012517094375590) (lf 134701314867238) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3457383) (lf 7969687075554907602964) (lf 3457383) (lf 3457383))) (node (node (lf 10625756967207516225552) (lf 94564040491052) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 98531217821735768159698950) (lf 9371981933915436531796) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 958549) (lf 1103500669249847366) (lf 958549) (lf 958549)) (node (lf 126452897726504) (lf 8191237156723686408214) (lf 126452897726504) (lf 126452897726504)))) (node (node (node (lf 11074183301) (lf 123154631311456) (lf 7453376408669798318116) (lf 11074183301)) (node (lf 103365704237196) (lf 868442) (lf 103365704237196) (lf 103365704237196)) (node (lf 119311307415701) (lf 1130511267736879112) (lf 119311307415701) (lf 119311307415701)) (node (lf 3260685) (lf 7010510420318724866056) (lf 3260685) (lf 3260685))) (node (node (lf 2214731789) (lf 8486511165991677591580) (lf 891817192172601406) (lf 2214731789)) (node (lf 9076626847213796245654) (lf 9372062982216054931510) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123160269275294) (lf 137999044313114) (lf 123160269275294) (lf 123160269275294)) (node (lf 3547567) (lf 6272586616372495335436) (lf 3547567) (lf 3547567))) (node (node (lf 102814874558611) (lf 123151745499176) (lf 102814874558611) (lf 102814874558611)) (node (lf 35738356162593) (lf 9372062987713613070400) (lf 35738356162593) (lf 35738356162593)) (node (lf 58830516477995) (lf 134701583302698) (lf 58830516477995) (lf 58830516477995)) (node (lf 3375481) (lf 999900282278887444) (lf 3375481) (lf 3375481))) (node (node (lf 8338730055520019054755) (lf 9150620983040286703660) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14564270279) (lf 1144039658134208598) (lf 14564270279) (lf 14564270279)) (node (lf 16712130791) (lf 5460866824533992112136) (lf 16712130791) (lf 16712130791)) (node (lf 1144008872681259052) (lf 7969741122048971030554) (lf 1144008872681259052) (lf 1144008872681259052)))) (node (node (node (lf 79791760605864921497911300) (lf 7822194192156302082076) (lf 891813892429758502) (lf 79791760605864921497911300)) (node (lf 12819226791) (lf 17046683754) (lf 12819226791) (lf 12819226791)) (node (lf 1777753) (lf 1130493675819008012) (lf 1777753) (lf 1777753)) (node (lf 3162395) (lf 909801896485978120) (lf 3162395) (lf 3162395))) (node (node (lf 10403111059) (lf 1116987273641295912) (lf 122058139615326) (lf 10403111059)) (node (lf 105016045559963) (lf 9371846811632964010042) (lf 105016045559963) (lf 105016045559963)) (node (lf 7181475939) (lf 137999849668640) (lf 7181475939) (lf 7181475939)) (node (lf 3424597) (lf 828753600296828940) (lf 3424597) (lf 3424597))) (node (node (lf 121506572181645) (lf 109962706092076) (lf 121506572181645) (lf 121506572181645)) (node (lf 13356277955) (lf 1026930672914874440) (lf 13356277955) (lf 13356277955)) (node (lf 13503516619794991923246) (lf 138002265882672) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3383707) (lf 82466593570838) (lf 3383707) (lf 3383707))) (node (node (lf 56628540153895) (lf 139650191573046) (lf 56628540153895) (lf 56628540153895)) (node (lf 99740291233317385788735498) (lf 1144040757645852762) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1007723) (lf 666607513789169672) (lf 1007723) (lf 1007723)) (node (lf 15301640203) (lf 999889283538255904) (lf 15301640203) (lf 15301640203))))) (node (node (node (node (lf 1597573) (lf 1116994971498381370) (lf 999907975236206624) (lf 1597573)) (node (lf 58827831877675) (lf 139650862661696) (lf 58827831877675) (lf 58827831877675)) (node (lf 14966972619) (lf 137997837049864) (lf 14966972619) (lf 14966972619)) (node (lf 14093884496544902398014) (lf 828747002958528520) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 774698310208405636) (lf 8264961085922410414108) (lf 855785095679164458) (lf 774698310208405636)) (node (lf 1499191) (lf 8412616117599299239990) (lf 1499191) (lf 1499191)) (node (lf 16711885001) (lf 134702523645972) (lf 16711885001) (lf 16711885001)) (node (lf 3162411) (lf 7453376393276635529224) (lf 3162411) (lf 3162411))) (node (node (lf 10256777044239291965446) (lf 954865381221548072) (lf 972886378545872966) (lf 10256777044239291965446)) (node (lf 69823350956091) (lf 900825484362317888) (lf 69823350956091) (lf 69823350956091)) (node (lf 61029808365639) (lf 137999715532836) (lf 61029808365639) (lf 61029808365639)) (node (lf 3490145) (lf 7969876222341210996748) (lf 3490145) (lf 3490145))) (node (node (lf 14966579355) (lf 8486367059599694495788) (lf 14966579355) (lf 14966579355)) (node (lf 1026930679425286276) (lf 1144030862041071700) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 2023651) (lf 1130522266477199422) (lf 2023651) (lf 2023651)) (node (lf 1144000076588236828) (lf 972859988790083606) (lf 1144000076588236828) (lf 1144000076588236828)))) (node (node (node (lf 1409392645) (lf 123154362794070) (lf 972867685371478052) (lf 1409392645)) (node (lf 26941055131661) (lf 136353669906516) (lf 26941055131661) (lf 26941055131661)) (node (lf 14295916691) (lf 134699301470216) (lf 14295916691) (lf 14295916691)) (node (lf 3482023) (lf 6125057697579801018376) (lf 3482023) (lf 3482023))) (node (node (lf 1302667) (lf 7822320292945868685340) (lf 891817184522125360) (lf 1302667)) (node (lf 101717107859607) (lf 1116992771199811638) (lf 101717107859607) (lf 101717107859607)) (node (lf 69825498701915) (lf 137998776008726) (lf 69825498701915) (lf 69825498701915)) (node (lf 3473723) (lf 7010429357724455305228) (lf 3473723) (lf 3473723))) (node (node (lf 101165137297544) (lf 1008922871206674472) (lf 101165137297544) (lf 101165137297544)) (node (lf 140200551866551) (lf 105560230543424) (lf 140200551866551) (lf 140200551866551)) (node (lf 1892553) (lf 1130507971215212582) (lf 1892553) (lf 1892553)) (node (lf 3457387) (lf 855765297221861396) (lf 3457387) (lf 3457387))) (node (node (lf 2886000675) (lf 1144008871808516140) (lf 2886000675) (lf 2886000675)) (node (lf 1035941177416278150) (lf 125351037190230) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 2023543) (lf 138001997742150) (lf 2023543) (lf 2023543)) (node (lf 136348502523944) (lf 738675003700281370) (lf 136348502523944) (lf 136348502523944)))) (node (node (node (lf 1105927) (lf 139647305891946) (lf 8191327236412815376420) (lf 1105927)) (node (lf 3288719403) (lf 126458870415456) (lf 3288719403) (lf 3288719403)) (node (lf 9002984002601856041108) (lf 1103500665089097736) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3244303) (lf 7969741112153366380552) (lf 3244303) (lf 3244303))) (node (node (lf 3288604689) (lf 1026906484061798428) (lf 891820490707484740) (lf 3288604689)) (node (lf 136902151184567) (lf 864793389076840506) (lf 136902151184567) (lf 136902151184567)) (node (lf 139652943691934) (lf 137999044444186) (lf 139652943691934) (lf 139652943691934)) (node (lf 3293511) (lf 7231817308207136849932) (lf 3293511) (lf 3293511))) (node (node (lf 837755303000948874) (lf 139646433181736) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 106115691421881) (lf 8412670170690432434248) (lf 106115691421881) (lf 106115691421881)) (node (lf 7315742821) (lf 1130511270018580522) (lf 7315742821) (lf 7315742821)) (node (lf 3473785) (lf 7969876226739257507860) (lf 3473785) (lf 3473785))) (node (node (lf 88255274378863047984037892) (lf 9372062976718496792620) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13490512009) (lf 139646433312854) (lf 13490512009) (lf 13490512009)) (node (lf 16577781943) (lf 6051162634893771505672) (lf 16577781943) (lf 16577781943)) (node (lf 12483387450) (lf 882806692369694746) (lf 12483387450) (lf 12483387450)))) (node (node (node (lf 106507) (lf 774704904928591900) (lf 101166210727974) (lf 106507)) (node (lf 26941055115281) (lf 7822257256844736544822) (lf 26941055115281) (lf 26941055115281)) (node (lf 53332287348809) (lf 134702523580428) (lf 53332287348809) (lf 53332287348809)) (node (lf 3178785) (lf 882806691161735176) (lf 3178785) (lf 3178785))) (node (node (lf 14161240211) (lf 13422362664) (lf 7453376422963449479230) (lf 14161240211)) (node (lf 105015911211163) (lf 1008908577555529786) (lf 105015911211163) (lf 105015911211163)) (node (lf 15504023779) (lf 16443179040) (lf 15504023779) (lf 15504023779)) (node (lf 3359063) (lf 7969741114352389636108) (lf 3359063) (lf 3359063))) (node (node (lf 990895282651873420) (lf 123156845821996) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 13624729795) (lf 8412724213885960978504) (lf 13624729795) (lf 13624729795)) (node (lf 974965) (lf 138003608223792) (lf 974965) (lf 974965)) (node (lf 3506559) (lf 972859988789952534) (lf 3506559) (lf 3506559))) (node (node (lf 88859811120685952419553286) (lf 12482953274) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 113263322349706) (lf 8486529217773582450784) (lf 113263322349706) (lf 113263322349706)) (node (lf 2056379) (lf 7231790284410349322248) (lf 2056379) (lf 2056379)) (node (lf 1106026) (lf 891803990382395424) (lf 1106026) (lf 1106026)))))))
set_option maxRecDepth 524288 in
private def p33324 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x21c303860501c2079c04d802d026e05f4900c19d239147c611091ef1ad2181c30285ff0bfa02ec06080cb04ba09dc6aa8d83047a08fc6998c8d00a6026c0b191f106960d5468b91ff18d2079c09b802d239205f28ffc21301be47ac0d786850c721ac414451f1817603048f78d690442360c11e8d33047e3234029809b04ee35540df825d01960a7c15d91f119a947ee03281fb0d1618bc32280dd23d647dc0018072a3e3014c0f3802d239233bc0c780ed23e247dc09b8c68a3ef0194109811b03f647d633887430d2147c6303860502f9477608d807311cf19ac3e5c7630c89199e340834d8eca199a110cd951b061f2c110834d0bfe17f40f48d33041e35548ee82b906a51f2e47387caa3bb08841a682771aaa360c10781e91a651f2e3e580b9034a06840ce8dd519aa47746e5917d1b7e11c44db51ef8bfe476604591eea39f039c07691cea2c702348b148ef8c761a4a473c0bf019a06940ce8dd519de088e25391f4844317f447c88ef044206948ec8dd4844323d42ff88e70f4e47c46b4822104460d344c0855f09ee1e843d288ef0bfa23e48f6831923ee0d2c1a7829f04ee35546c181fb0d1e18dc32f91fb016647f606f8d16a3f717cc43d83f50c4215648fcc7790e771dac39d51f786aa23d42ff88e70f4e47c46b482210f421e9447791ed1a2e360c06f91e308120fd48fac3fb1b9547ce34980b30c76198a8f2c5ff23c947c62ff91ef84ea08d28f6d1eb1a2d07a60f4801d03dd47ae0c285ff030e06246778cd523d302248f251e7837e07ea8e0c4db1ba9190e26f8dd48a77470466a434d8a76190c1a651e581ee05828f1c28323c302cc35591df8ec6196a8eeccef1a2e476c3038605094e21e40bf817d00a2027a8edc16302ca059c6588c8d1863014404d487b882210346df917d1b95190e2ff85fd018a031c1a9434d869a14ec4ec8c310bfa17cc18c887b04ee35546c1864311ee44e447c4643842631a4321854500f521ee29d85ff0bfa0d4c0d2819d1baa21ec63491db1b06084c10a8d550c7a34ca8edc5fd11f223bc8ecc4c511d921ee6ca8d1719de37543038605027a04dc6e884f3196205f4271816510f527662ff85fd13af02e405d83528fa301b413b863d838a08121a6c34d0a7718f429d85ef1b2918fe0368277038a081a31ec5450c7e17f44ef89db0a7617cc18c87d118d223dc29c89d709f217244ec87350c7a1dec30e49d9a3b214a23e8c7d10c86181c2ff85fd13b118fe29d84770bfa17cc18c91d10c7e17144df49d980f604f405c89ab81761f561b4834e8c8716942cb804d009e146a31fc3190be614ec23b91d10bfa15144d589dd0faa17943ab875f0c8618fc39886e50a7223e44ec84f90a52476463485a50b2e0f4c072838b00f6013428d51d98426360a8e8c5c10c3a44de89b85e48a7714ec2a191d113b5475e03783770779475600f803103cd474629d85451ba217f44d489df0a72275c2e484f923a21dec31e87350a4e0f241e28c691b66474e027914ea3a317f44ef85f3063218728e7d1c919dd473630e91cb8eea190c3b3c7670c0514ee8e0853aa39317fc8e3c08902c114ee18c853aa38b108426f453b99aa374461885fd0be644e44ee91c5135614ec4ec84f90b86179c3ab86430e62149c23489bea38b17f46e88483137d44e62e09138a3870ae46ca51c1857636521a6c5ff0bfa0d2c1718d9486970d34065834a8d7303341a746418c821ae20e8c1cf03a216c28dfc5d5237b12648ddc5b905c617c28dcc5c30bc946de2e0919ea36b18f43ad85e4a3671d6c31e86d106b146c62e783af08e546be2ec85b905be17c28d6c1c9006546ae32186cca353139c2db84350e3a1bdc22451a78b9a187a8d2c6cd0d6b1ddc35a51a389ca1bd43b5871aa34304440be519f8bea187a8cec63d0da1466e23f83af223d46660fb82ac8e9f1d3c2c946f78eba1bda8cbc5fd0baa189a8cac6f30e131ddc384519388e61bcc37fc7770dfd4646189860ea31f09d4118518d84e608ca8c5c5e5231313948c3c75b0eba1c728c2c5cd06420ab28c1c5b708f610d42235181803600bc1ce4f1f9e3e091c862517f860645dc04581c704ea08ca8bec08d083a0dfc1ff517b850a45e634587630d550c1e2ff830d060d45de2ff8306a2eb02e405e84d68d871d8c36151738bfa45c6188860ea2df01bc1dc516d8dba45ae3a186708a5b0eec29685310b61144e2da851322d3180c394875d0ed907260e481cb0b61459e037841d077145960468c6522c7107c1ff516181ea11028afc06922bb0fb403d515b8b7217542f851598bfa17fc58d514d80d245328abc4ed0c1d455662e84a718c9454e046837907f1454620c84d980de0f541bb83ba89ab136406684d4a29f01a4072914d87ca01ea8a5c06908320f6c1dd43f9882e0fe28a4c60306b21da43b586cea28f0c5430751458bf20fcc2b084ab2287180c38491418eee1d9a89fc5b30bce14343ac87278ed61c9a89ec5f907e612c289dc0f501fe05f2215c4230856034289cc5e70c3a44de3ab91358eee1dd2899c0ff02b544c62d9848b0bd517a62d985c70bd110fe21e843f006544be2fd828d06360bc2106c1cd04e60832896c5f9097a10e4255512588fe4492895d12b0902120c590512b963e122c59a512996722d1423f8b24a24f07dc10b45e58b661792892c3af0799) (ReplayFast.packedGroup 6 0x336c674852522fa339a8a0c5930c0645043a551cba396187a929c08524c201940d092591aca17fc2fe819324a602cc8f1865f06aa18dc1a5868f053e07fa930c0df19f1494e0d092591aca129c0c9808500ca21e411d925f0166034c06e80d9189231ec9299254a4bf08ec04280650bfe17f432e865f0c6618dc33c868f03fe07f414f800f13b20d4c0a880c102c6024c0508c7a8d1b1a3492ec7650d4148de91b868ea4b701949245259884248fa92bcd4918ba492406e917aa4ab021c024809aa4a7181c302812b02f9494630386050092012c0c05247882e491a31dc40f082636d2003c68b0d2618bc31d86450dbe001a927c65f0165001e0038076a49b1d5436d524b837208e2924c1bf03f9491e04383faa48b181c2ff85fd0b52167416b83690695490e6ba924186e211c41db523f8bfa137a91ec5ff0102020c66f8d592477472413a9225805a08e290ec275047147960c3818919be479465f5209881e104c903cd7722fa35d243cc08923c914ee8be8dba814b029490c91ef044214ec43c8d5a9983039c076920119b921e611080a50a7609dc30385ff0bfa020c43c836906960d3c14f82cb030a06940ce8cc09adb01cc001811a91f301348af47a18bfa23d447c87a10ae2478a43cc221014a14ec6b647d5811a105c068453ba43247bc13b806d0c0e18142ff85fd05720d4c10280bf019a06140d2819d006206e40e2817f07fe14ec3ea8cfd19be31f468f8d591afe35dc0b384a7048621e23eac06324421f54903921d047a08fc63b520784ca34346428ce91b8e037c0b3841524111f56303860502fe31ec68d8cdd19f2358c6b2824702ce129c43c453b834202fc8f792071979029613b806d014a071491282770442181c2ff85fd0faa06140d281a1033a0da41a5829f0a7548d691c80b29b2748d40594d018eaa19ba29dc0870a7648846b68cc184ca33046808ce100c603b406f811b1b2648e633792378eaa197a91ac6390cc11f5613b86070bfe17f43ea52318166198c14386b38c761aca003c00707694886040808319b9029613b86070bfe17f4052834f06a60ae41b4521799ba063c65e51ff8ec619aa052d1ff0c0e09dc043853b04a601b411080b9030a06940d0819d2442020c1359231014a081410382b9242e0124919c53f00f548c668f8cb919b233cc69880df082a4824917c08702c6059404d8051192d02961108277010e14ec8ff922104d6020c0d081a5030a02e43038253014a33f465f8d7f082a48b46268049013d48260319208a45b018c01d80db245301cc8efc0b323be1912052c22104ee021c29d91ff244206f40ce81a1034a0614066860704a601b411e92252452021c05280df243a0fec686522b88e20482914c26b010648a4355862f0cb6364e6608d9300c61054059522984d60a12913c27700da489615c8204a44309dc03682050572356a33ec7430cf948761358083081e15544e282270d4218cc32e80b301be335c2538d14a42f35b410a8c50a40f00b49008031019a06940d083ff197e32e46598ccb19a608f42aa84a7138947fe3038277010e14ec129801d23fb021c071809e924b17fc2fe821f125215ac49251fb8bfa23d447c856b11e514ee2ff91fa8443181c2ff8221243a021c29d91c104ee094c8fdc1cd047147b61ea839ea38314ec699921d242e35548e0821118d201a4024915ca38347b48e051c3853e0d548bc51c1a382360a31cc6390ce2046a8e0c53b1a6635540dd921d010e088411d86070bfe094c13a8239005a48046778081238247f46ca51c18bfe09d490e80870472008c90b840910f603440d28dd49b2b098403285ff0bfa02cc8f1865f06aa18dc1a5868f053e07ea29dd21d044208ec2ff85fd049e35a46c1808304be14ec0c281a5034206746ea8cd519de345c43d806301be02cc32f86370d1e47046aa8d9523c6479c1aa829f0695365606f821318d236548e192068a77487429d816300a6485c8f5c0870139473e3e5868aa38704dc68b8165196147060368277038a470c1024dd1831e046a29dcd171b0617f48f580df2442033c13b8d5500ca14ec63491fb053e365415d813d19aa37448e7811b0cd618bc33f81b109c2138c8e051fba44209dc6aa8065019e48741108d8301be47ac1278d6904be020c2ff85fd06960d540d7867f0c5e196c059887b0c8514ee90e8221049e35a491082771aaa360c12f85ff0bfa14ec1a5835523fd14ee90e82211b06084c1278d69037e097c14f91fb0a7545e6141917903f5488e3b1868aa443181c2ff85fd06a60d3c90fc2dd06d1487690c8220a4371d9433c52198c0e17fc12b825b011609d490952178442181c2ff80b50176038c12b921584b6484e0e38238a423107c26f46d98ec61b62907c7650cb908861108d94a41b19fc0d8520781da018c90349ab8c0e17fc2fe89aaa41706bc05991df0cfd48162ff91f7811205728edd1db02ce021c64642218442360a8f8c62f0c8a01ca110d1ef1ad2088411e8d33047e3234029808704be47c42ff8d1723d6480c634920502c6026c05c89d902ba0a7c15d82b919de33546aa80ed037e47da902c06101be47ac12f8083240a06940d0819d1baa3354677887b241303b405992078cb6197432f862f0c6618dc33f86790cde06c40a884bd0239481612f85ff0bfa0d4c1a782b906aa47fc6aa520380a6)) (q (ReplayFast.packedGroup 6 0x31028f2d23d23ca35649048c4d044e036c94c4bcb89c6119c25d84f3179548ee91d8d38a50f1de4385c76b0e15331e93e85f3250e469c6638778a50f295c2628a4a998f1dac35e8cc6a4fb17f453b46a39a021a8a936c75d0eb549ae33180b2a4d3338c43c8cc2a457106c26f47038e061c843bf46f58ed61bd28acc2391ab92a6e1aa85ff153648ac8ac4ad58bfe2b528d5c5fd0bfe265c4ee831f13412b565738a9b8bfa2a6c18d832916a92a6e2fe8ad5063e2a6a35dc35923561aea915c3211515187e2e584c10c3d480e6cd840f1b45459604485ff22c947ee0ce8352a2cb08dc11a802d0196472243cc19b10f1349604485ff1a49455604485ff006e00e46408ca31a4b03c40b6815e998f0a3419482f299831ddc3ba91b683df07bc47249ab99ba155467441ef814a07bc69e820f0426349462888f9017226aa264d155187905360a684c919d9325e12f82611a6931c60318d651ac233040cb922a98df1044206927c986317f42ff81a105760d4a431c2151a311f2e078920083df07bc91d4639817202fc61846338c6618e4636816518e118e60b58167192118ce6498cd702d231ca1fcc5fd0bfe0d4c16e834e83df07bc3198639030a4724017808910f2261411091ef0c6e15541fc87a59a1a0624665463982621e82319c1ef01560614130806523de17f42ff8633138a23d44cb89dd04264a1c0a684c9189230f40df91c9044e00b400d802f01ce03c435181eb22ca30dc3aa851918ba18d462b836f008e0052319c1ef030a088413081f100ca47bc2d2859d0c6e155431c87a1239200b400d81e7250e18ca3d0d26b1966061c65a4639844247bc0f786370aaa06142fe85ff057621e41a980cf0c72064c0c384df1a2918e60f885a50b3a30f4674821322fa14dc8fd4637830a33e40c3818919ba21e465e4633a3f614742b9c53722fa495a0f7c7a50426083c11091ef24da07bc62486370c6507be3d2820f24da1e8493482210f96098403291ef026e07bc68d8cb9192e020c0df80e90c7215ca0f7d1ef03de020c03f920318f507be3d2820f24da1e8411087cb04c201948f781ef197a330408d86710e861984059840f08264a0a0f7c04d027a165c30285a7026e117443187a5041e49b43d0926904421f2c13080650c0e17fc0df920303de079c0c18029005a057c2b987430ce24a4c6678c8f0a32331c2228c6f02d621da949c11b01da03a4648457380ca198434880b30ae60802431c7a5041e49b410987a104421f2c03291ef0c0e18142ff8cb519f231044318cf3010604dc64980e9023619ac90181e70ec631cc0c18029005a194401f815f012a05a466b526d81a649bc06f88f919e51e96934822104c207c403285a50b3a47ec47a87a50a6e15c48be91e124da037c94b47a1a4d2088413081f10b4a16742fe85ff053e0d2c1aa929323f623d43d287a10a6e49b406f917d252f155468652938bfe17f414f834b06aa27648f7820f042607cc9499297189223e468d529b844e4a66059920f0d414a5e041826100ca48c414385710d56089c94ac7630d3d4a4e06c926f01be31cc9018cf2a4d317f44c44cad995a49a463d5291834a137a31bc40f082649d2319c0650442099404180b30cbe18dc347865d0c661a840df85ff0bfa089c2aa92750a4a080414f923106aa0d2a941cd6322fa3582317c06504ca02cc32f86370d1e196c31786ab2505365604582750bfe08d411c823b03723652941c5ff0bfa4a0c8f3528f837e1494100528d80ca479c0ff85251ac14a2e3aa868ea513046c65e5287841e084c6214cad848e08fc68d48638c0e181400d8049009a012c900921918e605fc6798c9319ae05a4123820f10c51f2e2ff85fd03420aec1a5835306aa033c13a87cb026249ba3e5c87924421f2c67c887919ba04c409681351892326c6569267250b1a0c940c7550c911f2e43c9285026204b461e928119221f2c9335285826204b409a92810c5e191433f8cad1882499c6494cad8bfa06bc0db816509c232b426d84e3195d4a0603282650bfa196c34580b3081e104c93a8213249215b42b9896ca4eb31748be8c5aa4cf01941099266a477088413280a50bfe17f493f927524764a040d088790576336c1a58cf706aa061c098812d188e3264030816524154a0605283efa47649d465d83ef031233da91dc5ff00fa02040418cdb1a6a067491d527581be33da1f7d281014a32ec031822124fe0994059865b0cbe18bc31b867f0cde0fbc69a8cf724ea018c2ff85fd0236047414f834b06aa06dc27084d51aa211c425e84c11a8e2fec8be85551a910fbe93a80630bfe022c13a82350472486400e8023038e346410a8c4701c201ec1f783df1a9a351c234811ca503029465d8063044249fc13285ff250234d40458275046a08e411d802d19ee480406f818919b602048f05281814a32ec93a8063044249fc13285ff0bfa020c67b80df031202cc32d862f0d564a04941c29f06960d54144528180c6020c0c48d9324ff103c209927d9a9245f46a3527b80c602cc91c8120a4eb039c0769274a4f317f423884df1aa149de3bb86baa4eb480466d5273819a0d4a938c08d07f549be06f80dd188149b68f780d301ba03646248c7b0092027e043809ea4d706240c78cd6a4d308f463b5267807201ca932cd490a4a36d2931c7650ca547868f08284a4c3) (ReplayFast.packedGroup 6 0x196c32f87630eaa19fc33792c506ae35fa96dc19f25b2371c8be8dbb0826375296cc40f1ba9492e925819f053e07c46a8923d1aca05240ae80cd0196031405f820500620ffc6ea85551b8d492e0f8819d030a033406580bf00c217fc92592ad1a7e33dc6378d431a6a459411c823b0062071c1ff8d191a92021469c835704c608548f14d4383e231bc0ce8d3f255a05240ae818500c2020c13480b30cbe1d5436d8d43259b35242aa8d54a58700dc01c8c791a4a32626a1c1f118de205406680bf00c245f41ff8d4706d60de423883b3078e350a925d2c7247a20540ce924b0db61b743aa87430cbe19c49668d5d25864b561358da2a59b492c36d87550cbe48f40c2806125aa33e406d92cd010a02cc96bc2711ad14b5692586db0eaa197c0c2806100e2020c13492bf01654b4e1ab8288a497492c966d23d053e20540ce8185019a032c06280bf00c217f42ff8205041600b4018815f07fe058c6868d9b1ac6036c04182690166196c3b1867f0a6a06bc6da8321063611c4581524ba47a0a7c40a814902ba032c062806124961554105851d0a6a49046b0463d8196031431e524b853e205406580c500c2082c28e92410a6a36fa560c3c70769205643c81f1197648f465e814902ba033405f8cd50aaa0fec665480d819602fc2ff91e703f6492c65e41f190f206745608cc304da32d406d88150b5216740f882db00c2181c1b28cbf04260d5c40692cc958301c456092bf81b649bc67e4ac1902a21e40ce85a90b3a07c416d814902ba067c0c280cb00c22b0410982111ade35fc67e8d1f257e1d0c3388685259e2a0c9624ac1902a0614560826d1ad9477606580bf0bfe479c0fd924b19f135b603086730e2a1a4c0fd800f000a4772339c0610c9a19cc6b652c7882a21ea91bd23703fd2b0640a8879033a16a42ce81f105b6067c0c280bf00c217f42ff91551a06368406d80730c8a192432587630eaa1d0c3358683259e046c08f8ac101ce13049634a838bfa17fc560831f15054b46686917d1a154b3e3428671030a02fc03085ff0236047c07384bd258f057c0b181b0a58b061405f80610bfe046c0d780e7258920560ce8815054a4b1c1098d6e902b067443c80610c0e17f42ff8cb51986036c13683652582084c1ab92cd102a0ca441652cd90f232d40ce8cc306ae067c66992c9030a4b2e059865b0ec61aac14452c9881a1044665917d19914b1e0ce8061054a455468180db00e619143b1865b0cd64b0c1308d6ea58b058c0af52c3833a340c06d819f1b42061403092c3194603a408e84711b3245f46cd8085081a02ca961c19d1a06036c0cf8da1030a033405f80611a4a320403f80b3081a0fec6cd52c19ade0a9465f52bf84ce06fc04186610d2202cc100856d10f6375295eca9b15cd483e00a80b3241e18c268fc5ff1a3e3564909c08b24254aee1ff8d76a573071c12b46e18d961b8295bc053049e071c0f352b38cba02ca956c0db19ed4a7607580e919b621e465d527d9ab20bb46b7523d81164a9a8f2d285035d33860e292268eeb018406a809500ea4a0432a475b81da046a368c2ed04491a8e21c84bd09591a6e25e8c04842f020c112415d8f424adc3ad8cc7253a07b443c85a90b3a057406280cb033a0b6c29c820682bb1e8495b8cc7121a01c493e92b319c24ab42d9823b10f2022403086070c0a16a42ce85f30bfe05748e480f10306093c04b821705b60c641fc913904ba48ec109923d1ab206fc8f24217a5664adc4868cc70f421b4493e8607011217fc0ae8605239203c40c1824f01ce01c467082dd255a4a5c50d875f0e921a6c11d8879053e01840f882b9042e037413d8775196a33e46818083032a0c7c08d86a304511dd694b87570eee1dd42d985f306ae49a46ae9139236e062408d8083082a48d294cd29901654a5e2d99296a56f1e8443c92b30112331c03886070b52167467092b705b64a9c12952b78c0e06741fc827504a54ace36887a1198e243403892b319c20b7495b82b91a32084c68f52b79a4e46ac68f827d14354ad68e480f103054ace3d08cc70eb6079c94ec8790b52167401681c524020b6a8cec27d06b91d6e04486070c0a17fc00d805700a64a7234cd19d0d311b4693e92ad0b66243410a87a1198e01c42ff92970eb61d743688ce105ba281c50d831f06b14ac6303825aa55b1e84663807119c20b8453a52a78bfe4a9a670c8790b52167409f87cb05a91af63b586bc966f018406d8189035e046c68086828f431e846488b37256230f259bc90d198e1e846488cd719be084c6708cdb05ba04ec09682b91966338c9568357166d4ac609b8ce0884717f426a842309bd2f2e3028bcaa55f01bc20c86a586ee0ee232cc6a50e2a1962956c06d19d6119c2348ced19ce1084955c53525270f641df47a199be181c302810302fa224c66b86070c0a040c0be8cc719c20b7431980870f42286c1ab8ce30576050402480e101391e86081863319ae037c6638ce1053e243409a813d19661e8461e806325260854109866b19b2336c3b18053057207143558ce303ce098c1ab823b050d4aa693686d0a54f07341398238a54b138426a52a38bce4a8630187590ed61da294fc01b00924a760c1815ea5331d0c3304cc793e64a6466385fd065229da94cc5ff140d331e2ff8a07198e27ca94bc5c10bcd48f667e821311f2))) (q (q (ReplayFast.packedGroup 6 0x1a460f8869119ad32662fe85ff1232244e18f89128d230a94136818500c21d6c33887430d224774549c21319f92a0e337875a8cd70c7467b46578bfa17fc541831b06422c2a1f7c5fd0bfe2a4c5a1832915bd0c7632b831d0cd6045c1f78d3899230ddc22b839c8cd7069406d81f1030a033405f806122aa32bc33586830d0a1d543a186350c9219bc34786610d623244039821303ea07cc66f8d7f010203b40598015081a0dac95d4c9181b6061406680610002000c08e8c91042607d46bf80b3081a49c46bb4c9181b6033406580c500c201e41e18c911a3e35fc133924908e214741df8d749923036c904466ba2aa036c0c28061035e058c648866b0ce21d8c3a186450d56198464c8073006a00dc675920984c20a22675c0b9017e027463e4c9981b607c40c28061042607d466f8081241132460c280db035e06dc2ff85fd22aa0a7c1a5860706d206940f88c910426337c6bf816509c6327409d8d7a9923061406d81af02c606dc65785ff0bfa455414f834b0c0e0da40d281f1017202fc0308c9101da059c08e8c99191634c4029809c992333b42718c9919d60474074813b192132be2ff80db03e2061406580bf00c2084463786450c921d8c3aa866b0d061abc0db81af195e337c1308283047608f411a8cdc995f058c0d2818501da05940b3811d193235fc6458caf04c20a0c11d8638993317f425e84c112bd31be0308211007601ca32bc65718de455232bcc6f022e07c40d3831d01b606140308cdb1a7e03b43ad8657166e19bc63c816302ca1d5464c86c50c724b7c69a8269257f0bb41954c6f822e07c40d3831d01b631bc66d8d3f0cae31e495f816302ca326431c92df03e2336c69f8d3504d208ec040818500c234e46aa927f24614b7e11d8061049e34e468c8263042a00ec1418073258b4a0435752bf83e2336c18e80db030a032c05f85ff035e4a74342832505da1d0c69a86b1047208d40e3823b1a72346410a82828caf07c466d8081063a036c0c280cb017e17fc0b381af253a1a1417687431a6a195c11a823b006e025294ec0ed01024afc0a74c6f8c0e31bc1b292c498df0a94637431d8bfa17fc1aa831d053e0d2c94e82a5258a31be35281f1022e069c2fe92df09aa138463752df817202fc01a8037013a3202637c1f119c6036c0c2806100ea19243aa868318de06c28acc0cb017e17fc0dc81bf22b11a9608b81f1034e17f41e186a51b2e0f2c6cf92db89de1352352c1f119c603b408b81a701b6061406680b900c21a9408e866b0ec619fc63781b1259f13842184c6f817202fc0b28167194631bc64046a5819a03142fe84d509de367c23486a51b314b160f885ff0bfa0a7c1a582a519c603b408b81a701b6061406680c500c2058c96781b10d061d54324866f258a04741e184d509de367c23483cb1b321a946cb52cf83e217fc2fe829f0696045c95281a6a58b17fc2fe829f0696045c06d806100f2084c96052bf8bfa19e43b28681254a06c294ec3550bfe17f418e829f0696036c0f8818500c2181c3028cdb1a7e0204076831b064234f494e816302fa053c088813b0cf619e457e8d4d0eaa1d943378681023a11e40d8529d83e2336c05c80bf0bfa17fc455816502ce326463c8c6f80a2027218ec0db03e20614030831d22aa336c040875b0cd619c43b187430c8a198463780b3253a346401d8073042a34e294ec0db017202fc030929d00e600d401b8c79013634e41278c96a53b09ec69c4c6f98de35440d2929d1a7d4ab606d821304c235b28aac0db030a01848aa80810eb619ac33887630e86191433092ad042608440c280cb1a3e099c904c0b3102b48246c1431d863a45540408061030a45543ad866b0ec619149568211042619bc3aa867b01da058c065881502a2053c2538d1f1afe08740d2927ca55b036c0c280cb00c235b4039826104ce00ec68f515581b607c40c291551ada492e1308cdea2ab07c41098cde902b033405f83fb102a350e1098d76902b036c0c28d6d04da09bc8e08d9a8ca7033405f83fa863b07c40b180db022e061406680bf00c2336c04080ed0eb619c433787430eaa198433d814f02a20c741fd8d48863b02040c285a90b3a129c6a881a505b634fc54d831d07ea02ca0f8c185019a032c05f85ff033a067c0f888152496194c69f8d5119ee350c69a9165047208ec016803102be0ffc0b18d49010a455494ec3571a71455696192ad035e2cdc342929d0e86326432b8d25012a31e2329d23d25b645549638652a2ab020c03f808518f6491c6b14653a47a06740c280610ca6357467c80db257e455405952bfa47a4b5a8aac815247a33e406d819d1aba492c32d865f0ec61d5433f866f258a0d5c6ac465398e6492c40a819d030a0184329800322aa046c13492348ca731cc9258815033a061405f80610bfe194c0af80e7023619c43a1866125bd31ce03892be8ca701c495f819d25ba058c96d924b102a05240ae818500c202cc32d865f0cc231cc3b187550e86194c33f866f0d8e08fc10f811f19fa35bc0d884c1065d31ce9258815030a01842fe865b0cbe19843b187550e8619fc337811b023e03a463992cf0362130452d4c7398e63494649465381aa06740c28061012a194c3b2865d25bf02cc96ec26925a94b6e91e924b102a067c0ce818500c2368468a8d6501b6020c13492db0166) (ReplayFast.packedGroup 6 0x88c91e9221034e3564134818500c202cc33087430d8e197c3aa866f03e2069c66f8223247a35641768185019a032c06280bf00c2181c6c18cfd065e35fc0d18cbf01da046c94e829f02c605940b38c9d18fa18f41298638865f48f46ac826905da17f42ff861916160cbc253829f1aee0ffc0188204834f069c11180a51a061924111923d014a154c0d381f12442061403086070bfa17fc68b92090166197c66b8cf906ca1d541768ae915ce1b6c2aa86a48d2300ec10a80728c93069c68b806103e2088c0d380a5247a154c6819221030a192467c8555241202cc32f87550db61a943488cd68d4b482406680bf00c215ac686917d07fe342c1b58379076a0f1c683469185da069c0f88223247a48840c28061016619843a186c7065e0a7c91e86070bfa17fc31e8cf304a608f44cc42a985520a8c8a04649a4421e8467c818505da192435087650cba482405946498bfe08a413e8926848309048a041a783e2088c91e9221030a032c06280610c0e069c05283650aa6192411d825304ae07149238207040a14d414f863b016648c432f83570eaa338c54186908c7718ec6df840b1b951a466d081a3198519260f88223247a48840c280610c0e1814324880d0d22068c047803702fe20b411f887b19c6330c35281670ee921ee2fe85ff06ae15348d59231134615c4677482d8c0e18140f8808f02fe068c111923d030a17f466e8d5d197a059c1ab80ed253a2cdc19488bc8c93018401d821500e619243aa86af050a4b4c11e8d5c8d23088c91e81f1030a02e440681a30d2232e46938cd918ee48bc68d82ed25391a4611180cb018a1a42406c0cb018a1a44698466b8cb602ca2a6c35705da26320d3d2c7097607c4111923d2442061406580c500c202940d38553016619843a186c70a9a08543358357246208ec3488d3319b2346c30c82ed06591a460e282070a7207a2335c66b1a4d1536059865b0ec61aac91e854d25a6071410282bf1b0919ae6c282bf0c79154e96e82631ab9153605991e10cb61d8c35592d31aba08f469344a5a44233740df865286e747c432d431d881a10446cd917d1b31088e18e81a104460a9e153826f04e234fa153cd5504da368a111cc73063a068433581f1030a032c05f80610bfe0a9c6aa8cef1a2e368c6ea887b010202cc32d87630c8a088c6b48239038e31bc699422383e233bc040818500c221ec059865d0eca1a8433c80cd017202fc17681bf044a08ec8ed822302a50a9e639831d034219ac0f882a71aa2368467683731aca0bb4252840f082614ee29d8dc6894b0dcc6b281bf03e233b40408185019a02fc03080b30cba197c3b287550d421b6c11585551b8e45f41ff8dbb06d60de42928ac11b5d0dce0f88ced0102061406680cb018a02fc03085ff047200c40dc81c707fe34c46e382110076103c32980b30a3a149432d8dbb0ec60fea153cc73063a06840c280610c0e17f420a8365054e129404080b30cbe1d5436d83730a9a33dc69f8d491a7218642a9461386ae2d0a2a6c0cb0c26153410982111a3d184e30381a106ca032c05f85fd0bfe06e40dd91590472347c30c8cf91ac6154e1ab84a71685153620a818500c20204059865f0eaa1a3c30381a106ca194c0fd8525053e184c30c854d0aa6343425386568c27147406680cb018a02fc2ff8d991aba08e401883c08a9b18642a983570a9a195a2a9c081082a17f45a18ceb0a9b129c6bb44a58c0e0c740d08365082a07c40c285fd19b6338c66b8cdf0c32084c1ab882d19d50a9e18e81a1082a07c40c28083054e336c6718cd719be084c1ab8cea87f719146574373819a032c05f80610bfe0fc41ff803106d60de411c8d5f1a6a0dcc94142a7882a31cc0c28061010202cc33087430d8e19743b286eb0d420c740d080cd017e0fec15343738a4a2b02153c081082a06142f985fd0bfe0a9c69f91591856366c2538555160e089c5fd83f705de184c1b942a78be617f42ff861905da2c2c1978b1b094e12942a9854d1a9230b415382a122810dd62aa8b06863b19ac18e81f1030a032c05f80610bfe32cc65d8cd301021a449648375197a08e401881c71972084466a826f101a194c06e8cbe901b0334062851d0a4a0f046644653a3e607f21bac31d19aa0c7465d82670cd6334c964869103e232cc0408c21030a01842f985fd0bfe194c66584a70aaa2fec583861305de32d406d80b30cba1d9435086eb044e0fdc1b9c56906e60dd48a0466b863a068c65d866b042632fa335c31d034632ec0d28cc3196a16a42ce82db0cd62a6c32b869103e232cc040826d01b606140668061101a1a4c38a866301660fd49388cca901b09b42fe85ff03f60c6c19089288cd70c740d18cbb0d220694661826d0b52167416d80610cd607f465f81f11966020466181850c0e0d9456a8cd50ada33aa348c0cb017e17fc0dc81bf047232f2335c061063a068c0d28cc303e232cc65d8cb501b619ac136868b0ec61aac14492c08cd709b40c280cb017e17fc406868b0d1e1d8c3aa86ab0d8a0cac1768cbd046a08ec1418cbe863b0c74335869115254826207841325a1477611d823495270c745498d02a2ab15546ae4ceb84de018406e92ca95270c746758d150cd62a4c0f88cd70102061467e80dd1a2e33f420a8d950c5e33e2675c1a51a0532be1dd83c300ed1d363b5874d0b25)) (q (ReplayFast.packedGroup 6 0x196c3b186451b7e4aec68fc07707860efa309c3fb0a46053430385fd1ad21a4c1ba861906ca184c67c4b7d811602cc32d87630d5617fc6a68653053e06e432b823704760a0a582c08b0a4617fc68f43fb9aea020403082a70166197c3aa868f0cba1d9435086790cb61d8c3228523074e2df41fd82ed1a7e31c4109852524910fee2ce85a50a6e053404085fd0bfe2c1c585881702aa054c582800f01d6058c2b5822519620fec11d823f00b232348e0c0e301352df61538d750a46020403085ff16fa34fc6ae8c710426022c2928bf78ca606e411b823b23c12df60a6859d0b4a0e9c29b8d750102018415380b30cc21d0c38985230bfa2fdc6aa8d350d2225b45be8d508d23033c3484bf7829a16742d283a70a6e35d40408061054e02cc32f87550d1e196c3b186ab0a4617fc1098bf701164784144823b0cae08dc14f81b903f52fde1d385fd0bfe35a49468525160a0ca45fb4d1f8472347c11a4d758322061c6814d1f837208ec94e4523829a069c2918d831a3e35d49038419178e35642aa8a56978f09d45e34d1f814a34e46c186070b4a16742ff83a70a4a14dc5f98b0512b2084468f821d0aaa087c6bb89c3248e095a68fcd5904ea347a291c08100c235bc0c88d8304e202cc33187150e8a148c6ba841900de35bc6c1827112da35fc610c6190af60f6428e83be8a4735bc0c8808100c2360c13880b30cba1d94375814d034e17f4949923d1ab230848e083c91b5e148c6bd52938d264a4a642c21319094aee0408061016619743b28679029a00d40018005006e054494e8c8d02c608ec051529d81020184059865f0eaa1a3c0a6821323c607ec14f8656a5270e9c2ce85a50a6e17f46b78d391b0635fc30c852517ed3086040806125ba02cc32e87650cf2196c3b18645043a053493e8c20a47735fc2388cbea46f1b841d9409d82c602728e0cd6f23e6360a616c2a7185a47028bcc0cf018617fc11c8235037208ec8bc522f992e099c69c51f1a4b234c28edc41b23b647c490491f306e9482620c8d98a3e717f42ff82ed0c322c2a8f8c4191b7d476e20c8d60a2b30bac8aac5510a9645021bac5ff1b7635946ea917d05da0dd46e34db389be36be0a680811baa359463b8dc71b470dc41974d5f88e20472150c2a11ac9353691b80b29a87022c8aa88509a631024938863a9a5b059c0f84b7d8c3233ac5fb8465075e35341f48b7c9a4f1d943754c219842055268dc0610166196c3b1864500ee00143294d1980b60e7a675c619099d330e01783fc997302cc91c811c995f02341ff4c2d84ca09bc69c4a8b8aaa2a2a0e0c191010207024b6c1a7247d0536349814c924f069c2fe91c51a8d1a46045865b0ec6191403085ff0472071c3488d188d27069c317c5fd2455148e20d84ef09b514861528d6c865b098c1368d38838303b4152927a829b31dc196814d01ba35fa0a6c32d1baa371c20781c11b420a846b28555029a02946a8414d865a37541508d65010205242fe85ff1afe084c4b6862f029a249a150c081034e01842fe85ff01164a9c13a8d5104720d4c13781b9038e0a7c698821103f61a4c38a8663185a02ca0e0c32d1baa103c0408061032209c4059865d0eca1a84150923d03823592150c32d1baa103c040819100c209c4059865d0eca1a846a882a11aca155417681bf04550a861968d511baa103c040819100c212a46bf8213011609c4059865f0eaa1a3c61785f30bfe478411d82370372071c32981fb1a62148c29082a104924502642d23b1a790cb61968c77882e49c2638c2211b4530c633781a70bfa17fc1a9829f18e232f46188d5a87f701846aa8dbf1b0636cc109803d078e01da1b9c5250af50cb625392c7032602046e5837318ee358c1968d9b04ee32bc642432d894e31dc6b1837304ba372c96381930102018417686191aee037405986610e861b1c1fd832c98ef4b1c040819306e6097403084a71aee037406092a71b9609d46cd8619019e031c4d5851d252649924d5c0b30cc61c543a2857a86e7129c6e583731ac609ac9638193010201844d58caf016526ae2538dcb06e6358c1358193034e01842fe85ff0cbe1d54337868f1972366c1a9829f18ee26ac6a44cb98cc21d0c3638dcb04d6064c1768619065a35dc1fdc3571a190dce2538dcb258e064c0408caf06e60fea657c0dd1aed32166a48d7718fb084c31743fb80c217fc04592a70472352401180310372071c1378d2d0166084401d865b0ca61d8c28e83fb24c931de0308d4323cd0dce06184a71b964b1c0c9808100c217fc95382391a92071c1378d2d0166084401d8372985b061c68a49ab85961d6c4d54ac1958202ca615c2130ca52f1e2ff808b0472008c5e3454d990a095c11f854c978f181c2ff808b046a08e406881c7178d3086001807483df08f40f74bc781c6096a560c65f250201da549cdd508e23352541c5fd1aba32f46b28d6908e218645e341a798e6069a114c6650165070617685f30bfa17fc2aa84a709522c6c114822b185e18540e049ab99a6129c665499999aa103c665487ba506103c6b4482d83864b546ae480d80c20472352c53903d919260ae863d935633ba31ccc85191a129c197c55507ed088e175914083e317f430c84a711a9070e13492d6834f088c0d381c3014a35ba0e1c1a7102a07c20e0c1c3038215a48a041f183e2) (q (ReplayFast.packedGroup 6 0x1d41e185350779054e1fd80b1034e17f4153868f10f2054c0ca814d238a33220a9c3fb054e1a3c639887902a6205c9034153854e0fec347808910f231cc2ff81a702c200b4073815301620574309821d0a76205420783f5054114ee8b2823b010a17fc04481a702c2039c902816318e621e403080b30cb6197c3b187550ca21914337853b0cae4b0c04a8c7900e6093c4314657810a248a29dc061197e14ec69c46138cae25b4309468f8162069c677864919be33a46738cdb010a103c347925902991a3e06e80610166196c3b186450d56084c06e808b0bfe1a3c01682370d2708ec142468f80de022c058806118de01cc66c8035007a071c019837719c90fee058815d07f648f4324887918e615cc0e186930d1d1a461ab81ae8d1f19242ff8089034e05840738879074e18ec058815d00c21a3c04280b30cbe1d5433785530d221554549811c8d2301846af8d648aa7154c66a468f80c2358c6658dc7010611c465c46799aee35642aa8d8287f702c41fd814d08361a3a1fdc2a710f617fc04481a702c2039c016887918e617f40a984df054e21ec044887918e617fc0d38161005a039c0a983a70c76018442280b30cbe1d543378691054e21ec43c88450bfe02240d3816101ce16a42ce82db18e60e9c31d83fb0cf24594491c23b124521162ce83a70b4a14dc0428dcb1996371c93284711089248e109806123c119e66bb92c1197e48ec042927a87f721ec044887918e617fc0d38161005a039c0a983a70c76018433c83fb0c2635dc04181bf24ca30aa0a9c5ff019e08e40a9487b874e16742d28537016233bc66d85250162337c10985fd0d2633b430c89688dd71bac66444a38946450240bcd4919961bae10985208d1f02c40d385fd09be053233cc3710816021419685ff0112069c0b080e710f20184059865b0cba197c3b187650eaa1914318866f0d1e198c33c8691997649e408e46798bfe02240d3816101e2039c43c8061037e005401c8c9d191e084c15291e68cc717fc04481a702c203c46ac8c9b24ce34d232bc5ff0112069c0b080e710f202c40ae8061010a103c2aa8d35197a0a9408d86710e86198405980db19f1184e058814d0bfe02240d3816101ce21e40308d691baa184c04192c70ce21d0c33080b301b6345a324c0b10c91148e65e8b3719f10fee2ce85a5074e14dc6b2852307f518e61528d9282a71024058815d00c2054c04180b30cbe1d5433786130aaa352429d8cca8c27018466a853b1aa9054e20480cf018601840a98d35197a021415280b324724a222b9c19519aa332c2a9c555197914ee152811a8a4735a42928d3487f717f46b48d35197a18641528ad2865f1b6432241538162069c2ff8ce91ac648940b0414d832a0664669887919d902c6639814d034e054c20480b107f608840528815082649fc5e3887b04260cba1fdc153029a181c2fe85ff07f6205429182ed160e2c2c2b883651a2e0d5c56f452382a6480c8be8d3088d7137c6d043ef8cae0fba1fdc153029a069c96388150542104c20791f10a750dd61ab83ee8543181c6388d6901164a9c6aa83651a2e084c1ab892a82a7053429181530442029461682a1190a0cbe03080710b4a16742fe85ff1246257c4ad856b043e15542b989588543054c0528c2d0442148c0a680810292069c03085a50b3a17f41508bc71a6a084c4af895b0ad6256429b83a72506494c90b80b324be4782150c153014a30b4110808100c2106c19780b303260a82197c1a70bfa054c2ff80cf06a60a7c1a783550a46106420d80a5185a197c3aa8c310d220896030821322f1054e291814d0102069c0308d7507f648f42a980b30cba1d9433c86a10dd611ac309815318e236648be8d9b1a8615541978011002605441138163047608fc64080e30141054e8ed85531aea02042ff82ed160e205c0aa8153001e03ac0b18225047608fc11e92710c7247cc2aa837524b236d2309c46b1aea0204030852307f648f42a980b30cba1d94375814d0c2631c46d18c771b35184e2358d750102018429183fb247a154c059865d0eca1bac3508679029a069c2fe85ff05da205c0aa81530022003c0758163044a08ec11f823d0c2618e48f98db28c7332c46468d3300ae4702309c5ff029a0bb440b85fd1616020405e841b082e36bc31c8619013632c402b8d3288d70fec91e814d1ab611ac8ed8d6108df01b4955446b88d60fec91e8d5d029a069c303846f0cae0d941f7446fa47a17f415f84df150511ae1fd923d184e35746b48d75010201842918553016619843a187130cba1d94375814d0be617f42ff841b082e36bc6b18ceb0c3211bc2358b0b22b22fea1fdcd750a4605340408061054e02cc32d865d0cbe1d8c3b287550c8a19e4375868f07f6184c3318d991a7e31c48be82131b364924197851d06de45446cb4663829a08748ed85ff05da2c1c93892cd1aea02040a682ed02aa000c030821300e5184e1fd8d750102018415380b30cb61d8c32285230c2636649048d3f1aba01bc109866322a2365c01e8d1e8cc7022c2ff851d17ed184e1fd8d750102018415380b30cc61c543a286131aaa351c493806f083230846a8461387f635d40408061054e02cc32d87630d56148c0a685fd0426184c0458b0516fa031c067851d251a257c2ff856b160e0c7c144528d8a46084c04080610166) (ReplayFast.packedGroup 6 0x477491841c185d2032c05f860706ca16a42ce85ff03e212ec0d182db038208d42b9824f054233dc6118cfd1a2e32d467982a5041e326411142a1847616a42ce82db07de12a41968191010217cc150835701be2b541fa836b0aa2152c2358c2519760aa4111446b80ca48c21b5cd551a66019410791e2854316a42ce82db07de12a469c8c291b064b0411191451535088e1f784a90be617f42ff82a115a907062d4859d05b6181c1b2832d0bfe11ac0e08cf719f2345c65a82a506d507061f784a9032202042f985fd0bfe0d5c06f8ad507ea154c03180b30cc21d0c36384a30aaa15442a58c271a6a0a940e08a7b153a172c11144a3832235546b482a5257d11ae2ff867924fa4af20f8c60706ca02c40f884a318990ba63038365065a17f41748d491aee3434032835701be0ffc9158dc687ff34346e58191010217f42ff92c70c3202cc5a18ae90cb6052c3b183758cfe06ba174c6130c5e07c2150c5510a9629ec1508a9c813b13840708049013a06d20f8c60706ca07c41ff837505d215b46a843758c0e0d942d4859d08d63452174c0e10092181c1b285a90b3a18541ba81910102037c032832d081e02cc32f87550db6181c1b2856d06ae01a417484a9185e103c03285a50b3a17cc2fe85ff0a6e36ec1b88525076e2b945a88b4f0b96456230ac5a90b3a3754253837487ff02c42fe8c6918821324632835707f718645a141f18c0e0d94302817f07f61854303860502fe0fec68b8d15094e07c41ff81370c6518562f985fd0bfe0d5c30a856d185e322c0d3c1671166229445e81a7117118566ea8c8d094e059c45943fb816231a462083fb18c9184e3038365016217f4626856d245635fa2b9c08b0c0e17fc90a82348adb16a42ce846a8a9b358c6bb86070bfe153229dc2ed06ae2b9c1f98ade8a4706440408d5918f633e40b380d906ae06d445c88b30d0a0fd494c44a58cc202ca251c5a90b3a35fc235c4a707fe11ac1f7437586ea0ffc235c13105b50ffe30385a90b3a0b4c1b083ee87f734b461943b9826e05f21b5c2ed15150bae011801d05d30f7c03d42a788724512150c2eb0c2a4502112c41b01a1088644c83211149070e024807a834f0bac254861522a9057630b82e90945054e31e87a0829b0fcc1f740b1829a0a840a681a70bfa17fc0e1808d0162058401783ff019e107c1a7835306aa0a7c15340b1838602340a980a7015a053405881a70bfa17fc66d8cdf02ba337413a834f06a608e41aa829f006208941ff415d8162337c66d8213038645f41f8814d02ba16942ce82210a6e498449288f3248e48620e1c14d034e17fc0e1808902c200b490e81c310f2053411081530162057431b85550f490a9e2ff8089034e0584073920502c621e40a982a7166e065c68a42a7996a063466941c382a6029c056814d0162069c03085fd0bfe336c66f82130c92022c8f78275047208ec1a783530372470a0a9c14d18e602940a9808d034e17fc1538161005e0ffc0678409185a070a153c15322fa053405880610b4a167466d8ce719be084c13082210a6e104c29284a50f7236520a9c14d02a60a860d385fd0bfe09dc1a982b9069e181c1b4415398e605340d385fd0bfe054c12e834f06a60d5414f82a1011221e4902816102c600b40738239245e148a150c0b12496336a0a9c14d034e17fc0a9808902c200b490e82a1029a02c40ae806100e217f42ff82210cf2104c207927f0ada15c494182131252087c92b42a182a605340e182750542020c0428d62854302c40ae814d02a6070c13a867904420184059865b0ec61914331855518fa35220e1c5ff0112069c0b080e7005a48140b18879029a01842fe834f06a608e41aa829f0a46020c059865b0cbe1d8c3aa867f0cde06bc08d8cb482a7053418c80b119be33a466d8153081e31c20a9c213016233a4042814d1b2a19220a6c0b1034e17fc0a68ce301120584017815307fa366a0a9c0b1029a05740a98d3f247a35742aa8c7082a702c40a6926902a606246814153829a35bc0588ce30bfe02240d3816101e2328c63992670c8a1d8c32d8261010a01842fe80b308121034235414d8162069c2fe8153038648f4416814d22fa023405881a70bfe0a9c1508ce6854f02340d385ff054e0a8405881a700c217f466f8cb3244233bc06e84130166197c3aa86db082e32bc1b5837919ca0f1c1d9847109be33b2153c0b100c221e466f922119de037420980b30cb61d8c3228417195e0de4672803d078e01d20e1c1530162069c2fe81c3029b48440a641c3865a054c8be83f10162070c9038ce71a8e037443c86ea8387054c04681a70bfe070c150ccc302c1070e19683f1016201846778cdf19b6498420980dd0426105c657837919ca0f1c68d8007001607f20a9c0b102ba054c91e864910f215cc0a9923d0c9217fc04481a702c203c4073802f005a31cc43c81c307f601842fe82a11b6a332c6548d630072020c15380b308124b1c26f8dc6854f01b4030865b0cbe1d8c3aa86450cde01d408d83c3053e0a9a150c153247a19242ff8089034e058407880e7005e00b4639887903860fec03085fd010a0a840598409081a103c32142a18162057491e806d00c2196c32f87630eaa191433782a10aaa358464d928900720a7c03a83c3054f081406783b88543196c3b1864500da01846588dbf0072))))) (q (q (q (ReplayFast.packedGroup 6 0x22c8c740a3810e028a102c06d04090ff604683fc841301b4104420780da081a105c06d041508e604582388463022c1184233811608ca11ac08b046908de04582368be317f4315459d8bfa189a181c5ff0605165e2fe86248ae717f4314445d8b7a11721ddc06f077504a603581288137021c04d40a1810e028228dc5bb0a35118e2de846288bf16f422f445b8b7a116a230c5bd08c101ee034807a8ae316e42f843098bfe0c22182c5ff06090c062ff83008adb0224899415b8112056a0acc08902b10ef603783bc877f01bc1df4557816249d22a9c37f22cd153e07288f8841b01b4106454d816231a22a5c0b118c914ee0588c608a4702c462e44fb8162316a254c0b118ad128e0588c4c88d702c4624443b8162311a211c0b118850ffe0588c4087f702c461d43ef816230da1e0c0b118790dae0588c528483084c06f8187037e0204130806501d6059401c92670c8a1d8c31686770d161a7c00a836b02a249248f3822709f610ec17785d104810ee68f2807286d702040758165029d0cb63a486a8863b0374933417b8622094a0bcc17b0c1a05e2174c26301be0d5c14141c183220194152875a82c301bc1e0415f8e2a1b220aec60d06c1053626089b681671d8c33b409d8166363404e80b3029216a42ce887905aa331c3038361029a36120a9c07f01b2091c0208094816702740a480b102a648f4416815d24d2314c6cd8d031ade018c0c48137010a037c65180e9027a367c059819f1b420c741dc40b3813a05249348d031ade037c6cd80850162314c0e0818900c648f4416806d0c0e1814902818301c201ec8a783db07860cb46cb8d9901660dbc23492370cc905760a9806d0c0e0d9404e8879016218140ae8c5d1aee3434665813701be0d5c09e8dc102be067c6e384f308ce138c59a415f9b8221e46658ca901d202c462e8063038234343d286070c0a48140b18183035e0384341807b0eaa19bc08e84670846371a0aec153247a20b4036860706ca02740ae81c1026e04f41748063032a058406580b9033e01ec1e1831d02be324c6888d1501d2119c1f7415f8c0a13cc0ca923d02ba0dac06f835702bd0c7620692d882bf018c04280890bfe0c740af816324150dae2fe85ff1af635fc23384e3166a2bfc18f8bce863b018c042806d005a039c1028207053e147408d86710e86198436e80b301be0f6c9218d7e82c302743038365247a20b40ae82e9032a018c0e0806d011218142ff920502c2060c07380e100f60f0c196831d06d60fbe08e86710e861b748a783db1a0e342c1b783b286d7344423384231a290cb61ed863a863b027490281630c0e0d9491e882d02ba0ba40ca8063010a0c7406f835724150c76036809d0382181c30292050306038403d923d1af619e45e584231afd0ba6042923d105a181c1b2809d10f232d465f8357063a2664174431da47a154c412415d810a21e40588c4d24de30ec6208063032a0d5c0ae8c3701d20c740cf8c65081a02cc32d865f0ec61d5433f866f036e046c08e829f097a0fba18ec0b110f230ec03180850bfa48140b181af0d0a1d0c33080b30812103426f8c6482bb02c46248c4d183e181c2f985fd0bfe34940788c3304ae472411f91ab1336067c4d1898d0a9e155c0ae8c6482a7027443c81490162054c196926918a6366c69f8d031ade06240e08137010a037c1308ca301d204f46cf836b240a067c6d0831d0773119c65c436b8c0a02c462980690c0e060c070915c865b027443c85a90b3a0b6c3038365016218142cb85a7065a31746a48d771a1a332c0e08137054a0d5c654813d08ba37045478445229e36a2196c09d10f216a42ce82db0c0e0d941f7814907e6331a174c879196a32fc0c580df06ae02cc32d87630cfe06dc0d78ccf09c6058c669819f24090aa6074811a838702c462841c18096022430386050bfe4a7a0a9c06300ca32ea04ec1c1247a054c0e0923d00da02c4303809d18a6366c6b78d5d18e2155407281c300f6012c026804924a2094c656863310fd070e05883ed18a502763038365038248f403680b10bfa17fc04e8c5d1aee34346b1854d06ae0bb402480e115d22b9c6e5856b24662b9204ec1c10c0e0d94154809d05520bb417480e500da45720d3c1c503d904060918100813b03943038365247a20b40368d591ad233e41ab809d07b6070c67c8c270c0e18142f985fd0bfe05fc0d38c7a813b48f46ac8cf906ae0cb46b280df081e064491085fd1ac2019c059865b0ec619fc1b58087013a13521b5cd5919f2019c1ab832d1aca181c30285fd02fe4a94291432d8bfa129c1fd42e98bfe012c02492510c66229c1f988a8855348f405885ff1892313429d8c408383070466d806519d20214671832d19be335c0c580df19de103c059865b0ec61aac96980b1187a039410788f919b107060e08d9b0102340c0c392031b0a35bc68180df1a7e019413080b30cba1d943508c710162314c03480e507da0ba403d8d5d00320aa2174c2610162314c3038605037e1554113823b047e32041dc92548553039403486070bfe0fb447c807b003a012412d8236844701a411142a18196137a111c04d00f507c6254914083830cb40c880810c0e16a42ce85fd0bfe0d9417480bf019607046a48d771b963434032835701be0ffc6e381a305b6332c56a82a514f62a7417685711ac6) (ReplayFast.packedGroup 6 0x33be25f84ac99db021c04484b502fd30c62438437186218c2626cc4d088d33ae306836899d33cc40b58edc99cf05940b38ebe99cb05a47784ce384e607341034cdf91ce046a498c941071e24c266ec5830b1a11ca0eac563043e1d9c93b82f083a7074c0ea85b099b7020c12f926a99b307141034cd7a3fa0c548f54cd5881e0dc429283b699a703b465a4ccf810a10343354ccb81b2037c6ee4cc9833a0bfc0ac4cc78b921872660ccc10ead144627b851090670e4c1c6883299874a842f442b1a50e12b2155c2ab0b0e0ac20a7c18f01da053a65fc68f0c6d1d4e0238752997b15542bc4cbb811609d40684cb981d203b475840fd81fa471a65ac0631971085e11f81bf042d32ce02d851903d932c602d8032995b06f4121821699531414651c5df0b61327612f81bd047a089a64dc0cf017a081c00e807a883b066c07b812886ff10741bf4c99831248d408f4c93833a0bfc13a83488be70bfc2f94c918ab6323e18c821d060132362c1861a99170cc41498300990b0c641b14c8189ea143263ec43508f2112263dc65f0e4931ce21a8c7298f31a3c3bf4c7388f218542248c718dee1dea634c49d18cb12d42794c618966183a62ec4b308b5316e078815898af09d41a8437f86fe0eea1d2c5b9228d0e6e1cd801f0749314e02d83a498a301541bc839c989b1a2431b4b7d8abe2df2624c6f50e4e142c2c68446988f0e5c2314c438c6619dc2ae4c4186320c0a61ec6f5098230ee38d84e4986f12fc2574c338d121d842f24c318dee1122617c5c10bc930ae13a834e9853167c28d4c27861a183a612d2a906b5308e23b8c218222117260fc47d169d2fde33b8632979719bc3874bc7838e08ca5bec08501062c2a5a7d2a10bc91c3630b91b50e192cde20d8b35885e0342585c4f70ab92c1e21b84b0960b09d417f91fa8dbf019436f924d11de2bfe927800b03f92ba6042840f0cd52b9e00d81e695bf01548f54ad580ae07b254ec3b5065e01da54dc06308e21c048b681208ca300fc03180d715260aa48ff8650952705ac04a432b84c60d5c1954a8b8b7607b2541c26306ae49ac0af832a94f712d40c149b7807a0f1c1da832f00e9268e4cc90cb0796430a4ccc3c707924312416c095105a06c24c6c04f229925b60ca82a50235257e02a809e92b3106c26e492b8c22137a283c5070b61249e25b860e924b17742cb438387060e042d849238c92133247cc6cb0e1a12aa45cc1bb18de473c0fd48b3a3fe4832082c1050cd922a60678430914f005c8f548a5834a0d2244cc05123d521ee18a825890c70db41d9484581de04a2416d2630d0120962108160902f10841df4815a50a06c2406c3770f7310848b74735a50219a4680873500e91e9601b80728cb3037c0b5803f0cb11e86072915e8cb308fc32c477780b232423bac3d922dd1dce20c916e8ee31064218476f82ea183a3b6c2510c1d1dae071817723d51da61bb839c8ecb00c41cf47638b72183a3aec04901c2457a3adc47102411d56335920c8ea7111408347518046079a3a7c1bf24464a540fd822b053e0b9c1a4474b85de45023a4c05323d504161a681048e8f10640b04745809247aa3a1d1690a211d0638484aa8e7f0d54172473980a61cde07191ea8cab025432a928100e5196604a8659044d1cd6083847b02391cc6301872b8d420d6a394c37d06f616c2390c07311ce189216cc16323d50b4616885a305b1194e03286528e3f01946a647178bea472a296c06f0a59001e03380068e2b062491646d181061b42389c26325a51c460428da28e0f019c9474701881a490237dc07f0ee91bc62fa91388ddf17fc8bf46eba25644a2154c18905511ba603492328dcf062440646e583124ab2264c0b109911b6e02b81e68daf17d48e846d58bea469a03bc06100ed01ce030807280eb018403a407980c201e22aec5f70ab9156e2fb855a8ab317dc2ac44af8bf212ba255c5f90955143e2da850e8a2316d4288414f8102053a0fdc06503f5089e041822682a302040a84155810205521dac0670769025603f80948767019c1d943b780ce0eda100c065040107f603281fc83ff01940ff412180c6048208ec0630239047e031811e8237018c08d444d8b6e1132225c5b7089511262db84488457020c11543f7810a0fda2f3c5b30bcd186e2fa861a85e317ec17844b18bf212c2256c5f909590bce2fd82f28bd716cc2f544478b6e111a30ec5f50c3918862fa86208a1716d4285450d8b6a1432365c75d0e9d1b263ae87348d8f1d7438046c18eba1ca231ac76b0c6900563aa80148cd31d54334466b8ec619aa314c7630c511aa63b187408d471d8c37446a18dae1b5234fc6d70d811a7636b869c8d1f1c8438f468b8e421c42344c7210df51a1639086f08cf31c8437346778e921cfa338c7490e6d19be3a486ee8ccb1d2437246638e921caa316c7770c5919863bb87388cbf1ddc398465d8d961d1a32dc6cb0e2d195e38a87448c931d0c38946438e861c1a31ec7430d0918ae3b2862a8c771d9434446038ee6180a31bc7710c0518d63b486028c671dbc30146318eda180a2c9c7530b2518be3a885928c5b1d2c2c940158c6a0052315c631002918a631680148773036c03083b88c4f0bb40c882690655189607680631ba1187e25b91a088df106423746178bf21a8a30ac5f50c3d184e045918c8be7)) (q (ReplayFast.packedGroup 6 0x31491f4f31818e01a4011823b04623cc46ef823d1bc50f4e33283d29e6308fc1238e409e5f009400b85bd0b760e82780c3c300de01a47558ea3078a3a6c775c4f31dc3009400b845907393b766d487b500d23b74277813b1d0d20e61e18ed883df07bc235483390660e3c41c4edd9b521ed476e83c700de13bc7704edd9b521ed42778edc9dc304ec8764edd8786124c76c813b21c93b6601280170739377640a8c6e8f6b01a40378ddd1eca01ac76c87b49d27335c30747b59b963774034806f1c0201b47a687b51ea137761e18ddd1a3d1ed610987b49bbb0f0c6ee83c707923a4c03580691db313bc0a04e939ece3d8470dc025002e381e249839c9c0b01a40368dfb04de381a6eec0691c0a01ac6eac14109de36a26e8c6dd249a45ac92780090239372e2708da89b8f13dc2af850c905319e43b0479b8f3606b44144dc1875a07f20f0c1bb04c200ec06d80730c8a191c911863b03c207f46dfc4f50a1536ee13685209b6b146456a4db3842640fa6d7c025002e16f42dd83a1194936a61e18d1e9b4705d404d4d2d8a3234b2453c0b7114d36866d08fc902d23bba6d0c16b02ca3b826cfc5bb0c1d366e2e0861a9b330a941368c989b2f113c2504d95831e334a6c6c35f05c936166c18df71bae059c6fa4d839b0637740b48e1c9b0705ac0b28dda9aff09bc7444d7b8026001454e4d7786220da26bac06b00d204fa6b7c435088d35a62348f82936f0db44db4d6580de01b40348e5b1ac740b410a906e9ac3032405b87949abf083c1088e789abb01bc0348ead0a4a3a826adc06f00d601a470b8e0d1c3638446acc5251aab083c3db4d518baa165a6a6c21321a53526037806b00d23aac70c84691d45048610091f50241351e03580691c320a947494d438d421e0269fc60f096e0e7269cc33706160d9269ac213042240e2699c06f00d23a0410890449a63084c85a4d2d802e008c0f64d1f819202dc2184d118192009465747b1890612043d884290f690cae0c5832a9a1b09843294007800e07f2683c5ab0b5e075a676c23904660a4c674c30d060532fe1b683c50765322e13781fc98b712dc22d4c258a6a336260fc5dd0b39217e13280d9249d215e0e8820482ab129c0aa485180c6065c935484f81f604a2424c0e100f509fe0338525010a15540df827f03fa206e40d869484ff09fc11386a7103719742bb427f84fe34342bb48198732015c28d4813984a17aa408c16f18b5203e33b870e90170c2c64547e9804a005c214839e8fb701ac03481408faf17fc185860e8f9f176c2cb47c58aca1f123e6c3910f8f13dc28547c5871e142a3cfc55923f2186a3ccc6850e59101e319866f080d1e1e25f84aa8497159c0ed827d04951ba6190835a8d3f395483a83c720ed024624c857080fb1f1404887c71016341c06080b5010e006401482050f5e1a7c0fa81f710361ba429c881903d6076c7228ef301aa3e1c0448fd1011a411c3c3880b018202fc03e82a520820d4c0c786111a22413234fc7c7010e022c8318ef7047e41aa0c0c6ff08e902463e287db0302024434f849d0ae21f3c06080bf0bae17543e683530fae15ac19490dc8d3f1f1467680c1017e022c34f8799043e12742b885d506a61e7c194909e8d3f1f1406180bf01121a7c0a5849d0ae2175426f8fe30fd2087c42484c510bd1fa604580891fb51a7e3e287e90d3e087c42847e986320d9a34fc0c1017e022c84f83530baa0912048c18119da02443e287d30f3a024c34f821f10b91a7e043808b1e01060604887c5011a022c34f87d310a6060442e47c38bb616723cbc2471e011e562a384308f23135c2cb469f8a8e030c05a8430864f32fc2734245893a15c2048c7c50f86024419382450d3e1e423c7c5c5183d1a7e408814b010e02240498eda848b341c3e287c301220c9c3c787f10b660304043808b005202240a5828d0bf63f6c76d8f6b048a180c34f82f3054a08147e9478f8f2e1f14046808b03021e622c9c59309d31a24223432799da0234045884f10ae060610f83f3214502463e180870112024419384e906260602274c7c301221e5c2d985fb09d21d9c38487990f2a0fcc89644e98ac61e62193c4e10f1e021c044817902061fa2048c7c30b6617ec04888130ece1c24408814b0c2e203a048cd070f8a02443e1432589ae17c2048c5c70b6617ec046808700fa022c04485690c6e18d434787590bca1204424828d043e33a47ed8f991e02428c19383250122059c669840d09d11f7e79e8f2f02ce3af23e2c2e3100e1f7c68f87f50f8a171c2fd85b3254615843e74d25810e0064045802903da096268fc7df0f8e1fd618880870116095a3efc7f50fbd060625b8111030133b61898cec9a23103c4d54d0d8cae49aa618cf3902ce3ad23fac2e3100e1fd4043808b011234346188d11010e0224121823d1db130c6618878e9a1b1e3c11d80190052079c6868c3182961fc23fac313010e02246768179020604443f4c5fb0b661fd43f487f10ad230c268dc3f30955345e21b84489a2b0fcc2ae4d119dae091c7ec4d0d810e022c0448ed31f9a08fc7e74d0b803200a40f34d07817e009c09446bf8cee1afa681c6330cc6142a67ec6770ab533e600c802903d92fde5fb855a99d317ec0ea4ce799d2339c79f81691dd533de35e86b699d333a47e24cf38ec217a2409c5631025) (ReplayFast.packedGroup 6 0x20ca128c24903be1b9402087ad0a42094430747ad89760324062806b00d2009401083fb195e472423884c910791b96034813b18690946035806904a204ec6f9425188e210440c686e504a21834305860700d2017c00b80230bde04ec6eb8e0503ce01fc06b9171094a0b948b5829f023d094600b802304a2079a372c4710822063405b801719ae1b94034813b1bf91b9606f82610dca031403480210f920c5418687ad02b2375c6fa807f19a51b960348f31061e1eb46fc82471bad148612481df00da01a472a813b1bf509260ef806f00da0924290907702763d32290c7b3007a092405881df008201bc6d484e109e21fa40c685211eaa362c30786e50f5b008400b849302291b9606d80170046058c18a87b503ce34ca290c0db09e21384058806f00d604ec6538f290c1e1b943d68f5104261ed40b185208f5b0d7c7a887bb1eb5148603780b7002e026c761806b1e521eb406d83171ea2084c3da852102ce3d6c17b8f348dcb01bc0358f290f5a329c06d80b1018e03148b8830d1ea2084c3728521053e0d247ad47e980de3d0c09d900e8f770a9437247b5902a01ca3d9c2490f46077c03790df02763d72124c3c30082077c3d183c70f6604ec12447b380d63c9c23887b284930f1c3d1804100da01ac7d29075049242ca3d9c411016201b4035805f1b5e3c9c7a58d1f032e13c47498f4f1d8201fc17a47b180d601a40c681971c151eb6036806f1e9a09847a847a383be1e2e1e18e1b1b511cfe0628021238e0c3c0ad463b8c763a041e590de8c770f241e28e7e83bf077c1e180250042005c6d484b509660e7439f81150c751e0e1d7908c8e9f17142f2473f8042005c08a806f00d21cfc70083cb1eb91cfe1e483c51bfd18ee03780691c063d8c1e38f5e85eb037410982610cd632d4322800300e5092623882130f65077e6d4804103bb12ec279404187861ed46d48edd008207741e383c903be3b84276911283bf3b7402081dd04920f241e380c7018a01b403581df202e438c7da90871332036c0c486e504260984290829f21f60d7c1a482f705ea44547f490ab0826149404083ad837e194a0efc7b51dba01040ee83c9049201b4035802303be3dfc7cf8f951b6a084c1308f89075a368c76882470f450eb603583c900da3e540dd80db018a017c18688111ede02040c38c6f0c8a488c6e0866a83bf1ed476e804103ba0f246e583c300da009400b8023075a41c48048db501b6062481f803b042206ec63786450c8e192c94a863b0c7a06c40db83550e7e08ec0ef8509073d1cfe0b1806d20e2368c18b8f0f05ce059c7ee82f9213a099c65643ad8f6a3b7402081dd0792372c036802301ba0eb48008db5031240bc01d821500e6192c31e81b1036e0d541ab90830e7e0c3417b8da31fae059c77f473f818e0314036881106923f5c14f8720875b3b7402081dd042609841e483c3004a005c1cf85390a321edc3c183ad0a4a409438a906084930f0c1e383c904923cbc6d542498162183a0f0c26724b507760208edd00de1cfc80e80db00da42340ee910d007a0784039821313450786035806f1f7240740c480db00da4234064805f004a19148658261223e2ba4657911683bb3b74037873f0f6a010480e80db00da4234011838b1b6a0f3482c86e3007608440dd8c6f0e4e191c31d90cb03c209240ee473f9dba01ac034814500820f2c6d487b51dba1cfc27683c3004635543c5874f1b6a1fa442185430f7e1ec43d9474f81ba13b405880c9018e0314037806d00d6009480a8fb3210a369488886e5054a084c1308e930c1e0a7c87c8f1d069200dc17a8073195e42a4322910b0aaa1d3a3c5c0b100de01b4035878b202a3ecc8428da50dca0a94307835f21f11e2e05880c700de008c7978db51d26183c3eb917110860c4c11887ad0f461e2c04987bb043e3c0a6aac0b100de01b403580231ae6268c8378f9d200e433c3078db50fd2036c0c4826f207a150c10888b90a420a7c6c690be9087084c6b2473f878601bc88e83cb1dd6443a021ccc1252d010676e806b00d205146d487b51dba3c046e58d55078613b479e806f00d201040218f611d2637ac1e28de8808701bc0368069004a005c0118f2f073e3a4c6f58de11b6a14e46f28df11ab2377a020cd55078601bc036806b00d2017c0128017004601fc0208e5b1c1e38ac1e284690312035c72c8e531cc60e7c6da82650826150c71f8c99048e0a7c39f9230808335541e1806f00d2009400b802300860e7c28488431c6e035c6da8e491cea06ec020820f048e09840ef82850c761ab2421c3c3002e00941cf80231b6a14e46ad8469108601fc034805f075a149471e8e7b1ca2062406b8261041e091c8f0404380de01a46ae80431d2a149474e404380de01a41e280431ce9357603780691aba39cc70ac3c51ce93576047807f00de01ac034805f04c2332c0218e951c2a38d474e84690312104c65a8dd100220eda021c069011e332c037806b00460f140218e171c6e06246ae882d0476091c36d8e489abb031403780690042005c0b18167022a388c2b68c5c9aab03242768f3d00d2009462f8e931bde355474c8caf08023a9a6aac069078601b472f8025002e008c1cf8db50a72393473c8d5d1aa93a4e05b80171d25368e05b80171b453d86037806918be31641e28c549e7f083c6864f3d8192))) (q (q (ReplayFast.packedGroup 6 0x7ca309c35306a20c2c8bb44f1839a184a17bc0d50ca90aa66b182130f4509461a78925069102b6432887503b6223a053c4b5228d026e2b2850a8083010441b848110690106243847d107d00962928c8a802b1f2400a8da8802f05ac1544015802a1cd404d8041078600941e38017014e13c4035806907f6183a053c06b1e5e331200bc3c709de031c062806d00d6005c05680a704a2061c0c5818d1f6e3dc47d88f971a5a0bdc1af83491f423e2c14f82131171094605380ad00d6031c062806d1ef63dd47c08d2d032606647bb8f731ed23de410982f706be0d2414f88b8802f0f1c01c84ef00d601a41fd83c300da017c00b8f7b1eea3e0412884111d9a3ddc03f80d507f3084c1309228816f19140394017878e0f0c1fc80b700d6005c66b8e1b1d9d0fe606d803909c201ac036816b036220b4341823b250201cc3a883f9042608547c143f9878e0f0c0358e1b1f3500960358069002a0fec61c80250dce1efc6ec806b00d2005404d84ef1c321ec42088e0b008200fc06b816b00d201ac0368e0f00be384413092b324c60aa404a8e0d04761d4218ec437088d07e63ac8437106507ce89b861a829f06ec79f40b1a36617aa00ac7c90f16344400a402589e2183a00ac09b0f9202c4012804101d201b4034805f029e0c742058371002a396471a8e731d1609840c480df0c710056074806d00d2017c02380151c5638bc7198261032a25b41528d930cda332c3158669037638b495b8e28802b011c074806d00d2017c0c480151ce2394c4b682a504da19b46c9862b0cd2035c0dd8e651bca4adc72140158312011c07483c3019202dc036806900be037c00a8e5706ae098c34992cf036d005606f818901d20324062805f04c2493c6c987e903e600540fc84711a8e13bc26e87c30f6d0c76036806900be38e472e8e771d1e062406f8261054a364c2098ea8829f026c3e480b1004a010407480c700da01a402f802307f238e472e8e971cee06241b6804701be098418e921b24c618ac33481bb1cd6392c37285f3046238941738165029d1b9611d824f152637b21fcc09b0f9202c402080b7002e102c1fc8cd7004a03a41e180c9016e01b4034843109de124c3728e591ce63a6c13084711c6a1fa60c480df19691b9639f86e48f27079c28d46e5820601a46c18179071a1e4a1fcc7350f9202c41e180c9016e10c41fc84f10926183c03485bb0dca31523c4c5bd0b7212821fcc0c7018a0fe404e4025819201a401280850f1232bc291478990720f0c06480b700d210c424987e90f120e3462a4839810a01fc0348d111bd91efe040807f0106031c06280690042008c3738ddb1bc60be4118831502b11b9e05b801719ad0c76336831d25651aa614f8c928d271a0c33f8d010cd60c761d5811c85b345b41db40b18162026c1e387c9078601b416c831d1ff90b663e4878b05b10c7606480b7004a005c34942d98162026c1e380410f921cd407490050bde0c7410982610c8a47fc35487bf069a25b4021901908260dca058c09b078e01043e483c3019202dc02f88390dce10c406d80e9004a005c27084ef092602c41ce818901d2210c6808683036205ac78540b189c2062406d80b1016e005c12882d910870d3486342519e5e094241cc18901b6026c1e3804101621f2407483c300da347c27784931072210c1a68d4f04a24222421c4e101b602dc00b82d99a021a0c16c81b090731f2427784e103120104074809b00da20e477d908902d622cc1a646e78312036c074831d04260984322928123fe488c37383af07562bfa419c6f5088d20563f583af0ff520460b581651dc51f2602081030fb51ed62d085af05b5094606480b7002e10c466b82510c1d1a4e7038430869b065c238811c8553091c04a411b832e046a124c39108f6443210bc1951b75026e03782a9200e0104037806b05523df4074806d1ffe09240628021063a0984322929523fe25b4808834d02c6026c7778da11992056480182e7042d026e0208249055201bc1a6816300da3ffc18e864d0d66098410980dd016e005c349809a869b01bc0358f7d01d201b47ff831d0c8e0d3401c83c3020e110c76c838d20291ece18f80428e6b01040818d7485530aa40c4806b00de06347dd804100d2040c6ea42a98786032405b8735086107ce68080e9055207cc00a47a3842240f239ac24900821ecc34187b50f464a0406d803900de01a427d806d00d61f247c98d4501d21cd43f4908c8f93036c037806909f6040c0358c6f0f9205043f4c4f11d251f26037801700462a2c69547b58492010406d80390d064a04039868124c601bc3da8a9304761d444218d6518de40f23a8c0170ea11ed6037806d1dfa0c7478647b389c2092406d81b1018a058c010806f00821e8c0ad8da08f47058c4534669810606fc31545218cd219ea128c025002e12cc1ce42499b5201a40378c5909f6010408183c30192009400b87db09e2124c1ce8e931d2a37ac65781df88023a7a020c3c3019202dc218824903be01041288069027637da128c041049201a471840418a4209243d181df008201bc034818d04a2070c6278e811cfe10441b684f10f661ed47498de68f6b01a402f807f01ae35fc11447b380d201bc740806b1c2611c420886e1076e149474442518492077c037806904a204ec700425183be13c412846e58786) (ReplayFast.packedGroup 6 0x2b4a30fc4b70222126430f818312be03848a0814705c210728c6cd4514ed461e52c8481148545fe19b91968e330fcc38c5179896e11dc7e8516d8bf217dc52b51678b8e45962e289e88e33139438c84aea2bb456452d84bd149d456626084bf14854556528913d14c1453e2d98cac860b0c0c182808b228d4536044808b0609451e14c829b006545060c180e1028144fe809910921063a440c68ddca2730c0c2d1910ea26f0cdc1b15133861e187a895c4bd228944a61f98df6a21f0cdc2ce510b85260cfc2ee8fb505b5199e0838667036143763b387092279431e1f9878693bb15842b489dc9fc712dc7f150bf8bf21d9c38484b70c2e428e0a491a0a13f12042458b749bef12f46fb912c992313e42b58c91198d42262b0856913b5202e10e880aa05b12dc18785bb0bfe183a812c4b70222125c23150198222060a802c56913892cce2608b329f370fcc7ba4c37863213c24b6c5c712d91e1e2fb87670e1218cc33b84bf186e1e1c0a4858d0b0a157438b821d1f35386621c8e1889e31764149830f09e13f8e24c8fd09fbb040c0be4fdb85260cfc1814fcd890a3d562fc8f549c7f11e471f44f1860213c47e64fd98bea17042b28ee09faf12fc38b4fd18222118a0f2c1e503c600ca7e7c567199537f625f8dfc9f9b0b844084fcb864218527dcc4c5097e2f327dbc4bf14293ed627883009f6745dc181827504652f6e2e185c517b53e862d98b4e9f370c641824f9980b20e7a7cbc49708b93e560d686e8988346dc0a48c409f270c848a44f8b84fa4522767c56b1d9e47e46634d8d9b1a08ca7c4ca35148225e451b8a3b0ac612fc7ba4f83a31230ba7bfc29306113dee21c8b9c9eef170c9514f759d9e47e47ab4f718ace18d23e6c3910f9a13a6274872c9edf10d45e24f6b825205127b3d1690f8d3d9610285369b1b140c6c64f618aca0e4c6264f5f890a0e442234f5b8ac618da7acc149043a45da7abc56b0b92186a7aac437189931263ac839318913d4e2628bc89e9f076c89f4f4d87263c0e78186f9088d2c2e2b286349017052418242df843a2c2a169c29310160cc42ec82df09e20b4a79fc4c10c353cf627c8a5e9e6307dc1d7906e9e5f157c2b189808a4f13e42b585269e531a3c26084e496d711f42448b6a989b16dc6264f2794f215ac5384e539ca6287a785c56b14bd3c0e33187c68f3310143cc87c69e03170c2f34eef80a6028a775c5f71dc316cc9514d558ac217dc2d98d549dbb0e4c2b085b70c6e18c466986850d82101412187349db318cc33b8ece9d9b157c766438787fa00c400f83869d9f13e42b585589d9b0e4c754c4f70bee340a74dc39309ee17dc2db8d029d330c2c149833106053a4e2b2856913a11e4e2b48cca870f0e1c1bc87929d1f146c2a2839c9cf706b43984e778726026a738c4890852288a735c47d1489397600f91ea9ca715ac50c4e51867e392e2ee8572988715846214e3f898246a271ec3931add0c9e26083269c6717dc2b086348f03242c488890d0ad6331a395c72b0f0138be2dd8c269c570b9409f4e298bee13dc2af850da2d21432699cd330fed38960d690229c3712045e14c278bfe309a70cc4c50955381e2e584c50e2d381663c84e49c0703341a84dfd89822efa6fdc5b30b6a29aa410c015104137e62e2896c9bef1c2c61d4df581ca01ea585c55f161537ce2e683210c3937c61c587c69bdb1a243964d5b9ab61dea5b8c47d09122dc26f3c19b01ee056a6f0c5f51aa9376e3ac85ea9bb317bc7184dd5897e13045ca4c4389f2310a6e5c48109162d626e0c437160e46542234cd796ca2ed466b8b9c98372ff460d8b9317c20ebc25e911c9b6b0c6402147198e121c626d7c01f03d936a63c58144818f008c06382389b47461c2754cc199821792293c3af0a4d36360e3851a9b0717145274d7f8722460a6bdc0c7006535d623b8570986730cc2234d658d121d848dc4d6383ca146a6aecf531eb218647ab4d5ba4da4a5a6acc5b30b6e28fa6aac6350eb24a5a64cc0631931310e2fb8c429a8f00543f14d458982292a699c5b519a534b603d813e9a3f121423c8a229a230734139823899cb17542b94b0d961a15ac5894cd78ad6466a669c5f70abe13dc6214ccb8bea33262e08b4e995b4a842f54c8b94d6157c53a4c6f8bf617dc5034aff890e11e45264a9b985e2a4e2f489f6951712142438a2e933317d42fb8a7692db12045a7427f84be09fa416c0d7105924960d18128802f037c00b485f80fe217a45cc0db0361229e0cb8a9a8cb3097c32c47358abe1cd2334c0650cd105560c981548f9b157c3e64849807e2a4a368c2690da11c4e06f87128e23102c388470784d61c1a380c0670e011bee01b86fa8de316cc3784843833e056a288c55f0a2120fe06e8cca8dab0c8436a483981c6335a3d6c0c500d201bc27d80c90bfa1eb426f854a8cdb067c3364837809221223b5c0510ed520d6292800690670714102481185260b4a3e4c339183d1a5e0ed8567190108660ed85670432320439386968f7f00b400d81ec8f6f071410447b18b5e0b5a3d1c8e700e91e2e42281468ea3038c05042e9847a0ba2003cd7b000d1d1602b81148e6b0e4c28846e7902233947e546e589661172349c5cf0b8a172c60d42f7806e0bda336c0ff238d19560dd826d03f518e607087448c57071c0f541f38b82)) (q (ReplayFast.packedGroup 6 0xcfc2ee8fdb02921e3c5a78585157a2efa5a5c5b30ac6121c5a54b558b6617dc2b18b4b998627ba5a1c80b09fe2cfe1698a6a957b3d6c3458abd09592cf62b385b522da3e2255ec4bb0ae5202e4058a37136616d45308a450bee157c3c749b385a6298a405c4ff1d26202c4d9919515792b3e66189f2957b459c3a0d16d090e1d024d9c80b05a6293457f8a75086a3d32405c2d3147e25b48ca880a92db159c2af89b2901716d44b647418b6a2d3a30fc72f0d3a449a201cbcb080512c63a0872485a712c416984ff14b912c616984b114c10ac618c82b08b2717dc5aa44f185263ed440844b185a612c48bf8a6514a229142da8439098a4512158c5cb08721314158919e89630b4c18785930c3e0a4c27883190962157c2fb85b50ece44d43308c911016381c522480b8a7a2f92258c55f0bee16d45f58bcf08721d9c1f987090961187e16985b50abe164c50a8a6514a227b452283211c0d12c62588f5919a5164e2c9814905a6157c2fb85b50ece470c5284593a2660c3c2dc85d51f660a2c8d984f70bee0b4c2a385b514a227b45228a37144e10e42e9847b0722164a169c80b05a6187c27f830f157a29b46fb8dfd130229a42b182e3159e0d8c51c83190b6e1c5a567c4b7159d2af6405861f0b7213fc59e915d157a12dc3eb4abd8bea16d41878e930c621bdc55e8b430a8e2cfa5a1c5b5218d2cf62da861f149e29dc52d915d054d19e633c872c959f46f42d08df0957b290c51a8aa788f238f2405c4ff10163a4c30f899909aa2a9c5298a6d1bfa2af453483f318ee370a55ec30f0c6a431c3bc8bd30daa3a6c30a4aa796962d3459e83f31bfa3dd429e8b48901713fc30f8aa70b6a3a4c4cc830f10162af425f90c70c6a1de436a8a4b0b6a1d9c38486350ef20c3c30a912d063207c427884f50a7a2b3a55ec5b513321d9c3848a7707e644b452741f18ece1c2431a87790b96185430b8abd03e1202e2da880b0b6a0c3c8638a1a957b0c640a4828b06052a9e27f861f1332284c52d85b51d2618d43bc91590daa2a9c5e18b4315792a9e2da8e930c6a1de45ca8aa71fc60e2c7544b95948611e48e74aa7972a2d0c5534b5587e63b725a1cc370c29202e59d8b4322562d52310c4bf0b6e18d431087791919188625f86350ece1de438486610c4233bc2ad831910153a6e18c84f115951cae39586149bef172c2e68ab4829b12fc0a64df18222126422e4b33897e2cca4cfc56b133d370627b855a99fb17e42fb8bec901f18cc27b8cfc8a5307dc2944559901e156230fd17f0c3d2cfe5168a57234628f230fc4ff0c3e29a430f854709fe28a452983f3148e11fc6fb461f967e0c3c6e08a3d0c3e3f8a6e0c4ff1d2637041c785f70b6a3d9a6e0c4ff0a8e2cfc74985f70b6a18c43608a211be23f8a59fc54709fe3a4c59f8dc117120e342428f5517d9370659f8e9314a639445144b3f9d26370459f8e9b145a12142db918f13892cfe7498dc1167e28342428391142210d47814dc19b820e4c7e68a2c9b8317e42db86370d0a0e4c38c42df87e60e4c18e8dc10df2052433b82df22ed473e5298a4307262d72895c43922553a4e2b08e929f6717fc7d99177005a473a0b0c38302c1473e018844103a538a62da8e28a3871c248e147358bee16dc8b487349eb717dc7ad470d8b8a1c328e5c0cd08610c960678324a39316cc665441f883e49c28e2c709095930f62428c3d230530ee2428c3aa3470e3424291a30639470e1f984af238312ec6a8518fa31e1b3c38d84e50976339418c835912b5315e8bb8c57060546d60168031088146ce19f84f089ff150c27f496d947a279c51985f712d946a605e84dca2730cdc89c51a78bea17dc60e50f3871a460a816c5f70c6933ce6658a5a960f12ec2cb45e9a00a332a27fc545235640b454584ff145e28fc52c8a75086e0fcc58344ffa05a13fc8d58a8b22da35642f48cf31f13330c4f54cf3a35645b46ac8cf319862792679c437071a2c1c18e83f30d1233cc4f94c3b886e0e34583831d07e61bd48c68c3a8bd340b427f91ab151645b46ac92a10bd2279a728c43707e61214583c38d088e100c33786f88e330fcc20146ef8ad215844d944ffa35640b4545916d1ab20a4c18785ff0dde3f6c0a48e5109761c645838a59254213fa583d1ab22da450c8d34719946a28f438c8a368ddf40b45458f89235235648d5916d052617fc31b86350d161d6437784ff14b11bbe8d5830f160e3d540a4838b21e61bbc28d44ff944a0e348dc8c4d09fe29528d5c5610ad22612583ccef160e0fcc53b51a9944e29444e5838d1ea93e268168a35147a0fcc29c8f88a34f10dc256513d886e44f28cdc01d00620e728c7c6f50c6a17e42c585f7231e111a5f3c5f90bee2f9a8cac33f183d13fe21984fe9947161462644ff8b7613fc65150058ac24012677c43719dd272e2b085691395266e25f899aa31f0e345bc4c338b22161c61951418bf217dc5d24bad975a122c5b350f38b5a140c7d94cd799ae2cb21acc27d06b1335e2458b1c98172e0c6078c0b179a301c1d7856b223d2eae2508bab1776335c5dc4dcb8bba0b925aec43518992a2e5ae8a8b1b9645025b5d14706012d765ae8b6b21e52d765cb8bab09062d72879cb8308f62f32852d0f321ea3ea4875907b21724294878819704fd45065ce847f16c9257e2e085c70b86) (q (ReplayFast.packedGroup 6 0x5dc0b98253019e033462485ff170a1ca46748c57059a04fa5c2c4a11709312601885ff05ca0a4c2508ced0e520b340a04ba182ee051a5c2c29305ca3daa497c5df052a16c2494c31f14f9246e5c2831f1741246648c8929063624ba48aca41063a296a489c91b122624525aacb551c8a34d48144c41a182414411e90a6965f2cbc18f8afa986f02ec05c834e9857282410f8a74961f2a4c2278b0e983712840a347b38f6607ca5a7c95f169d0a5614a8c1a818f031c4cfc05523f91ece4cf87b31329308e0d18144932b26542b58996933f267c4d0412382460502601c9cd097e271a5aacc0316a9031e28c80c698370a5c0194c17883610c248dc3210652246a5edd15d144d2e165998b2085eb019417a4b71880e29045c2918b0b0a111a203cc1d234e101c5dd40c7a2a6031a42dcdd516e108b612988a90471031e18a825300aa0c542dd80c7019e033442d8238818f031c04b8055106e021c60b84b7022208b422e8493012e10c2227d29703e6010c3b0831f0d1e1394586422d822210fc227822d17b6034260bc055012e0c542dd839d006208e413a809d153610c2587ce5314352c365868b0e977b12846058b71252e1d6437a8447063a10d45de44078ac216dc2034c078ac23942601c215041e395242dc0311856027469f485590b6215425e884c97d710e426291b0821b12dc21f8033021a11725d6ca63147e29645178b9523452a865508b44970b1a243b08a65226228c259fcb85167e2eb25f2cc1b181d2f6e0a38bd585ca2f3e092814097972f2c57d495794c6296425f895697970e3457a4ba994820e3451841f98bd6296c0fc8a4094070c7c5014ba195de13145764a81863e0c845404b9b97362c94597848516892e6e66b8489090e2c825c2cb93177612146074b3f8912121c5c24aa195422cfa5cbc48915d92e5652c84c514992dc65cb84c517412d568358d351cdd2b6e14e8728951f2b6c1948a8e96232bec5848b1123462bd2550cb41097e2d1207acabf155a2a848d18ac481e703cc07a85b089ff170427f4b1d963a296a5a5c1f723092cfe5a08b2f23462c924abc957167e2a4c5178a3f2346296259fca3114b6468c520495794c607cc532493f8bc216c2499c93f12ae25344998437098a11ec2a84a15942a28345098a0f165312fc8d14b1d94ca28c4520915d23452b2e4b281f7180d2af62f3929717b527e64f1832913f12a6e25a860e9527356c6cd49df812e095a4eac1a1094205024e0c483149526065b88b6309062e6a3c7cb1d09062ca23c3d16d169d1d362e48bd88e1b02ec05c83508c430c3c19b83648c373c7c82a45518b961c0c30d44ff8b96173455c4341893a46ea16fc3410b390b4e21b8f7a83e307c427f8a5d09fe07c453482d303e213fc2a882df05a607c427f830f0c42158c4ea89bb138205342e084811579188616f82d30b6617dc0f884ff061e185c5df90c717ad154614989810aa2291a30bc5b31bf115462408b5485bf465416985b30bee07c427f89ef1e5e330c2408a4685a713fc59f81f18aa2298416f85af03e212dc61182df0aa20b4c149828b13da171c52884f70bee16d42f287590e9a10e452242d385a6154453141f183e2154416f829312fe27b42e386168aa30b7c2d78621096e308c2a882df130a159c1698a75052627cc2da916d198518862a881f10c42121c51e462185be154451e81f10f1e0a4c4c2856718922a6a2a8c5510e1a0c3c3108acb12f918862a8870d05be0a4c16987870c422a4a2a8c78f0e1a157c2fb82df052616d416989df199615425a1c5f721b926ce25d914485bf0b7c53082df12fe26cc5a185c10c2f185c4834b4385be298416f85b50bee157c5a18a4514a210e48998149228645525a1c2df0f1e29924d9c2df13651c0e3818474895b16442564abd88721794405c7590eae1c2c89a8c410959185e27b855f1e9d0b7e38682df090225ec52582df1016185c310c55f0b6a45e41c58f5b0d0a1c6230bc70d05be0b4c4ef42df901617e438685b5061e0b7c4c285670c6e1a2c2fc8cc313e6292c30b8cc902923f6c53b44f18b82330216fc80b0e1a0c3c5a182df157a3f6c27881490c4225ea55ec55f0b6a0c3c665855f0b6a42fc52744f1896e16d41878fdb067e442c2ee814909e2044409a845d08662af216fc55f0e1a16d466582de9687202c549870c967b05243104acb896e25ec8518620952716d4549912b13d12a4e2af85f90b6a330a4efc48115fe28ca0c0c1810ead202e40586110e1a16d4169897d230e159c679480b9016465452d480b8e1a0b4c4be8787a30e2cf2386c70d05a616d453a912b14991c361698a588c43120438644af8a220fcc3928709095d0b7e0f8878f061e29042438a7705be296a2a8c5b30abe18d43ac8a9283e3202c16984ff0f1e469c60b8c03176616dc60989d30ac60c3c5f787870c4215440f88bd490170b4c53182d313a216d43c791a7061e202c4ef89db138e13dc3c381f11379202e1698a7505a61e3c4e8880b061e2b2c2da90c714b12b2e2c98bfc93a3159c2af89da93930bfc16d480b85a628fa3c7cb431016274427f8ba9139230042b185f70b661e3c5e449d19686202c27f8a39159627442fb85b313763a4c3c74acb968613fc4058a39061e33f45a58b95232a2b2a5cac4870b663a4c6614b4b99fa121c2d985631696) (ReplayFast.packedGroup 6 0x1bc23c0c7ad02fe060c0448a0301e21f2c02c809d0ddf0de40194687939637822f4c1f3097e40146f045878976010a0dac0a50626096c0da836306322a2c6ac853b8bd206ce6ac81b31ab214ec8448586836b2a2c0da4613890e1bbc6f041b5814a06d4189825b1ab217a64cc89dd195a2eea0dac2dd0369161e51f8a59187628ba29dc043097e17a20eac01d00623a3a0dac0a50626096c0da8d590a7203d60d980f51ab246ac66541b3844e298a07ac5f51ab203d40d98a5881eb075425f8b11065203d20eacb0906522afa0dac0a50626096c0f8417381d20472052c0a5062605cc2dd87d706ca17fc54d8539096e0c6458e86f1175905ce0528313106e16ec0b984b70c1e06d463b809d084612dc18984a303de1a1c50191a0836b02942dd831302e612dc30791a10b4e12dc0b6851908c106ce844853b097e2c4438b85870b92075460c4173814a0c4c0d981b5096a05dc0b9861300aa0e740188687133d184e41b851b0a061a1c3098c1a8d0f094c340c3650cd309d411c461386ca08dc2d680e30862033c06682dd0c2515364ee8999169d14ee4e389b518061e02235c947161a25aa133c995132212fc54942279396332a0f3cc2b130d06d629c831306aa20dc0b185bb0c1e16940e184230a36314404e84a307fe49bc0f3817d0782061c29d84e1036a1a1c35981ef0476094c1438ce3185907be8ec81ee83cf314404e9181240106ce0528313106e058c2dd92b70cd212d454d851907fe070c235853903ce05b41e0818707fe1384029835505ba06cc3db8681087647f4923925d04ce06fc2a6823b0a4615541134669814a0c4c41b85bb0cd205dc30781c30a7704ec545853a8cd3029418988371236025c1b288a91aee0b744ea835287df1bd45d4891483cf4adc029831306aa16ec30784a9038611ac1f78047161e079c11d8c7709460274291825f19c20dbc21d817d24de480414380e70cd21ab2587c31302fa280e018802d238e48040668385995e0272063c385195d029605284b7018e04442308a030b56146a501c0530b76029425b80c708c2169c3b691fc880f2c3c2038fb71425101e2d98407140629842b08cca94a33ee45e284c117d1270e8cf86151f722f123c3cb21071a2cb23c0d1a31351029605285ff0b760c3c54d860f094205cc0bb830f106e2e84172814105260aec181474d8bd6257c3ab91350d6a1e0437889f7233229ca378c6f10086280c619414d9d0a42e4109907a814b02940a6874d08ee20dc8fe8c6500a2109c23b84df034605023a6c0a50a721d343c3499d938a15ac4e1478794f227744cc8d5919591d364cc8d59133a29448448693143a1e1c38b46938d261d32528c7b30f2716cc3c9499d8b822e523c3cb2f063e0b4c5e58c4c8b8317042d991ab0f0d266e06d81871bb907e618f81f892af0ebc7f5491b80a647f2383ca0314c51a362388d94829b053402980a523f90536346814d14290d3e4cd899c829b031c29c80a50a36140c3468163046e20dc0718431182e033c066834f040e2a2c383814d0942048a0a6c6190942430462090512026037c0a6913e8e0f255c22786d70942216c48d901706ae4312346c0a50bc32cfc4cc89dd09f7453c53c422d863e0d6a0fcc98706b2243a091d02322120d5c86940a5818e14e441b85bb04760c5452881231536169428d83fd049e148c04e846b094615341a580a504be0ef42aa829f087613ec0df87070d1a089a091c1230a2e048c2818097062a08b2091ca8b018e146c0f18a510a7216ec5ed83bd049e023c1fe81f9024611045d68315170a44ea091c08f03f220dc250853b07fa16c40918bac85a70b4c7b741238bc2023c0fc8a15106e128418a85eb089e1d6442d86f516e216442248103170a048c5ea4b85811e2dc404b817318912dc60fc8a15170a2dc25edc5390516023c0fc8a1517b62e145d3c2d31ede2e9a5c2c44f10b6457421a8a4494a30c5406385390b7614045288a9b0b4e109c92383bf071129465458501018e146c127802f062a14e40478be5170a294460385910bd61d6437a8b1d142a113c1df885b019a11248e38fdc970b031c29c85010a36093c5c24c339e1629825c2cbe5005e00c418a8837170a33041c28c0717ab135425085910bd62c743ac8a150dea113c42d8c330892246c08186f1082a05f48e380cb03362f5410390a4998331dc1c44c07975a2eee5188bfd1776303c6038c1c991b14944db4b85811e2e142198bda970b023c5c2838897cb025c047817318ee1dc40188389086612845ed8c49175a13545f24c4989422c7450a844f10b630cc48d86f1082a10c406780cd040e0d3c88090c121063f9488390a72026061c13f491b871a246a5edc1f9142a2dc45d64bbd888e216a5b8c9990b6617ac5b885c10eae45743168f3d14c12dc62278a6517522dc25c2c37f151607e450a8bad1516113c8ae8bdb10b60e345de4b0d92ba301c49d4a5183f228545c28b0d029205f40818c49252e113c3ac8a030dea28dc68b8a50961b2c34624cf2714e92c3694b844f0eb2186435e8a0305e62c32501d18d097e15ac52a4407880e280a5c2cb8512ae280e50186f0970b255c203c6f103e60c7c25f8a0083f32ea40fc8406818f16ec06385ff061e249c06385ff0b760c3c54d81f100aa0e748c080c7012e17fc2dd830f153620dc28c860f0862)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x176c3fd85dd0fb220543f185e50eae1bfc1d8878500be11d408c84e70fce0a3c2fb87fe89cf1fac3cb87f3090207cc3d980c9018a01b424b84d721290a3e24085b30eb21d5c3b086f50d1e35bc273803d01b601d43228629051e13f431647b38bba1f642ed87fb0f5307dc3d441f38f2e1fcc3f584810192031426e8809098207cc036806f211e01ac7dd84f121da0a9416e87d883e71fcc3f588090982032406284dd0f2e120403681f3212a0fa46a341f38b7e07cc3fd85df0fb2060421a846d0fce01ac7de84971a8d07ce29281f2830313c415281810e9d1e5e6b088028f271fcc42a84c1097e20f23c7c4b723211e1e43084c110951e06238907c8e9b39542928e808e7f31ec2954707851a0c6c15646db8abe1c9c39d8c810db6076410e82528de31d6437a8d6e8083010441d847910b1005e01f80168ddf12dc6f846db8abe370236bc5fd1b3d1b3e2af87c68d9b035c42446878bfe280a227c5d905c20912224c0651b31101e0318d9287df062c541439d80c6374216dc18902e50b4e2da8f70857b139463c919e852f0ebc875426780b20e72113c4930dc90796268859683ab0cf419d80d082470c2c89b410d835a139a070c0e1013d042618f89fa814b03046bd405da436191a021c0a5021a0c5402184b72031010e29c810d062a02942dd825704b6071c0ea80430212017207ac297238d010e0ea810d014a0c5412b804301ea16ec30e84a1151605fc17f8bbb09aa2a84528812283ab12d408680a5062a096c12b8ce3008608ec0b18bbb09422a2c26a8a5121a6425479281e50a9e3aaa021c10d062a02942dd8043044e0754084ca9b14f605fc227810909b6033412cd27101390756052810d062a0754113c0431c5e04320f2c21305ed075612d81e300b905c628181d48087010c25a80a505a631dc2508a8b1e2a43c420090e2820300cc0ab8304808712d454580f5096a010c2038b3f07dd017612b853b0471010e25a8b1d021a0c5407a82e505260b4c25a80a50202017428084a115162af463b875903ca1bd421985a10702095c021810302e21124181885b1b69010e25a84d5157a1d6437a825919c61d843478c77044e010c0bc82ff02460a4c25a82ff05b6045c098883f04ce18641ab89332002084c71d42678dae3a448419101082a3232021c26700860d5c273426790b612fc260838d16d109665de9112844f4314787840121a1017608680f505ca0a4c16984b50c0a02942dd82670942017428b85b1088245840ab817880bb0a4c18a82c3057a0c0c0b88157028201a402e4101821a03d4172829305a612d418a80a517362084617810100ba140425084d518ee079421982270f0e2ccc89184011e4907961c4810f88320efa02ec31505261a1c0f2805c8203055c084817880bb0c54149868704b2146c1178ce30b56167c02e803302ae0424080405d8526043c02e8131139205e21f7c3ef1bb50b4e0868315014a146412d4267862a096a113c7590dea111c5968b2b097e202a0d9c111092613cc0bc866d08b9043629c85bb01ea04340d9861d21121bc453c41f9863e1c5a0d9c1b30b6616ec086861d13ba099c9508abc836716ec086861d044e06cc07a81f90dde0b4a2e0c5b31bc1161e3c7847d09122c7a169c4770d9a0c7c2c384f283f316cc36d86ce821b089c0868a79213e2992086c1f101ea089c23b81b3021a3f440fc410d83e203d411382d303f20e641ca8227014a04340888178821b11dc044873f0b8200b408645c188ee05bc8e380b9033601ec0a042d383e203d411381b3014a40640fccb9b05a607e2113c539044d13ee24984f2844f16ec113861d0b82277413384fa8b8303d411385bb0c3a170484486f1943a282418f8a5914e229d41f98ece8d9b16cc36689968d9f16cc4d086cd8ac2378230ec5ff0aff0c3c54d434f8ad23e2a113c22714f207c44ee914f04cf17ec2fb8b1a844f14e40f880f5044e07e450e422783e203d43c98227069e1eca0fcd0890bea282418f81f90d9e1b3431a91350afe1874383919e844f16cc3d98267063e1b5c4ce84bf044d1bbe2d986db8ad23782343c089011645da340d0990f2e40ca309c08d0ddd17a60d283028847108c84e8f0f048640fa211c423047a091c78344239dea08fc81b426784ce264a0f7c4a3013a07bc21145e1863627da227c60f256a05fa169c5b3167e184c34341b58172472a0d9c4b705a603d425a85390bc228545458d5903660c7c2f4844f0c3206d22f4d08915f62f2c7aa8b088a9b09f410d42d3896a07c207ac0a50b760c4c07a84b5153605fc0c187cb06c903d618980a50b7603d425b860f0a9a12dc2dd83130c1e16943eb878105a6146a2a6d21906c908de0e3823685a70c4c0bf818314061b6a0dac5e90d0d03d60da80a505a603d4189825703c61a0207aca8b01e914ee05d88a889b706748e340f585a60c4c6ac853901ea0d8c18c853a81eb356416e80f50a9a2eea07acd5901e911ae0168ae685a706d418980a503e235dc12b836519c20bfc0bc8137020604ec545833106320b4c5dd853912be17943ac86f50e9a16442248a4085a70cc419a83190de20c6429c8a6308d60b4c26d446b88d6245425f8eab1a9a425248acbf917ea2afc2b581f7212d1eb65e283f317b91a4e8498ea704264342169c4190d262eac1698c0b089231c44e146f18a72) (ReplayFast.packedGroup 6 0x3af2143c55504be020c64e823d0d4e497432e86ad25662c441918286967b0ae475e43ad81060eb259dc185031a3b2438fc41b09de135a0ffc1ff0e3e488c00080b69667083c1098eb50a9e375a598cec7165f04f475e4b199d622c5e0c38eb295c73af409881351bae0f247634ae19d66061c20e8eb095a704c475e4acd8a4a0db420983b6902b034420d85968fbf20543ef484990922c6418d8ad2952f2b345a6831b162d2a1e5438a9706522b8a543c321063e2a1a544c84906420c7c5444a95952a0ca45704b2d81b606ba595c18908d2047a590c4150cd52c7602881148747016c1d149dd80b204524d0c9dd0b7216f44d08479090228fa4d0c5b9163a268258fc13b189d2c7623e8a62963716ec2de839a962309ac65e4afd996a0e74008c01107652a1618f8321150924a61908928955f2abc57e831b16612c0e5818abb06362cea587c41b036a1372586c2e105a120c6027807a8743007401883a0903b15845a1408d843e0234043808b0112024c7828ed707e6052c40e46e78dce20c243dc087011621ea374c6e90da915661f985610ab212aa57dcc311e5505a67728fbf02d23ce2573c1691dcd209e6d08826957b021c0458abd15ce377c11e8de495cf08fc1218e4295cb3e1c15290288183030405f807d06912b6e19487169583059c0d84abd9bc639041238e64853b00c4017829c954317f43074a998732358a549c393147d27762dc85bd13ba28ca541c0dd00e928569628288940716e42de8a8a93bb2bfc522497f920e29740ed897e9397272c2dc8aff149a39c452249d5842633d24e5c5bd146527260b580ac938716ec02681ed038e07a4305883704ad1c1636c8704934316f451b432f865e18a24cec26f04c236024cac26103f9264e27a8d029323157c754495f834a13ca294c5d10a5124ce0788842924f025c12d491b8bf6452229bc5bd062a249a162c5b10a6e07441624765803a1d92162c277058a08122f4c19f0bd10a8e0fb82a2922b018448a41ef8c0e094c0f7491580c6019c70b48d7831e061c70548a980c2037412f84a4804700c40148023003a0c3c5b5489f8b8a12f48c54703886a172c30a84c108f21c0a436c49308c5199e07481890ccd218625a815a870b183412b40e1809203821bcc38506f20272258c43709ee0e4c04d83f30961216602c845a909b35bc21a9192904310e468d4815909a20544104855848e03648bd4461896e1182426c16b1041212e0b581651da921265a88ae506522a6241ac41310691c1e2e881f70e0d1aee897831b0d751ba66a186e8908321040b481651dd9210676f816b1f8d209e4138ec29047208c75b483d8ee620ee00f807a90633b1c79b81671e8920ae79981671e81209e7a181671e69208e79681671e75208677481651db520560b48fc2901f076c535480b93de076c4b847ef80761fba358c63d0d61202601b80948fbb1f7422b8453055d200e076811c82ff0c4c0bf423183a608c23fdc52f0b611fce0c58f6c8fdf085403947eb88d212323f3c3d5255d1f8e1b8840b07691f8601b80748fbb474c2598493028e13cc0a0845d05ba1f6e0d1884e8f8f006c3e347d9851a0bca3e5c19f02b11f1e017839e8f6700c40178ada8f53227c43681f711ad1e9e0e6827304091e6e36f83b50027003400986528f2f19c43be479386220d923c6c5b5101d1bc623e86f1185d1e1e0308ac08f0b022c04382550f4d136629a84d88eb700e4075816501b6054402e80748dc7104465f406981ca01a40d282248c5b022c13980d08c53102c1b883b28c470f54406459181d6061c0a8451f89c6063445c44fd81ee210a273c1970eb511d61f580e508e713bc60b446d81c6105c8f5801f195d0ec624c915a83e71bd4371406ba0f60a9486c40418fe601043cb806b101211dc3a784c1231101ae0208797002a20c4035884c830315947d0406b88ee16cc66585650a8a2102020c7db1012040c06480c509ba1fcc036806b03021fac2608d491ac2010484a8fbd204607cc3dd90d283e713042788c73107506063f587930192031426e85cb1ac21fcc03688030fde120421c909503021f640f981110f1907ce3f787f3018a00840b1815b1fda052c3ee8e991c4a1f8202fc05f03e611dc03580690bda051202fc7f303e6017c24087ea80bf07cc02f85a10fe611b41d8879a88db017c0f9847700d601a40a28dcb10961fcc06480c500de01ac3c384dd1f0211a480f43b18762212a116cd4304590ec623b82af008107ce3cb81f30fe61fac25e87ee83e71fcc02f85bf0bca1d5c89a87eb03e6177c2ee83b1104620ac7ab8826876317742df85e50ec21a3c08685a310121e34278831f06321f741878303167a1fba0f9cd470fe616fc2f287610d1e11b408687eb0eb21bd402f85a10f1a0ec40f987e68763178c1d8446d80be1f821d8c06b00d231f40818e2a855f12dc61041f3896e04447cb405f8fd61fcc02f81f30f2e16fc2ed87fb0bba1f6425d87a9090217943ab86b50be20c6419b87dd05470a34156405f83e61e5c3f987eb090216fc037806d0f66017c8468d470e9e125c3ab87e70dfe0a3e21a847280bf1fcc3cb81f30f6617743ec85db0ff61fac24085b30b7e01b403485e50eae1ad437f828f08ea017c6228e610c46398c72b851f054618b2147c59108da0aba02fc5bf0f2e1fcc3f5848103e6)) (q (ReplayFast.packedGroup 6 0x49c292814f0a9e3ad2054c02f0152104c22440a980ca049c19180a901ee3ac404080fb01f20ae4017926b0d6623bc1158ebf0e263aca115c0cf04ea3ae40df802504563b0a191c0f7163108ae6368c6b077102a607d80f9005e31b463580a908423b2c11580270042002405480d101a60c8c75b80f71d620ae42928413162e2b8c3cd44219d860ee61ec852c84570c8c0d58eb681530c8c75b80a903572ccc75d40a982a202a475c840906463adc07b8eb10572106420d8ec31d963b2429281930759054661d8eb2815302a475f81511d7a0aec570415198ee03dc7588081057210241918eb700ca129433e8ecb249e4934073802d1d8a08e417381551d921084761852506e22b8c1da40a981ee3ac40c8831901f2039c0108027005a0024765822b01a6034420c841b082e3b0c7648ec50c32129c05486ed0e220ee475c40a988363b2420b8ec5094e02a433e864902a2132c0d58eb284573b2c1918eb7005e08ac2928449970a3b0a115c0f71d62064418c83231d6e019407c82b9005a0ee475c81bf05da1124368822b1d7a08ec2aa81311d8a375c32783ad042211ac75a464f805e1024657444981020ae492e92b30826103c76183dfa2fa3b121dcc23919d208ca191c323005a081215cc3b904ba00b410283b91d9609c415c43b99d6e098475d430999b23082174c18901ce000c65c8bad077109b675f818b1d65074e01e836d08260f1428e83b50dc2193c5418eba8383036c03a41a199c63ada05fcb311d76474c05f8ec31d820db41e28ebd167e3acc06f81311d5e06242348b71073a0eca05fc7b901ca20ea004ceb3017e3adc75d826101be02fc75b81c11d920bac0e9808100123ac40cd819d1d5e3afc13682a5034107060e081a31d5d07060cf8eb1034a3afc05f8eb7054a07040d0d1f51d7e02fc75b81a11bae153c75a8bd50ca9074e0d08dd7017e3adc0328185094a45ac5698eaf03a63b240d2819f1d7e070475841d38342375c75980bf1d6e09b465c819d1d7e074c224426d8342375c0c2811d03a7119c59841a1817e3adc032818503a63afc0d0819d034a3acc7578eb119723b2406d808104da0ba476182eb255e3aec7608261042600f491442eb882a3b2a174c1d31d7e06747588081034a3b240d08eaf017e3adc0c2841108e20bd475d426d87860f8c1ec8ec11d8600f43d1834c83a73aec0e98eaf1d66036c0cd8eb10102068c76480bf1d6e084c05f8eb704da01940c287131d962c8435541d3817e3adc0e982c984263aea0e9c0bf1d6e06146dd80dd1d75073e0e98238839b0f5c087412781be3aca08fc0dd0fdd02fe0e680bf1bae0c8c0e740bf817e073475980db03423afc08f80cb00e619343598127040a1e9c0e28eb91d6a0ba475d41278646073205fc1cd0196031405f8c6d18d600ec01e8eb51d82071410382050bbe0b240938b4e85732cf475f41cd85722cbc0e642b99d663abc0a08ecb1bae302c15c803b136e3ad215cc11f0e2a036c0c282b900e6002466f42b980c2047c0c280db0e2a1c849148eb104e2067475f41cd839e31b46358143056a0b040e6838307bd07360a18ec71d5e073c14f8eb31d8611a459586750dc2073476484110d4d07360e782b50572047c065819f05d6073467642eb833e3ac475f83091d71073e08f80cb040a1e9c0e782eb1d723b0c6158eaf1d7a04f47638469186206940cf8ebf1d620c2618482ed124130c608f87a7019608140e780b9003a0bac7618c2b1d5e01ec75e813d1d8e11a47598ec909c610a44a64c2b9d7206840cd81a302663afc75883091d923b1c17684651241047e08f8eaf15a630c208fcc2b023e30c2615c0cb040a007405c915f1861047e61985351d963b0c209829f1d660fb408f8ebf185630ee06f8eba986702e40658207003a457a618cc311d65302e209840f1d863b141eb85528e2b0a7c3d38eb904d6020c0658205038a3ad400e820b0172457c6eb87150826302a618cdd7136e30b675a82151d7530ae0c28271082630942388ec9033e3ac465c8081080d30961ce8c99010600360068eb9076e147467149b79bae036c06581c5184a3364761851d1d96104c4db8cb31d8130863f78eb498371e9c0418eb898330a7c10246538ca602de3358005016d302e29a8ec297972cbc6eb42d9834204a208fc27701ca3acc0c48bcb23a601ec0348ec1003a3b241b6820708e2147416c811e84030f6c41d914a824314741398eb901063aec765806304ba336c33586570cfe15ec06780cb0c22186476484dd09c23acc1ab81b6801f065403182a50242493c93d928b001e0802090c00900160482474c255047a08544744c0786ae19ac33f926b02be0a7c15f832b0c4e3abc1738eb1080e2cb40738bac859706240c58eaf05963afa601c25f047a0a125f4c4e1036d1ab623886ac97cb06347594bdb85fe34425eac20f1d750f7e1ef853519360eea5e5c019016a457a5dec3c909de3b1a5ddc2e7175b058c0ac4bab8316098c3354ba9810609a49274b95972a2e8609a8ebc97372dc47614b9598da31ac569814705860adc5b88ec307062e161ec877296e3104c7654b519d7a0afc75b4b4f8e5232c25a6c06d18da31ac3f780731d6a00d40e2803d00661ca47604b439d7a0afc7574b3f84ca3b2a356c1291d5d0bae17580bd07be00c48b746a7997e474c7604323857e) (ReplayFast.packedGroup 6 0x4c0698ae3000d00565d0800d001204a45ca829f0026034c05e80271bae31b46358eb3028e3aec15f82bb05860adc75b8ebf02c2084c130818b0a3a07fa009c0af002a3b0c09380771d8a3b2c00a8ec308320024037812104da32ec75c855500263adc0368ebb04c2009c6eb821310360782090c0771d8a021409080151d8602bc093c51d021d04860368ebb00263adc13080271bae084c09380610ca502be00a812080ef005407d406d802a3b0c765840f07bd0056006800900da02bc00a8b95025101b60098eb70042009c6eb8ebb042609840368127000e0f247638b3b1d6501b60098eb700423aec13080271bae084c093800d00120054094829f03fd00862928eca802b3b2c010851d004e375c75d80131d6e3abc1308213024e002441a841308420f2400a83ad08e23b1c75c8ec909de106c26e8cbb0f85008675d80131d6e09840138dd70426049c0308ecb0a4a104c3fe8652802701b41398eb91d963aec09380271bae00841e180771d6a3af41ec83e907c63b0c7638ec103a6004a090c3d91d8503ee8be8ec280ef00ec10a80770c9a1acc6014021804211bc7614021804203ec8a98ec481f701b41398eb91d96008420982771d7e3aec09380271bae018407d82871d6903ee0e28cb28043009c6eb8ec1078e03ec03682731d723aec01087b711d23ad2010c0271bae01b41398eb904ee3afc0108eb281f701b4765841304e63ae404182771d7e097475d8127004e375c28e820302423b148a98ec1007a0db41e380fb153904867658eb90106009c6eb855506e203ec49c83c71d8232cc75a8255047a23d207dc51d0826049c0138dd700c2085475a8ebd19663b041e381d3076a3b1c9268135249e0654757406d80da3aec09380271bae01840048c6d18d61f54762808502423b0c07d840b06e2085475a8ebd1d9633646708833057e0ad416082650a3a14bc75f8eaf0b620654927924d076a1c041e183c9078e3b247638ec1177a17bc6cb412180da002420c80d1005614d43a340fb80da002407d8ec9083618b406881211d7103ee75d8ecb17ca09941b8840b010a049c0138dd700c20034004924f249a053c38080fb076d053e1328127004e375c0308ae90c8a147418441219d9615543de40ff83a2081a07dcb430d5902fe0728200816f099492740279d76009c1f680a981ca20f2013cb3f024e3b2c1f68ad31d5e3acc05f8ec9082a062476187a108e20074027839d1d822b341b68eb7076e147407d8c2480433aec134821d01060b2c06d829f00da018400680090042085475e8eb5180e0714204802701fe01d40548ec100b602da07fc40900da003401a803d1d8202de30984d91d8a102c761402786ae191401386c305ce0caa054c3c3078e0bac7618ec90a6a205a013c00d0012191432586c30c7a189c5968bad1d610086165829f1d76049c0068009167a3afc1ab802700423af415f82c1056a3abc5a682e919bd009e75f8eb901123ac47bf82ed0f5d0086165829f024e0034173829306561b140af92810ce62d341678eae8027104c7638265024e0f240098eb90106008475b8b331069008676383c919c21edc75f82bf1d5e11a40ca8afc80270994093801319c62ccc75b4013879220d40d0400f831a333a006c02f06463b0c00684090816009a006cecb1d760c8c76180211d6e14940068ec9001e048405b80a91d5e0ae4599822b0025003e05b80211d6e0c8c76180a91d5e0ae40a88ecb0a4a003c75f82751d763ae459981e10d2a1b8466a8acd1d8a454c76040b782a202a4757822b044a02a475780211d6e03fc75e829f07723afc1918ec308d23b1c03182b9249e4a0422480b71d76084c0a740b780423adc05b8eb101523abc03182b9005a0eb475c85f3192608ec1aa91e31d7511260fb83af00f22f2a1dcc0a91d5e008475b82a501ff02a475782b901ce08942034027995e3b12010c00d1d9200841398eb901060ae475d812701523abc03182771d7e0654335867f019e00247598357032a2fa426b4021816e3ac407f802f00360084013802d18da31ac10282070a5e24ba112c00d1d9200bc04291631d89048601080270012034c112400d805a112475b800d04ee30642248eb7001a09dc0548eaf032e0c8c7618471016e3ac415c80e7024249ec0418bdb1d71048601683b90a3a081a006cebf06463b0c07380a91d5e048427386750dc234042248eb7032e11c403182b902a249ec5d4800c8243112475b8ebb024e0a7c0548eaf032e00b410481210409112675d8ecb024e02a4757819706463b0c23882b90843149459980138dbe004c1db415588221a3205bc0b71d95053e09e8dd6816f05441918ec30826055475b80a91d5e063c0408063057249ac4778ebb1666053c01280b71bad0ee61918ec301523abc0738021004e002406980d10836105c76488a71d8905560a88155084200b407d83b888430c8c5cd4155805a055413b8b3d040905560a8851d1d7e05541918ec31d96104c1dcc0a91d5e02040c780e70572101a0aac3231d863b2c20980a91d5e063c04080630572039c017802d00120a7c75d8127040a1e9c959926b019e3ae490d865705da32bc762855502aa15f44958ec88647106401787748457062475940fb853e0822054cecb1d7602a475b802d01f203ec6368c6b1d7a0afc10485330ff502a659980a8829f))) (q (q (ReplayFast.packedGroup 6 0x32ea175c5a10f610ba60cc861913550ae613b820a83030ddc8f64123857229841758a750246292c24085c51b461792091c2eb14ea292c2e2812314d20ba48b6818082470ae4530812314360c8c51e81ad112612dc088837f145a292c174853914de0c743af87570cca1bfc1b08461071644921b0c2b914c210cc1b091b086ff125c623432394960ae453082eb14ea110c1918361897a295a18ec2eb237229d217ac67922490af626082bc8593130417a42a38ba60ebc27a81f70a5508062e882a28247080453b812314d2150c53a82b914c21514516848b1a8a3e0a100c12314d20ae4530853914de150c3e48a7513e624342e181f70bce1d7c3ab86710d6a1bfc1648a2d09160c742f88a4b09760ebc100431d86320cdc1518a0685930b24091c12305d30c7452541238b6a0ae4530812314ea292c1748a7709820d847e7898485d3292c0918a7505d215941bf42e99a7231ba091c53d14de0ecc1718547024628b44cc82e8876714f45378c6f0a8e0ba451643ad89822b6a1b0c361073b0c643c9437f8572185c530436189e229da175d16d0a8e0baa1acc4bf05790cae101825a864728f452585c505722984243918a863b0ae4530848108fe29d42a38a2c861313d43e242f5835a1ba2179c44f02510bc62598491089e0bb6427884508b90b0e1898368855f124c15742bf89ea14a215cc2b905860afc6a88a74857f0afc23b82b905861f3c5378429145a12742498a75149628f46b290f285870bb41618a74857f0afc15c84f285db266421482eb945a150c29e8a6914de0ba62da84f50aca45a43e242bf885228b415c84b3147a295c244838d063a1a243b091b914de1f3c15f42e7896613ea167c5bd18c10b0e1618a3d09660ae427d42c385860e341c98a2d0593151453442b98572295a161ca770de2292a15fcc2f14ed0ae61648a3d085228b41c682c3063a1a243b082bf057229d2164c2c309de109c2768429057e29d43ff88010592224c1678b3705ce0ba44c28751012632242d984df05d60b7c2ee8ace85d7295c4498a0723ee052c77142e98b7a309c637914e85cf224c52585bd145a46ac2b28c2714d2281c52b91f7029614e4537810f12ad0b3e16488930b7a13b415f8a750976134c0d28a5718ee29dc04e82cf2356309c8b88a07143607fe0a5831f03fd0b3e15f8a7509a629dc16191c885930afc53a8a4b0b8a16f416184290c3a31bc16784d300860b22167c5bd0c3a31bc1618427057e29d42d987ff10022cdc26f85fd0a6e46ac66189f305970d1460f42c9830229a2161c429145a0afc4e08a74858346ac7d042bf8a8e28b415f854314d10afe525853d14de0ebc27a85cf0f8a1c9432f852b121a07dc22789f285731d3c52542b786220d8215ad1d302810ac61078854850f16d42db8b5e84e7020c94d426d85aa0b5c13b80fe84d313d473b422ba34a0ab2112d06f078a41b2102c31f0c29080e0f492b903d908062e78cdd0a5507fe8db87790d7a1c2c25682f283fb023c11f868083f70e0c8b741e184ee22920e9ca2903570e4c51041a1926206841c6893483430e4c49841618822138c23283b30e0a12320afc31b06522c9a0a8c06107f1053e31885890a15049e2ad86bf05e10486028873681f703ec090849917c1048609080fb096611dc093849922522ff2093c499181d048607d8499183903ee07d8bfb0966303423b889f17bd03ee4cc85b30ac211dc65640f595022a42063ca51181d02de2af878c815f294c482897d0d2e2952055c5c5148501e61ee853506fd01de185836280df0a4c07a406d8b4216bc16a40278ac20fcc20188208043079459a4015a2ee0c040a482b080270c841ac400d88fa38f2005c1a509b9002606f80b6800f0c4c1b24005833a05e2000c001167e3aea001c2e50bde0502000c00100063b145b880fa8007103c76540018012000475b8003167a009c6eb87d11859000e0038eaf045600240008eb7000a001c757801301a6009c6eb80612452000c01d84071d6a0a7c00640058106020475c8bdb1d6100060d5801301a63aec0058355142a06ac00980d3004e375c039801500020012005c1ab0012001c757800b0456001200ac00704563aba002cebb0356001c757801301a602f40138dd700c219ac927922905ea1914945800500f207f41e183af0a3a0efc761400b800e3abc00980d3004e375c041808101563ae475886a91ad9002675d8009004e375c00582150426008475a81c51d6d002e00980d3004e375c0038eaf1d7e06540058dbb1d6d002e00480271bae002c01d8eb5001b071400980bb0409002e0038eaf1d7e06540138dd700c2004c069922900123afc0038eaf002602ec041800100163ae40068eb5038e008400a8645244601b44198eb680db0a940fd4021802602ec0138dd70426081475b40158026034c01380731bad003600480071d5e3afc0138dd7042a003475b82a50f55003660d80099d7e005475b8009010a3b140418eb9002602f46368c6b19c63af429785df056a031c2d84009853e001c75781950026034c0138dd700c219ac927867f1a02001c75781950026034c0138dd700c200340048eb31d7618941ab83ef1d622eec5964015800e3abc75f81950026034c0138dd7059236ea003c00d001204a45a880151d86008475d8261004e375c10980151d8600340048129172a) (ReplayFast.packedGroup 6 0x1ef63af800d093216442ea84b30fca1bda35dc75f001a16442fe8537061a0b3c1778a29141a16d48b68887144e39ec18c91968b231d7c0068091141a164435d84ab0f7a27942da831b11fe25dc13e891a8f7b16d48b68ad914fa24744c7856703b609f430191490d3a0c6489387c315e51aee2c8800d0ebe2c8c57889a5126a1ef413e86bb043e2e222c8c00d0ebe17f429b80910a7a279444389fb144a052c5068a2b0b2223fa3dec091153d1e3e2de878e8ebf1d7c51747b18a6e07c237bc6c10ded1d7e3af82ef8aca0bba3afd16d050e288a37bc2df00411b0626984f28d7f10fc22e466d896e060a060c3390182075230fc4db238e185e2698572855f0e2c3804295852a0b5a14ec29d03f506ce25b81b3055e0444249870109e60154336875e889716742d186be801b003451042878b8a3b820e9c1db0d2e09f430f400d801a112c514828722da159431886c10dee074c29e861683a7074c6df4453886a3d82020c04108a500ce0208032876b01041da431d80820c72010c04100411ebe02087d48f3701045a7474b808220523a0c04116d5075602081d482030104080429580820a522bfc041228d0c16020830489d3010465d44b180822cda068c04101a110ae020842a887f010421f444b801a2a2c14384b1001a13a2177c56117110036006853d089e15fc1778a290baa0b7c1cd85651aa212ec2258435086e2da2225c3930e82112c37c86631b7e28aa3a0c20b13ca28ac51288ff03ee36fc7fe872502ca47122bfc2ef001a15fc44347098e6614a22bfc5b90bfa15fa006ca2f14520a1c8b685650c621bdc0068a228c5f0c4c171836889630e4c2b2916d0c62313437b85851f4212c230bcb81154e2dba274d16d17162dfc5c485610c2e2db2258cb83154e2dca04dc3930e82160c2c284e9013512ae2b3855f134d0bbe17782870c5e2d6c5b184ab096118be17782870c5e1c247668b788e130e4c2b287b10f5e14f45c6466185c2456a317cb77086e2e24258c9b31aa112ae21c8b5885df0a1c8b682ef16ee2d6c5bd85650c621bdc0068b6885df1e6c143916d0e9615941778b6316ca0fcc31b868b0f7a2d843e784bb0956161477042ef85de1f3c25d83930aca12c45c889811ea90bbe1438437072615948b687d907e613dc25886cf09761c9433185970e1219842df913d0aba0bbc31747d9a2da264c5c647bda2da3dda3a5c79b050e45b45af8b8b086e2e242b083f3103a451425d87cf170e170c27c874b18851e6e5788af515de2bac1c985650f363d523d8d1c109611ebe8b689928f5711f45ba47a596ca0e4c5c547a39cee37b471e479b95da11f45754791893a13ca3abd0eb20f6149487a40c98aca1d5a062c3111b3d01060208d4680bf1d647198122808310a402f8041019203143c8478d8b7a12cc550409f814e027a3bac2111f191d7e0be883902f11d6e09185611dc11d5e2fc863088cf119c7d8474f91ce0dfa3a0c5650e811d1e2b2899280d701ac7d445d78bae15c239bce731c2a39e239ad045205214948264721842a397a38ac4671f5d1c4613a81ce8e0b40e42f7903e8e0312dc23144538b7a03cc22983b482d305a457d46f191a6233426288da8ddb074c1c68a3882d305a40b581651da51b8e05a807a8dbf05e40f891c68d4b08f477943538b2e0d4a328d00b1f46194478841a7809a069c03d80bb19b2071435246d18aca381a362c30d06010556040815488cf1b14238846722011b1688184692211069e2a281a6806700cc22f46a78b3a137a031c06300ce3e72332c04d03d9069e02681a68a1f17641708d750a1e14f445b450f8bb20b844588091115e15c424f88ad0b9e0ebc2a18867116a1a9c1e7c39109ea1be433186650ce2143c1e782110a55024617085d901211a9e457849f115a35fc458457d80a607b20cac3af104d0176210805d0d4d064646b8e1d031238220c7c191031e06240ca8fc4832315f40c381911ef115f63f98f68844308842be88aa8d873d4c60246bf866e0c2c18046bd9222076c4c446b1949e11f452046ad9dfa41bc11f90668d53101c0bc46a78072036c03946958106097c927468d88ca119c7d6467993a2274c2b18c12879b268c73c41f388f6460c0f983cc868b0d143e1422b84560d6a33ac6b50e0d16462c88cf70e0d19ce2da89908cab24a457b46538ae61a3c25d810c8c9f412485c820f20f518b610981a08c4f021c12a462599c6095230ac02f003e045213cc7b704f117862f0868280db01b413b82ea844315f4110461381be0a0c35881b68bc334041bf457d8afa178445e45f3a30227722f0c3291135177e06a87a48b530c8418f89e08b371784505459186361f622bec31f0636228a2add135198d09b62d6826c8a6716dc480452f94ba223c0d68a168a5b2a1c54b41cf8b46166c2d485af039d03e607c82d8822713fc2e98ad6821729445fe40338216044c01943b3830e0eca27dc47b1e5113c60c3875a89cf103c58844d98b963cfa0f7c5ff03dd12b604188a8864b032c192446181aa1f82224c4650dc510860b28590880f066c8f4440381c62b7a080c30f02010fe62b28734836712d40d9432586760c9213fc41304fd0fbe188825a87bf0c2c89c43dd83d207b40e3838487730f543b843b580ae46b21d9c0d715810dfe0c7880286c308fc404432380c60654935431d833a)) (q (ReplayFast.packedGroup 6 0x8e11780228c4f022c313415782ae45da3e1c5c107691c2653a8db68b8300c46d745858ace1c222c1c4c11195156e640855b0e49052e2e3814b10660a1c2c1414b829628b467e4583906617040a58a2d17ae2f4c2fb85831dc1092e049824a829716142b285c702960cfc09185f71dc21f0c42245858aca170452b45838b0a17742d980ab160e45120a5c12318de15942d98ee10b0a17144ff8a43029620722c0c51d0a91053e2d9814f0b0616046814a658bf6143204dca650136290253bc38f16c11cfe27a873e91f317f43c747ff8bee1ffa360c5f911f10eb62e583ac80431b0401042e984e20ba215ec5cb057929d61e38daa94df060c07884da94d30ce43c946f58dea1f242e342af88ee0aba530cc5f1af2085469746f58dea28b4536856514af26646c18ee094a30c4490f42d3a52e1d642fa82d29497474c51ec13708c5231e463847d172d1226244838d0bc928b629c8a2c90b317e42fb8e1b17cd211e2e285c3108d1bd641985c08bcb16cc37a87590bca160465146f58dea2162516c83322da211477046b9819e1ae2510c2a910ba3922136c5ab0b4a09b250dc313243d28568cd890c86630cc43344a0786621e4a4f0c3250469052e521814b1115274e8248e85042a42e2309c26306ae184a0afc0f502be0ebc42449d18c1a096a4e0d16d229d26de8209073041e42c242cc8590c6926ce1238f2091e3151402145698aca15a447849ab89e6068c15a49a7810e1c84211878483af16c40eb843e870b1ce41c248f790e6024c47b485d8552396c1078e748e0f2d4c1f98b408a0f072428346b78c6a1adc383473f8ba207dc39f869684570a3411542ad841e0ab2429c853118610e4462470983b6143236dc4f70db61c22429c437086a232a3a3c3930e8d21064208ab90b9e2b42420c5d10ba62f62415c1290281089e21f8226903f07dc0a58fd48fa7172c2e48bd08f4b2e745da83af16c91e764ab87a48e8716d43a1408d90ba1e7440f87d3011a214a000c841105600024d2d1d90b39265e8fb819d033e15ca3ddcef11e1e37bc77f8ed10f763c6a18dc31b150a2a524c9cf570ad61b6c3bc49918b6a264a4c2cb9107e62dea34dc991130a1a6a43cd0d710f222fa4c8d0f91d160f2487d498f984636a24c2c3cb078a3a324c0c0cf1c050e262d0859f07110c6e5898b4706362b1a07acb0301ea0ca45408adc92db0e3c5544957871e0e345d94951955e2a3c18f832114fd14362da850c8d373a441e3910082171a6c5f840c794a2031c08584bd17c121e61c890d487f714642a443c1830e06241e0887907f5085e8608f9f042e41c2108c2111b0924e6490896a8f33024c1f98798926b0e4461e4931896e0e6a486c5030a3508460b48211104518ee31d890c925f396c1e28e5882ab09840aa47218e42357c6d98e4c8e4341c4390902e85130984144480392c6250c40189688707043c1c18b848a6314c472f428981ba084c14492c500e524ae4d182130a63421c1e3908c870714c41c141b781b606da494c47707960f244d1821520a5249e23890ee92430fcc4ae490d921a438a48ec65f0de5246e0679272921b3a141e390ea8cc716dc31986630722142c2c68c4c91eb0e340f948ef9bb238ea474c38d075e07ca3ccc55f0f31239e10a88ae8b8f048c2e385610b6640b43ac91650bcd171e2e38122829f179c3ac926d0e4e053a470c8371ca914a627c856b0a5121ee43d892701a1120e4708489090628ca470ca2308fa2882463caeb09062be245fc8c3118e0ebc45f48a9915228cc2408a36880b0fcc20245c78ac2171a46dc30f0365235e00d81288b8f171c77548d38a76082a45ec4b70a8a1b5a45bc213216122d647e81db12e91ec62fe85368e230ef41c0845a86c317fc3d840c1866e030204dc4870135044e2e2811285f703541b042c785f61c4207cc2c701f10ac613082b0916317dc5fb414f8b6a053a457c0612451054606e8150816f17dc05b48ad81be2eaa3a0d14d0e8116462c8848309122e7a455c30f030522a62438e6a8fe737f43f948a7864223ea452c05702f109ce13781bf0aaa09ca451c5611801212e2d785e8902b0c4440a817a90932a2442448239046212c5738fc09127170c44942e9882a0ba244dc5f51135227e4b689af0ac62ec244dc5f711c1224e2e285c7156d219e40a82528daf1b5c021485b87e6087c0498f0490b3162c22348558bf617dc4cb48458b8a170c524483d80a6015c0c1435f86be183a41dcf251fda059c811483590b62522419c5610245206e2b48976902b1d2412b4809897a3022401cc3d12a1185e2ee83470c2d124e25985bd0222124c0d98701061e309c4cf818290030c7c70347ff8ac20fcc76c470398e61c0c0818117027d1fee1a387bc83d700c400f81ea8cab17ec32a47f38d862f8a3f7c143028a1f960258df48fc302e48d447d986220caa3eac1410576051a3dec425085a03422bec2530afa095a3d5c85908b91d7e749863483f710640fd442b834a03421a2c34509361b0421546e98bea473235dc5f50bee305232ac5f7162907760ee87168c07159430145918f562d9a1aec4bf0dd1057e1ae8a8d06ba057c56c435d8caa0c6c4948aa2801b00343af91bf06b912ae2da8d0286bb00342c885fd0d761ef43d88a290956289c4438a0d0b6a45b40d686030d420d7447f827d12ed) (q (ReplayFast.packedGroup 6 0x14e40c040ed82da115c277826720fa04bc1bb8f8f20ee03b41a6414582ea41d400b813907ca04ac0a2469f9b3e0e6a335d07f04ca41aa197cfd302da13841e584610c9618f4166c3b31ff105d62008c7720f105b60b6816302ea0f0c1978ef707da395483582cd0df50ee64548a56865f1a7c0b6c3b902da18541fe416d865e3bdc1dc816d0cd60cbc77b869f8ed634ec69e876e8cd703bc58e432f8d3e072c83a416da0f205d41e180171f1e0fa41ec83ed20f641dc72a846902da0cbc335416d8d3e41d401e81750786100477b816d1ff23f4c3a781c08d3f0f8c0ba466b91323bda0bac175002e1c7c09c866b077218540978f8f0ee641dc34f8a2308e2305c83e41758f1634f43d7817502ee1d8a3d7c66b0f5e41d23e1c7710d3d1ebe77b8017080206d429d87af20f11e2e38f83b909411c7e83d83b915161f0c83e85e320f619ac83a80171ff2138c407853d20ee0ef41df8571003e03342ec807b1b5119ae00b80590e3e41dc3c5907b10be41f4232866a90bf1e2c1dc907b15161f0e8ad89590f37068c3f7478b877212843b4c543073507ae0f585488cd7288c1e4866a8e3f0ee402c8768828b20c40a243b9877241d463b9079002e044444c864d88023bda1dcc3e3002e0ee483b845720f6116402c8d3b1a7a06d429d8c170f5e41f483c84650c1e20e477b864d0cd701ec72a464d87920cbe19784608c571f9c83b42cd847608fc12390630c5640a2141ccf90f8507ae28c8b5482a705ac45982da812b04cc7c74017802e41fa03fc40120e90106008812f1f1d005e0728e5501c63bdc01b80d30082005c34f8075002e41dc209809520fa41ac13280e51caa01840718ef700fe3fe4069864502a619ac0c38fd2802f005c83d804120ea038c77b83d703d502567fc818d01c63bdc0728e55082a41ac00b907b008241d4030885f25020fa404a869f03d7154c0e5c40120f102562308e54802f010483a906b04ca039472a806101c63bdc01b807f1ff2034c1e581c10c8a005c83e8415031a19aa00bc0d301ca038c77b8ff9008241d472a80370796070400b864724c641ac05d81531fa6059c17d809520c608ec5e341538c8e498c322906b04ca039472a806101c63bdc03f8ff901a6054c456866b20e606247c784fd080e058c17d81a985fe418a0a9c413081e41dc8be9078802f1934359864724c64a0483582651caa01845aa9029002e054c1238f4902c6059c1418fd3035203c442f8843082a41f2020d06b04ca039472a806101c63bdc01b807f1ff2034c69d8d3d0fce41dc20981eb20f60f240e086450c8e1934456866b24c61acc839818703123f4c7c780412052054c12381a916aa0a0a020c0e5028e03dc07280b9016a1e2c07c82cd0f361ca40e581c9008246d20f5c7e720ee104c835826501ca395403080e31dee01fc7fc80d307c21c7c9599263159a016c28c839f03d608ec3668f4908ae2762566c07f1caa00dc5aa88ae8e3f3fe405c818d0e3e41f2353c4e90d4d073e2bf81ce87830f041ff486d896621b212cc2590c1d1f6625a831307de20f43ec4ac78bea3e4a560c0db0ea9249e87b89271f5528962e885c915ad206e40d92a093b314641cd47158d1a1c82233c4670e29203e232880e902b17742e344d98982381426c480f878a112436e8643091d10ae20d842a8daf413485d82471e2d181e487880f130d07be00f80310bfe17f45128c77013a0d2c4ec866903de17048ea86070c0a150c36b8814944b17f42ff807b017a275c12c46c188721314360422d845a08122adc56b0abe156a093c329024d283614986c493f716d451448879c8640f41e4903e83ff28945188a0d13f607fc44341098212283208dc0e9023523de39088f70f752ade2a791d30a352abe5c78b930ad62e42554c525082634324cac067010a102c92742b183760ac41078994916b22d450b499982222aa43d889990aca0aba554c5091d26048c2fb82af829e0abc8a7423583e208d253eca7d11fd2a8e7418e87094e387a3f9cbf5157e07dc4ae410b82161fcc5eb462b954612d411b85ff061e367c41e862a954707c411b45e98bd2137a550c20f21692a7e20181e2953b0d2c04e429d853a45ba548c11110d914ae27a852a92331d9465942fd8a86003207ec2fd01f900468ff86d908e21044008834c90bb46d40e4410b8fe6042a346c68d12322a44107885d08d2383a548ce4908d2383248cc2a9042a084c6b44775a11a083c82c468d952211a47c287751c21119e34684669227244c48c4a999cda42bc1e390aa83c3465c0f08d508aaf24a454883f1878a39ca1b5c5ff0bfa0d2c04e83f106d6057c2ab4a97a02e40741e38e3a952b45d460b4a9190ba40f2547c2b9232d2a3640b85968dcf41dc208907c8b07000437383c5104d140e25f858283c7140c0f1851a887f16ac54c843e95130e345ae4a878982149a542c4f90ab12a0e27c88b08a4f172c7ab87970a4d17162e28a4689f713ec3bf4295809a04cc14a4a8187e63c8a53fc5b5161529f60ed89768b1b31342c684aa94ef13042e58c850e2d29d648281db12f90c9e2fa83268663095c12d81c706611d1e1c8881c861316d43a342f5871e0bd4184458b886a11ec3e6450b8b16142a40ec4850b920ebc260884c8b17162c40e872c94af298c57f8a3e93ff0e4c53b48cb8ce6048a40ec6891ebd) (ReplayFast.packedGroup 6 0x7dc00740b380b60e7c24a83a2812b233c1d788c081130b640a1407f8132095a03ace89042642ea037c74d1d1100e627c856b007101761e591512075016648181db12f5011e1c5814e808312d40a5403f8416176c42b40398ac6087c1468126802f170c512401185fe19a2007cff9007e063463b907900823d240089075008e19ac02e800f07860fac1eb8e5520ee036c03a92811329003e007866b18ee41e4008907500823d24023803f031a100477b801720ee05144ca924d25020e3403a86290072395200bc0171a7634f43b9801f0ee247ac41c8a9a801f01047a4801120ea011c01f8c7720f2003c7e980eb02ca129c02c8106801f003c06f906a801f003c02e806f1f1e04cc270866b18ee41e401f840d031a021472a80611582058c6f3406f801e138433580411e92004483a804718ee41e401f840d031a021400b80e90cce100465a81631dee11c483b8e5d0ee5003e0da8011001e41d463b9079002e056c00d91eb0c99003e044806f02c6004400b8e550f86003a037c05d18ee41e441b8ef7026601fa02ecc7720f2004483a803f00823d2400b907b00ba3f4c04480b3012a066c0378a23078a41dc20c80d10a7641ec008907518ee41e40208f49007e01747e98085081a063433580ef1caa02546f38407061e1d7453d40b398ee41e4042801120ea00fc206818d0cd603bc72a80411e9211141b783c307b6058483b406f833634ec69e8465083a41dc20c8773077e0e040378ca880bb03ac0b284a70ea6016629084208073016401f4011808200448e9813e802300441e180f118ee41e401f840d031a02140208f491a7634f48e98e5500c200e406d805d1fa61f9c059907706e2379c203830f01aa22bc5608995097a49341db851d03d6183c2a1893081ab41fc138826b035241ca059c01123a6395406d806101e231dc83c803f081a063404287e720ee02cc1d7866b158249ac26086570af641fa059c66b18ee41e41b891d31caa036c030803f081a06340428995256608a49268d270cb60edc1fb84cf0ad641fa02ece5501b601047a4806101e231dc83c803f081a063404284a700ba108433e80b3094a19fc0d7827b20d5004607880ed20f605b47e980890022066c095800f98ee41e401f840d031a01047a4801700c200e406d80750c8a192c36c86a3001e18f412e81b101a2106483f907706e218a43f184bd0ade0fda008c03f00823d247c780d51caa00e406d80750c8a004431540d581da41ec1f080d5144505b6076907b007e31dc83c80411e9203ac25384f10842395433d8d0102663e3c1a6862a81db03c401f818d00823d2427180ed0072070494288b881e301047a4816302d6100c77b403f98ee41e401f840f20fd02560208142807f41fc0c09073031631dc83c808500823d24138809520ea06f477b803f01ae03c4076806104cd03c604a907502da41ec83e83c301e239541e4817481e306f477b80411e92035c04a9075030241cc138818b20fa31dc83c80850c4641dc03392b324c6153c07886cc837b025483a907d002e34ec69e81cb0786106c4cf81bd0805072e0c0907304e2062c63b9079010a01047a481cb1caa018401c80db04cf477c0e041cb812a41d483e80171a7634f420d899f08060f940dec31522ae10c204ac18120e609c40c5816d20f631dc83c808500823d241c5844501de395404a806720ee100477b81bd0c721c041ed882e837b0f0c41b409598ee41e4042816d20f60604839818b04e203bc72a809501ae1d7477b409598ee41e4042818b04e203bc72a8ae90cfe100477b863902c6025483540ef80c20f2c06d91df01dd06060b68041028e41fc83e81a5002e106c2748c7720f2418c2aa80411e92005c69d8d3d20d60fb42a79029037a196477b8105086105d6406907682df1c4c45686aa82db41f41f4801708e5051606b80db11c23bda095c1331ca90206040818702ca2b02082c639014e0382078d029048e41aa04fc43109660e6a03fcf8f013e01fc06acf8f00821f9c0a1907708ea1e0204fc0411e9203a40b5803f020a0b6a04ac0df0d2101662328471012a41ea020c0d520ee1064078916f01aa41dc02c8041013e05b41c08c5d0c2903c6214816c81df00f40e040d5802e027c44c8ef7074e010483d816d09c203bc7c7846901aa1b9c7fc80f112663f4a078c5e1076503be020907b00b241d41e2809f0256395423086450db2112483e84fd065d035604f804120f6016483a83c502da138423488630dba190c0a5848e80b31f9c83b804120f6474c72a83c90082474c72a809f08063bdc3f3907700b241ec23086450c9647fc31e864301aa110c08a80ef01e23e3c7e9846906fd0356020907b013e05b427087eb091a3e3c23280ef20fa210c1668fd28083010406a81450eee41d20a2c1451dee072c02080d50aa5051600b809f1131010606a809f008241d422b85f2808305b47fc84ef20fa04e472a80db20ee0f1c01e80750082191206ac49b02d9027e69e8d3b02da035477b801700a2027a076d1d31ca903560768fd302de3fe40a28e5502ea41d40b684b51a7a035483d845707c21a7a06ac0d502c6138400b87e720ee0f2423086470c96498c31e81b10a3e062c83e907308360c7483182fb20d503b67fc81451caa05d483a805902da13841d986832502340423083c301da41ec1e4907722a2))))) (q (q (q (ReplayFast.packedGroup 6 0xae44114117822e151c2a18a23148e0e4452385f50aca264208bc1f308f210d408181bd0982154408b814285f715c408185bf0bae46bc2a3854313d227c447d89e513de0ebc04489e7086a11ec1c883cf088d02262a185710b42151c22f87c708ba18348d7808906c50abe2da8908811f169c1bc8c5c8083023c02082878926052a020c04108fa45041578565050d0abe020847d22820abc5d88561050d010617d808f0b8e0bfc09185610fda120c770884500820d1217fc1231aaa1ac217dc5f90bee0bea157c027011f22a404781110295023e0a58859145a023c74982af05fd023e51684770e020e2c42c85b3062a19b4047831d0c660a1c157866f17a610145df431d863a12042b288a2863b15842b28bd285ff171477042fb978611f45d242dd897a235216dc699224d0b361078e46856f0f4c37c42a993461cda150c0f50d36288a146c1a302822634231845f0c1a212a03fc31500fd073e04581ce84db167c136427b9126210207ec19d01f900ee01d88e684f3022c4d34273827a292a136c59904d909c618a887a84cf158438c4259896a1f74548424d893a113c279898f07da1e843f7801b124908de25982e70f561e844c74223952a165a10bc7bf02b508465658ac483ff1edc106817a83970adc15c800e835f048c0e58a2703e6298c2b081af091228da0d7c05f14be06bc0f98a631332052a0f9c05f0a7a297a0e5c05f0a7e297a0dec56b0245064e18c8a0c80bf017c0f981bd13da048c27c81cb14ba1f14392865f0326241a0e5c54300bd06f602f8543024613e402f8a5d037a28dc73b872d0d12072c0f9c547144d072e51b8d7f148906f6048805e8363158468a405f94c616cc02f8f00835f14e452e41a98d2e31ec2944193854629120c5c6b50e49047e52c811f1499061653f875883031ecc7cc411f9042048a08dc7a70fa2094a07bc0270a9103b62a188f0804f28b401340c18ad614a43cb8df2804f150c29c8a71004e03041d78a4c8183150c050c429145d009e01384290a72043a013c0270142102493881848143150c29c8a2d14e203b40608429004e31dc0c5818100c2028486490cd219e02144c2893901ee047c671906f055207dc1378519216a493c4d181351a0204ec7ce811b1ea1047e867909b0aaa064a050c18100c203040c58c77145a14e42a180270142406c80f9021010a24e407b8265042a084c9358ff51ffe195c31f8ce32022400c30c84e68143060463b8a2d0a72150c01380a1223224e410a821320b6423c876863f0f6e0b7488183570e0d02860c080610182062c63b80ed0a8628b429c8a710852138407b80a12236099408f908b0426251c3e0893b12d60e340f984a50ad6248a08fc06119c642b425686950c7a4a040db811f06ae415c31f90fe8143018453884e1010a24e410a8213014209940d4926b17f2195c0d740a1a0ba4244877863f0f6e0b7405087068353021403082650ad649ac25286570c9206c40d484cc83632fe42b584ca835f1eb40d4c4c507e615e20c0c0c1031631dc51680ed0a72150c214802709c238dc7518ea51d3e39d407b8265010a26140c989210aaa39a46718a211cb614640328e950eaa058c0c0419397720e340f987ac8317062c71b80df1ce9062e06e80db200d06160c2840d082a446a0c2d119081e448207bc5bb031a064c0cc81971f9240447be80f709b618746f341818e7210046f540ed804e0b9a062c5fd0ae603e42d840c18a86009c55b859f0b2e14e48e987a1009621b45168d5901da29c2050d02106ae4412013c543145a009c25d8a590a7229c45268439150a048a013c0270a7212ec2a18807108e179c3ac870b02461fb441087f0804f107c21380a1145a009a050c5fd25220272013c42f0a86109c050853914e216ec27687d7018a009c11b810509a6062c06082790961009e29c80a10a8629c408284d30962009c19d859d071630a2013c4bb024629640138a4c820b048c2b58a78814313bc21385390a8610bc2a2841f01420b942e38a71020a134c0878181001e149485a900f21d21c1c1ab90d709d242842aa896b03ee27ca0c0c5390412007403d898e820b150c05082e5084e151426f84ef0f3502862a184ed09de109c29c842f0a8a107c25d85bb09c2062c02180a10476309c26f80cb030a06940d1809d04b2043c0d4810503621ed45e7812104aa146422d818103fe1a6c0de87bb152e06bc06b86130383085c73c41bd8b0e164418f88c6835f24543dd8693152e14c454c80d7081e09ca0cdc3af12563a820c0ca71155e06040d7819a836333641038a9f04a906be3da81ae820b15142dd8105044609520d7caaf075e288428c845b1ab203b20d4c10f1a2208e4126801d145a1e845388aaf033606a439040a18316109c150842f0a8615140c58043014213b427784270a7212ec2dd80d10856067c0d18259021e0c5c7bf816d1b1a2f1c8e98a2d11ee29c4557819b03531a340c0c18117b9066e4b5896f0a4e254a0c5c4d3059612c20c0c4f903022f843d685610ad61e7a0c0c5c90b9e2f820bac5010a3503b653c80ed14b105b61058ce31efd05861088145104d025643980951441053e45b8e7c828b29c44a983af127504ae4018936824f202c47d41078d7a29b2078c0ad12fe06b445a40ef89f63f2a076c7ff024503ae0d688130bd60c64329876081ab) (ReplayFast.packedGroup 6 0x43b203ec07d208e43a47418145042a42da03eca710f5a261449c83af208a3a0401fc215216900de01b8397073223e401385fd0b7614e42a1851507f628b401f85a10b5e443c19289e1011a075c3e4820a807f01f429c8543006e14541cb8a2d14e2475c47c839901460e5401385fd0b760c948a9803f0b62073c0428997012a01ec8ba8a2f0ae6086c0ca8894812b17f404a860d0b3a0d7c07c813e812b17f430784550b3a03e40a0408586160cdc3a0403f80fa00dc2dd85dd010a00fc1ef87d7083a11540a0403f806e01f40428027064a17f42dd85dd007e0e5c29c854307f628b48eb88f90732028c5388095036a47dc0b040858a2a2ada03ec8f9006e150c51685bb08b21f5c0138399014627848a98084806f009c1928d8d006e0cdc2254037804e0c9429c82370f92363447c8543067a09ec03e85450a36153c8ea83bd01460d4c63b803700820b0201bc5f10f9229c4517821b075e087c1ed83af06aa00dc74a81df1bd500de1d78289006e0f9601e8f1c85130ebc1f282890d5a27321edd0c31e1a10048644353804e2a5219ec35300fb167c2cb859d067a1f2403e8027064a45d43a543538f92150c47c8027064a14e46c685450a362064029827b18ee0f6c19e8a9506a6168422f84770582021210fcb0917f21fcc4e3821f20cd086e46787ad04350f961d784bd1d464334144908e858331bc16043db804e151454a85f081571214055866282df3fac7f483c71c4d020e041816e87a7020c56043cf81062aa201dc08300750ece041875485d3020c174432381060c8a0a8c08302a1002604180088763020c45743ad8106483a1d1c0830f0d0e0604187e886ff020c4284229810608a21bcc08309490dde041924e869b020c9354341810648c205ac0b510610ce64d18e74814b029410342d989a21a9a15cc0d514e1086e0b18bc50a3a254c19c833d066e0ae455c91f7103e2c02100c1e30cd106ae1c781aa8137158404d4169893200e2057c4bf098a2aca02ec1690402184400685090a7a284c4be81e914ea02bc482872f04fa1a7410d8071207217bc382805d110d05a617183691a72175418989970c2214f43e48a8f001a080453a850903d200e41e191bd069a0d0439682d90d1220dc09c8d7f02d223121a0cdc717e6271434b895a85b314240f48b55120909160ce819f19c9045e41b811684031844006850904020f0c1bc83c3048a2a546a842458baa17f42dc81e5093a09141a080a7085e113c8cb84e905b2095441b812123d6235c00142d98f7e153c3a282d902810806308800d078617f42dc853d0f620de48df80910762465c6a8831908362a548ab84ed085e0bc4186827309d2000c090825503b20ddc39286b513d62954482820114010de60da84d31aa10dde2b2838f0a2232045f942438bde003a055c3910b121804285400d94b602ac121800d0a8e2962121c54505fa2dea055c2430156294c637853914aa170c3ad40ab940217ec2b280ab1dc1090e8ca85c6847f08fc123903483fb1a040fe824320710dbe16e866486c72ffc4b081f71585084653887f3042212f406acab901aa254a1a6cbc1156203544a5433b804e322a04dc5290e6619c439d877d1921024e44a8093130d0216091889514b2282442d89868107048c041809b16fa1cf4936832e81070214041833b0eb21cec1a687fd024613e42b0855c869b14e43fb4345804e12e219dc09b065f01042f543298b6a180a18ec41701c61e52169c49d0071026e4028543010a020c6998122808f0b4c02382ff112e2664023809b0ace178c1dc91c8808f011c2b389c0808f06bc17f8481111606bc284848b001a159c454804720490bfe0b1814a8563149415842fb8bfe2a7216ed2b904b50b0e4968873035a2592151d0b521ae0d5c8074237840e33644864023804607c20e5c4f50b0906a664f8ca10c1d013e231804f0d7d044e27f811317c1057637884c105b9054e3dc85411049051e0c4815282870f7412d405980b2291a01cc2e30071045e12d804d07b900e601c8543022e291c48191af13d2456c527814312f606a409141438622048c2b586da822f151c2a18039022e23fc48482ff05ea07ca08bc1170bea151c2a180390bae46bc17f81f30982051c0f4814302ba13d411b847f039607dc4b8880b0ace143211bc58512ed072e84a902f102e1e0c53e415d93de28a40fb83af08fe423440b9094828f13041888123150e264c51441178a8e150c01c85d722b646bc51889f714da0ebc0fb873f03962622044c531125e0f2c1e4908480ef01dc88f9115078e3ab203bc07722220f2474e4077878a0f2c75240398bae01dc01c8a3b0ae216848d7823680ef175c03b854314cd01de2eb8077235e27c48ad8a730aca16d40f98a77075a0c2c50240778bae292201cc5d7149200e42eb915b235e27c453982ff03e631cc18c832900ee281201cc0390bae022451d81170a8e150c5158a670b16048a08bc5d700722922044c103011100e60818089022e0bec2eb915b235e00e40a3894880730da417d8117235e175c0a1800f03ee0c2c188891f11d600e44a2414783ee003c0a1c2b906cd045e08b82fb22b6293c0a181f3122210d42a38543146229b4151891d1ebd050e08b810322b60bec2eb91af0586225c0a38143083a05744884117822e0bfe675824c82bb07dc126815d0c72)) (q (ReplayFast.packedGroup 6 0x15246a78535039636e20bacd13031235f46e9826501ba042458d8dad007a0f1c1d88db9081e154c6e2412d87d210a44d08dcd07b236dc208812d1b3a06646bc826300ce03741e180611b9e14fc17481df0a4a00f46a583a319c6064c530412d8b2a0f6421483c303ae019c030812d0b2e26846e68d791b6e373c20a80dd04ca05fc6668471032e05d4431417f857605fa096c12d03bf0f8c6d541d79b2233fc0eb842907d2363c27181ae83af35ac03385bb0b7a04241cd8d87078e362c237862d001d073e23d89ca839716ec2de8109078e06de1cd8dac80cf18242dc85bd00ce317c09684f3151504b62dc85bd08520ee2033cc63025a30e40cb806707860f5c1f08c5918aa11c420888630dba45ac0b98b1f1869019e61c85b90b7a12840db8c5908e2019a0dbc5bd0b7216ec1cd8c550f3a042423b83a7065e20a41e8406798b210440338c4b0b7616e42de8429073630fc62a818d06da319c004924d0b020eda096cc4f18c618242dc85bd026a04b462f8c3f09e630d427189cb146e11942228a8b18b20f5462a419b831a06da0c9c5bb0c1607140c9419598960f2c6b841938afa07a20c2c5c122dd05fe2dc85c7018d05d63708228827304e441b87de821305d429e8a2b02ea150c09181090ac205fc2b581850b9227ec1ce86e88213048c0c988ff0e6604240bf852913c9064e0ba8543145216d48b68b0a821305fc2e4818502ea150c51489fb09ea0654091855f11620424374821d032506560de817e82130424374417f82fe28c20c2c1750a8645b451488ff039625da0bfc2fd02eb28bc0ba85b322da206c197417582ea010c5144175945e0cbc3ac85090b6645b41778634812f090c846400da2da05d4006807d80fa171a006c32f0eb2011c2d9817f008e00340508185035e121c04b41858dea00340508a37141e0104075417f9c66237a04bc6f5035e223c0758a16808f171c04b8043008d05ee32a8634812f0cbc3b0868f001a010404b83471c9612ec27281ae812f011c18a8d250596028404b8271017a1d2a0bac185065d025e02383151a4a465416580a124260c544ef874a808f16cc006832f0eb207c404a875f10aa011c32a400d8296171c1978759001a0b2c30b80a103ca009c25a831504e23494068883d012e080a006c00d004e010474985b30c6a17941c98cfc801b009c2d987270c22227c31a85f90b122e8c3e2800c814317542ee85c702f6059c0ba8a4d14d6048c2c580a082f7009c0b341758baa205451f4167902a059c2ea8a3f0baa29342ed8a7102f605d4535417b8a8a23a4517417589ea1e8a0b3c5d50771057634081fd0d4a3c2206ac31314de05fa009c27d05b6004a04ece2302ce37aa04dc15d0de2140c468408d827a0a5202fc8330c69010e2a28543004e023402f80430bba088a02fc09b011a307c2a18a2d14f2009c2a18a2d0a7229c402f8543145a151406a809d145d03565168543149902762a18539145a29c423f84c1150e139438e86c717d62fe204dc0070a8628b42a280270632026c04e80d511c62364467814588fe0af206ac027000e150c2a28a2d0632026c0a2853914e203540d6805e828b2d145ab86eb057a2ce206ac027000e150c2a28a2d0632026c04e853914e20d6c02f8a4d0da61a3c23f84ea813b2c945c188c11726288c0d6872a8137023403ec5dd0a8a01f2046c543000e0b9401385390a8a234c04d91d3013628b42a285430a7207ac04e8315117a023204ec545004e28b42a18539013607ac00382c323ae0514807409b8a72078c1048543000e0b94516800f14e2005e48781f713e9001e00b8545140e001c0768311004e05d40f1853b013602f411c88668137151400b8311004e10c43c980e30661005e2a28543002e02743c980d5000e03b42dd83110c1e005c28b817503c614e42a180270fea0b1c25c843f127d005e0ba81e3000e03b42a1853901aa009c2a281af062216ec1f7851b01c616ac2d285ad0c1e1dac8f584b9029614ec0da801b08be29c411c815b08ee03ec00b830306320d6455f895d01362fe20bac00701da146420183ee82c320dc1f740d5800e0c440bd825701da1ce2003c793066e001c01385bb22e617f43c78793064a05d490983ef08060802003c195145a001c01383250a8a18840b0853901aa07fc087802702f6153c2a1851918ee2a2c2508a71011a1a4c4c2819b0f5906562dd834522e505d61c2817a82c319a49098a14813b17f463b8043013a1ce490c40f98f6200da06aca690129028e17282b8812b150c05185dd006e17f42dd80f9012a145c23591d5088216c204ac0d5004e0b2c01b8545151614e40b080950052342c103827882c315140b080190dc5058606a80e501c103e62d68ab70a8a17740138539151a03e428c816111fe16ec2d78037151617f416580ff029a0acc60f41618bba18ec159859c81f303542d680f9012b025407040f9806e00640158d0b1d1d038616585dd0e9503561a38c1e8147009c01b85450941025605d80370a8a009c2a18a8b094214e40b88a2d040e08cc844808d012a038421189bd13b626d44d485f71511025654584a10e41023647f894712a6051447a4085872a05d201bc545006e01f60138222806f00dc1c385db0b3e17742ea8545021e0b942e38a71004e2adc03e87b708d603540078211036a2a5409489270a4a) (q (ReplayFast.packedGroup 6 0x1142ea808901c6020427980d1013a02c406c823d20a60f2482a40d9a1520f2454c40b1813a0f2c1e38a99047a416204ec0b1013a08f473683c51cd102c6723823d1ccd022615480890162391c1238de8816302741238def078a37aa04ece49078a3932044c08907960f1c4d990588113186c1e48087a0a6091c78e4077855200a40458087244e09e40cc8785157a0f241e5823f1e3901ce8ad8039004a17542fe83ed0f4204dc07288370032006c0398179232e354421580b105be0c5a039c5d5048a218430f88ab02b50116012854303d100962fe8045004a020406c40259aa2465c0d28045093a456c2a187bf05e617040a98ce101ce17f43089163025a151c08482a9004a015c0a04025907e0424044807704de1efc11d84e103da06e40e380a702b6027410982850d5e4a0494580730bbe00941f2409d907e09bc48a819102ca05bc1a683b30cae0dcc04e416f881e104c74f41659c5a38e413f8e36825b0f8c68c40e78a9e01162ea804504aa2744217879101a3134c16c4045808a02062768d50808b12742fe80a70c4e175427984d309a2020416f80450259020607180d0808b100c22786270baa0f0c27984d10bfa064c01c81e1132e20dc269808908da038c35380d10332048412e84e110da050409480e70a6602040b7804507960f2480a8f5d20a63f9c0b2899a808b011471b8e011c463a54222816510d1011603283c51cce3a5c71a8dff1c8e38840df83710816037c0228187075905be19c89a307e10206023816f152e2a641e681bf030e097403285f901be01dc1e78f631d42445c12083f50101066604487211442155c49483c5059903260648f9882eb10f4282817481f303e4478400980120e0a0c0c0090301031600480c4832f00240fd4195801221720c9c009053903fe00480fe830b002414141838012141a053c009014d05fe00483b482eb0024162417380121eca0b5c009046103ce00480f282a300243eb413d8012074206cc0090ed903260048728818300240e440b18012455a054c0090b61017602385b30191011e058805d0152011a02ec0c1008e27ac22780d9140206bc023805d14b617d453f8779040a290a06cc04700ba296c06c8361146a04ec29e8a54827717d418440c1920a011c02e8a5b02760304091413b94aa14f402341358dde16bc46d81b318d2109c2f4412d8a8e0422023c0d9025a296c52c8047133203640968a5b14b2011c07c8a52825b04b46aa8a58825b04b406c861111e22fb2096cfd914b103de1c784290211036606c802714a6036405880f7029616d452c844f093a01744f5853d14b629542fa83210b9a0c240ee84b3146903de0a580d901ee150c2b28a5281ef159407b410b8722042207bc02717dd036e0048c2681b303642a18a5300ba036c4f58a5b016206bc44682c91485036e06c854314a6017452d81af012214f42a38a3514aa290c3a38108816302c450940d982962962058c0b10dea2962058c039093a151c084816903e6290c51a85430a7a294c52a805d0722207452d40a98a86294a03dc1db0a9901e62da85650652452425585130c82163c15640678cba195c114837f00ca0aaa030c393095d00f61cd81a12179002600483ed00f2002409b8067021200f423b87a1026220dc01a807b1a3a31d40308cb7192a33c406c84e1039e05ac333407b8c1601e40048137106e18240c1806704b616ec2dc814b0c0d01e6084803d001201e46c583c523a6361a03cc0a9001100f600480e507da153c00486090b76182c41b807b04b6012c058813d007a34bc64380791a1d02c6305825b0c1216ec69081a918fe33fc03cc183139100f6004813d0079019e4e18008807b04dc65540098b2a019c004803d0852106c0d284d680cf167401e842909aa002201ec0090b72042401e80790796019c311846f032a35040208213121d019e0338079807a04242dd85b90b7a2c6c62a804112ad00f601e807918bd00f60048067007a01e44068daa80f300242778788807b00242dc85bd00f200f46bc40798b7a16ec2dc810912ae0034004806725b601e2033c1090b7616f41cd80b1001216e401ec4ef094100262dd85bd00ce04b40848009007a0e6c058c70907960f246d2403d80121824279803c80f316ec2de839b1b5611bc3168d4a807b00f40048175025a042403385bb0b2a16f43f38597140636ac237810b1a960e44109883480c3280c697403d801204b408485bb0b7a35e41cd8194801304b42dd85bd0736075c096817500ce002409a803d021233ec1e38d090b7616e42de8549034214d44ea403d82120f1c2dd85b90b7a255c058818d01b610bc2708061007a36f41328415027600ec1e98ca71a56058c0b58749190500f62dd85b9021216f44ab803d01ee10542068dc900f218b46a940f7831a054407b826504be354c0b98d6681ef0634270806105fe0f4a058c18d01b6138423b80610b7235cc6c0841502fe0de431e819b01ee02c428e82e882ff36044ce826b1a6e355c0b9c53519c504d60968788801316e42de84a1001204d4206917d1b4d04d66828009084e36c40c68d7101ba16ec132803b030a34a2004cd05031a35c40308da5082236c40048d01026a3314238813b02e632920bac12d03ae019c0ba8cd102fe04d46e6417f825a042403385bb0b7a0f2c0db41759afa16ec2dc81750426) (ReplayFast.packedGroup 6 0x2c3416b82eb248a01a4149816b02ba00141288a1b02b204e4429887710fe1f3443e4005809601240ce8005027221d201bc00d09ea06dc2864017812e038408480b7002e030c046806500c206e42a482e5006e028416f820b01462a342508a8b052d025e07e80e10212031c05b806500c2150c54781af13de299c0fb8097148d03f60708109071e232a070c0b7011a030c03285450a8e06640f481b9001a06dc17284f51a461432063c0e1018e04242a380a881c302a42a18908818f01840d780c705ea240a063c0651215030e05b8d39002d022e091808b001902de2ee8c1f0b2e0d1c03084d722ea030c070408d80ca02dc2d185dd0baa005c02681b9000e1b14106808c816f018405b80c681f7228443781f711b9031e0638017009a1672063c0610086031c00681231c52076416582230b3a189c3fd40c780c202de2a382228133403c2f7901c812b151c3b2408b836e38a200bc0170116175403082228117151c00bc06500c2022c2a288d30132022c0218545021200dc05089a500ca06e40308095071a005c0d990650a32409a04ac0a10372025409681f7151a06a42508a8b2119026603281b90116010c01b81d902e208242a280a1134a018400b81b315161284834408d85ca0412045c065037200346fd8565011606dc00380a902a605940b785fb0d6d022e006856500ca06e427a8a6502c9021e04390c280cb14fc3e78a9500c300840918027001a10a407d8108809b0c34045804d0246010c030834304a617fc3d8800d03b201942d785a3053602dc1c5838f0212125c0c2845e80cb0c34089406180ca0722026c30d0116094c04580650632001c0ec806106860cfc0b38123008601f42fb808d061a17fc0038117025206540f682e500ae013409f4061813203f40304099800e0c6403281d90246010c0c9807d011a022c18380c70132229208bc29b02ad02360068d5907f20232063c043053207b2030c1230086003427b807d00ca0764045830d22ee0524063811f008e031c030817c8227085c8bb408d811a28da082c017001d03ee1c786728117048c2fb808b0212010c006807d09ee0e3c255408d941e39ec04640b789ee157c2fb87428023093c0f680570021022e29f81b9008637ec00682750116087405b83430f7902de091855f020a2a0a032c30d008e17e4013800d0bfe0b3c09181bf09ee069c2554007816e002c00381a5008e003409186cf0e5a1a1413340418622001c020816080172944188800b09660b3c3c68151024602dc3c981ef008e0c441aa823b2432246c08d8837195e128c21d852304c201941fa926f07820d02005c7930632011c05b8311000e066c0e78151066a05ec08b800b01c60fbc16e87bf15aa044c09480fb0281002e00380b70622002c3c9819b039e054408b817b18ee0ccc19a85ff0632011c3fa877110ce1524117811301f607440ba85a10b563d920e8c4590f8e20aa0bac033071205d207dc47701f5073e48d89d70861066e05b8007152a1f3c2a440fb86b203ea05bc1230a7e10a4212842d03a2001c00684f7016e073c0cd41d186221fd40ea8364816f0c442168867043a14fc003800d016e073e08281b88337002c02380c7033615620bdc123008637ec0638047054e05ea0e4c123008637ec0e48172839705cc0b780d9035e05942e584c103f1072602380c7054d047e0238123023e0364387868b0b960fcc33b877f233e323c2ae41c780fa010c0c8400d801a29aa00bc00d002d028e00680a2837f003419d4093801a024a089c00d0225047e006811e820b003408241b9801a29c20dbc00d0c0d06ce00681e6835300343d241a7801a2a4a0d2c00d0f39066e0068ba6818f00340634199801a19e20c9c00d234d06460069088830f00347dc417d801a2e720bdc00d179905ce0068a4c82df003450e4165801a28220a9c00d13e9052e0068a3e825b003455640eb801a2f82073c00d181d03660068a7881ab003445d40d1801a261a062c00d112902a6006890e812b00344a3408d801a232203ec00d1915017e0d3808c80bb17fc14980a8808320dc1b7400d945a0034197875900ba1aec2d9805e801b01040d782870019010603e800d012a01042e386f500ba1ec450b805d0bba03ac4474095812a052c27081f1065e1d6402e85b31d2605ea04ac0950b8d002e005853680bb0cbc936805c812f0f0c2ea83af08fe2a3404b40a78a862ffa008c257002205e2005c0a7062617fc2fe8605008e03141298a1b06ca0da448d8b05001649c40be81370991031630285fd0bfe029c189816306aa286c1b2891b0fa20354005824f24e203141ff83c1094610ec2a5852324de325c0328ccf06e9031630285ff06260d9406a824f06d204dc0be8687000e15f2053c62f04b210a400380a70dea1e72053c007085209641cd80a70fb220dc25440b188f6042204ec0c103d9020629d820680ef262448889f7143e074c5394073871a0422022c38d12d9009687290e1094e3f7a010c49d0baa00e48ad80210cc20094017837b06fa474c02284b5096613b44ee80c5000501160108661004a00ac2fe85d50dee05ca012c54700421da42a180211f3200846a884d305e20ad2010c547232e00842ea853d151900866a8810922b6011403980770baa13b4010810900e60114040802504ee06644724089871e0422040c0730552)))) (q (q (ReplayFast.packedGroup 6 0x416c82f80650032393a013c4bf004d016e00380470966005c26a80910a7a150c469836303d225fc361903080ab005c2b280070a1212dc01c8091008e17e4259809b00a30224289403d8a7a001a01bc0150806274200ac45b08be316c00a800d024218340a140358a8e001a00ac7ab006a005422f40358f56015402d89d0804f17e405184bd00662f5a00ac05700a22742006c543000f00d40238191001a01b400b8007004e01ec0dc8f9b0245003629c800780da011c0b98037002a01f4003800d0b6a20040b24037806a034400685b500fa01b400385f500e100ce2b28036800f001c0b7400b9d0a438c03490ea800f001c019800b0115001e29c8006806f02244c84007800e011c0198037004e005c0498085007a0ff43a880948127005c01b8027008e135403d91d5007a0ff477780931502048a04ac12309aa01ec0498a80806f00cc0058017037206640c98033001600da019c01701b217d40198d59038e18dc0a5868902e606bc5538435001a151404a40ab92be0122019c14b002e00ca038c0c50c660cb403840a99b7e062c5a540a7a1da3f8425390e88147292426288088143435403490d6813722d44bf8107024e03c41ae4097809a2132019c03301a2009c00681230b26011a04ac14b038e2a2c0394015802a01b2024c09509e50056023817302460fcc00684f70b6a0c3c0248e1905161c3c33b81b1043a005204ac42709bd02367098fa900ca3e9a039c0731899021e02584d880f7061c07384bd01d501c612580a880db005c06c4069878e0422032c3c90211018e1e5810880c30f14084404d875e0422025c47f021101262e586c0808b150c04a400987ae0022021c50f01a901062fe82fa807b005c076403b81ba00ea01ac017006700cc0b28047038e036400380351bf605bc18f8e0702e500d60198027006a35640e38007039500d60138007035e059406c816f01f203140d6822d02e500ce09185f7008600346fd855f09ee18cc33b8033043a06c40234033802e001c6fd85f7001a157c31884f702de0364026830d06020a2c14981530b9a0c843658047002e036418685ff1fae10dc0d782cf02950066072801723a6001401e853d017e0fb43d0854f021220dc00e8019003e012c0208039006a21b47f18463006618342188c17036a16bc427856d1302315c2c1822108ce222a01ad1d3000a00f429e80bf07da153c3d0801d008200e41048035106e04242a1804500c20194024864f026201a438280632012432c8388f0f1f3e06ec09380d707560ea40fa818902320eb2034c03900d2260c13e861b07222d22034ca0f04fa26c2024c1090a8611ec0248a0e80cb00e41d780650eea11ec507827d12f101961d78f31101640f2030c10900c20ebc032847b11d60684043406583424432030c96711e6250c1c8847b0c35011629e80451216150c480894f002e04ec4aa40458a86001401e853d23a602fc1f6854f0f4200740208039008a283c034804993622ebc0ed827d13fe40ea022c0170a86001401e853d23a602fc1f6854f0f4200740208039041220dc084804900ca01140fb806d00c2260a022c04510164152032c38d210d012600b8543000a00f429e91d3017e0fb42a787a1003a010402480390412019403689bb0212474c55a81f7044a09f445a838d205501b62db8ac9139e30445a485f506420d3a032c4e123a6001401e853d017e0fb42a787a1003a010401c820902120e4452487a100960fb441b91d300e201942b28dbf0e5e1a74508807b1315019603881f7001e08648368f4b1df604c44ba82811f22051c7fe404980721e8400e820907da0424024806514922844034848517922acc0e989b880d32e644d681d3154901961f6810911da24f44a7894d0ace02aa030c3910c3501262a780bf1492016482c90610a4a40ba020c209106e04242a1807108ee17bc0998499093a0104007804914921cd40fb820f154a2ad41c890b28093003c0248735075e2a82024c543002e012456480a7175e30440a280ef06320d9c5a44049809226c45db8aab146e076c5728144809335fc1c882b6808308240848543002e003c020804912d2259c4a1893512c5012608483af0342437a020ca4911da24f44a786d70722149486f403d847600142a180170a7a0fb43d0854f106e010400e8019003600d402589d10c4a4ac406d83a50092013c8e980bf00ba0d2c41b810901ca00f460b81b502b204a46738467008e23344618b2911a1017608480f502be2544124852c807b20dc01e84e1106e26dc09884f30f96063c673805d1df220b47fd405d81f606ac827820f217900f60d0803d21fa413c84090f905623c62024c7a100360fb424e85ef093202fc8e9800f00ba04e43e5804880bb0d2c084822110f203ea024c34b036a056409c809b0442436a002c5d90a7a0fb43d080050a9e20dc00e82e113a20954312857101b604cc3348b0c800b012c024854303d2176414f80170a7a0fb405f844f05c215c423b813304da0014065825d00da256402e8065020e01846ae82d106ce338c45a815d12e60c7c3284061802e04cc136806d00ba032c0258049003607a418c827502ba1b7c03040658e0a41147a38f871fe6412c20880e908e20e02030c1590272220444880ad10fe156c43e400585c217642b8813308ee024408480490036006400e81e9040e) (ReplayFast.packedGroup 6 0x3c032800911f601ac0d7890301ee0b2405f406b90d61ea4438886f0ba6013408580c310990196007800b08ee005c03280d713de042c4f881af13d2022c4fb406583ee29240d78a7301f20b2444840638416082405d801d1a590186073800a80bb02540054051814239f2005c03500a2017401e810f001a016c213842f0016027c279405d89da0542014c00f029e017409c400b8052002a02ec00f00ea01bc2928d3080a3016c028812d001a00f407585a10226043c01488d30a7601c40da87650f8e003c07d80150f56256409481ed00f6011c046808516aa0a940328911015e43b2028c03d006a016c087800b01d6044c028812d11a614ec03881b50eae005417680fb00d6245a028c14d0f6e274a022c4c5008d00b686a90b306ae4032014c0291d02018c86f402980c2019473f4027818e166c078400181ca000402280bd006200f41dd80d3017202ec0168029003a014405b8017001a10bc1b081e909ba011c0ad816d073e01f40488129122a055c01c8159004e01b448884c70105014600080170122047a000c045005a007400b805d061e045400087d5023d000600683a1017a00c401e83bb008a005c02e830f005a007408a830d03d202ec0718e9301fa05b400080ad11360564028886e81fb011401e800d00ba03f4075830d03d202ec17c811b1a0e0464105411b808a017418782f9001a0c3421780fd03d2038c2ff813d035e031468f87210846239202ec031001a038c2178045017202ec016801d065601743a08305046a056a02ec01700ba047a07ec0b90226045c6d44045808a0176089811901d5011600680b9005a471c01680b90252005c01e80bb041603f405e803107760074071804500fa052c02e83dd008e046c07a813b0092137c088883b0096051a0acca210e4201940308e4682af055c0ac87210381056603080631ce9055e73990c300ca4312084c0190211052e0a5807d0e2a0522088c4bd035d026e132803a800f044400c8864800b001400340398072026a022c045000d017601c805c826b04d40034155863a001a0a9c0390d71010601c804082a30934003414b80720a82001c039000502ce0598006829300e4489414780720c6a07ac03901e905161d280068123024400340438072010a0a1c0390a5d04ee01c8220827300e44244131807222d2096d15b000d048601c8c36823f00e4386411b9fc6001a08cc2e1000d045e2f6800682271764003410d8072283a084c0391109041601c834a81fb00e41a440fb80720d4207cc039143103de01c88fc81e700e450b40f18072287a077c03913c503b62f7800681d715c400340e98922001a073c49f000d029600381c500ae1edc05285d901e503865eb84bf17910366053839a8013002443440d78012227206ac0391421034601c88a711f9031e01c85a913f1031600488888187130405fc017122102de2bf822f0d89026600384770bde026447780692019029e24c8006812b12740034077802a475c3884019800e00e400c80170a86287c5278a6d012a06bc0d684990122005429e891113ee01dc53985d303ee036c505859b0455025600380170a8629b4259853d0aca03dc043c0070072005c539854314da287c22789f7122201dc6df80db0e4a19d45054019800e00d42fa803d0032150c0438a490066291a043c0070a8606bc02584c10bea048c04384e50ad61c6c53f8a668033001c01c803d006a184417388170976113c25984910a86025462e80190866011c3ed80490156032c03e820b024600dc0ec81e901b638a42964037806e451204ac039000e00f43088035089e150c3b2820907160b9c40b84bb0966124402a8019049a0dac0238049034626ac56a85ed014e00dc0c081231066036c38b83210129029e01c8a110e2a23f204ac9ef0f3225c2010c03914223e544f44009946600240108095007228dc50782c913cd025600b8a408043001c0108a410012279c01c8a0f14660c8404a85b50da2011a04ac095000d002601c80071466283c0048533002e150c4a48941089e151c51b804b035a0c9c2af89448013001c004844f146d002601c8007146600d40258a0f035a176417080170a8614f42b880a7021a1c8c350919d06b60c6405b829310220b5467181330bfe1b1400488cb135d02de01c8a0f148208b44fe40a7802e13045204097809a0a3a049c1cd0125006e00d801f02b20ef4000c001104e01a46c24093a08a410c0348e4480ab17242e58a488073001c2a380070a86001c04b805507360b4c0d782e3002e00e45198a4109822c3c8724039800e14f400b809700aa0e6c16981af007211dc05380928117172c04540a7800e0b8c6c4803908ee15942c6409780aa06ac37640958a8628e2049ca4714ce29b43e9808b8982025a02ac169000d009602a80248113082c10480cb005a04a2042ce131d0201bc2348a4880fb01f40428e8d00c64402042c06100d23a4203ed0fb1d16019487c407b9cfa4364032806321ae475c86a40718ed2001a02acaa300d2029a004ce31000e01a40048098806f16d41578715148d009e7f88fef1f7e3dcc7fa81551fed00560038547000e150c01384b700aa005448c803680ab001c04884b308a2016c0da805480b700640034055909e0502013c055000e016c02384b3002e135425b8039012214f42a1810f03d2009c04d806d800e)) (q (ReplayFast.packedGroup 5 0xf44f84005808a1b52001c003000900761398004803704dc0024011822e0012007c0ed0009002e08c800480130014053801507ce28f2002c0170016025401e800d0016039c05380710016039c00281cd001e029c0498011003600243f080990342439485990e7082a063404d40098016039c00484308037004400580e7000a029c0d08e7e8023003c002800b01ce024c00d8b5519c6073400e80090862038c3f082551d0e041c4bf84c100b10026004800b000a070c00780a70226033c0088b55040e46d407f401d80d200fa00dce7f042a42ca008c00b01ce001400780a700e2024c20d8409039a0684488812b1cfe439485990df21ce15d401d804d09862532002c0050011003e006801b0012002c2e0811319f2017c07380a718a60ef4007812f0132008c00e80210022050a011c00b001217040898cf900be070c3df80a70882027200dc00b014e14243df85c10882006a010c01d0016039c040401b8016142400485c1022633e402f80e70386030404080090a121704005811319f2017c0e180e7014e314c1de809d00a60084060800f025e0494008801b0086008c09081530861008e151802d021622fa010c1130526060a008c05303d20024089831500fe1aa40088810801f002400585c1022633e402f81c30f7e04fc004826d022605fc05282ea8013002c0738047001200f4007800b011210740978133012a029c010800d002e1354011817900c900260048025008d002600b8911001e002c04a80a7026600240d7890301a21c0a012c00b002e025426a800f083a04bc09980a7007a00840bc802382aa01c40124021877a0efc01780cd0251003e01e800b01ce016c010805d002e003401182af122217d400780290ad2015402881a10c6a410c3bc897f024e04c47e5890280a3005c1b081050292043c0284055801a03640054029801a070c0b1823b0a6e05141cd81a11cfe04fc0bb8054801f008c02e802100b60034469800f0386002c0f485c1047614dc05981a100523e9202ac2f71e2500a673f80172166098406e82850d6614ec0da83bd07fa03ec02890df21c2102c191402380ba008402d800d11a601542e0800d19f2005c02e853b036a0ef407d80290046040402b813e80ab017402d88d316a9008600580a7001a017401e806100c601ac0378017018a002c23b81af00ea015403d810b089a1bcc37e91350dfe1a8404180211115020e00584771f96130404b80f880f7223c07982c9148d01d65398a4f14da07dc2e8804d18fa2474295406f81ae06bc4f4888301de06b400b8e3f13ed01ae0048017122206bc48180d118e5018e030803d00ba002c23b810300c6) (q (ReplayFast.packedGroup 4 0xca003c01701e20034003803d01f1001e00080f301ee04340de800b01de0afc399872704d1000e21a80b100e5000600780150006002400d8001016a118a001c035001e00540068003007a036c03b800706c2011c0f4800f007a005c00584d5007201b408880a301aa038400884bf015e253400989b88023035400589111576074c4df40078006003c00a80db002e00340f4803d00ee10bc17384bb000e011c055804901960a340d1819f02da3e6462e8433001a00dc0914007801e00540068017026a000c06d803d001600442ff80310056007c21e822718ba0e2c064828b1d26021c00c8891000e042444780a91105000e00b80028003029c00a801b009e118c00088308007002c01a80a7002a000c2708021003a05040da82ec804300848a980410022008a010c011002a000c270810508b6118c2d385af008e006c26a802101ea012c25e8eab222601a40cb911c8043065c03e4003804e00f401a8105021e06bc0748003004a0082001c0e9096613cc23186e50fb6474c001402581d20414213808f00220f8c011c00d030100863f2807c800b00f40de8a67037a242c01085650b6a17340de85f500460c843fc8767158e1c5c39891350d6a099406f8415031a0ddc0338d010aee0014714820f230a0aac148811c804706f407c4021837a) (ReplayFast.packedGroup 2 0x1002e003401a80031202242448885f5120602c42294003806a0004002800d002e28e453685f5148e20cc00140058002005c00280351482042c4654005801600042848005000e17d401a803d00120c846f985cd0ef61b2415f8a3b021601e2004c9f10bea)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33324 : (runProg 6 (evenMask 217) (s33324,get4 s33324 0) p33324).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1.H3 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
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
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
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
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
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
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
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
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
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
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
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
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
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
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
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
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5979 := (m.poolC false [3, 18] [60] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6539 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  intro h26 h28 h30 h38 h46 h64 h76 h80 h84 h90 h102 h104 h107 h109 h116 h117 h120 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u40 := (R u104 Z2030 104)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u119 := (R u120 (R u116 (R u104 Z2910 104) 116) 120)
  have u118 := (R u120 (R u116 (R u104 Z2916 104) 116) 120)
  have u88 := (R u120 (R u116 (R u104 Z2923 104) 116) 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s33324 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z4300 u26 26) u90 90) u117 117),(R Z7419 u80 80),(R u1 Z4 1)⟩,⟨Z943,(R (R (R Z5332 u26 26) u90 90) u109 109),Z943,Z943⟩,⟨(R u38 Z1931 38),(R Z5839 u117 117),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u62 Z3181 62),Z6741,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4936,Z7597,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1199,(R Z5422 u107 107),Z1199,Z1199⟩,⟨Z2248,Z6068,Z2248,Z2248⟩,⟨Z3470,(R Z6841 u28 28),Z3470,Z3470⟩⟩,⟨⟨Z436,(R (R (R Z5078 u26 26) u84 84) u90 90),Z7778,Z436⟩,⟨Z1495,(R Z5557 u107 107),Z1495,Z1495⟩,⟨(R u121 Z2541 121),(R (R Z6312 u28 28) u80 80),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3719,(R Z6972 u28 28),Z3719,Z3719⟩⟩,⟨⟨Z703,(R (R Z5202 u26 26) u90 90),Z703,Z703⟩,⟨(R u65 Z1700 65),Z5688,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2938 57),(R (R Z6530 u88 88) u119 119),(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨Z3886,(R Z7199 u80 80),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4422,(R (R Z7473 u80 80) u119 119),(R u65 Z25 65)⟩,⟨Z1038,(R (R Z5353 u26 26) u90 90),Z1038,Z1038⟩,⟨(R u71 Z2021 71),Z5886,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R Z3235 u64 64),Z6771,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z297 u102 102),Z4960,(R Z7645 u28 28),(R Z297 u102 102)⟩,⟨Z1352,Z5452,Z1352,Z1352⟩,⟨(R Z2289 u107 107),(R Z6132 u28 28),(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3519,Z6865,Z3519,Z3519⟩⟩,⟨⟨Z519,(R (R Z5106 u84 84) u107 107),(R Z7831 u119 119),Z519⟩,⟨Z1560,Z5591,Z1560,Z1560⟩,⟨Z2626,(R Z6362 u28 28),Z2626,Z2626⟩,⟨Z3763,Z7018,Z3763,Z3763⟩⟩,⟨⟨(R u71 Z748 71),(R Z5243 u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1762,(R Z5761 u109 109),Z1762,Z1762⟩,⟨(R u121 Z2956 121),Z6592,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R Z4121 u84 84),(R Z7245 u88 88),(R Z4121 u84 84),(R Z4121 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4598 u107 107),(R Z7522 u28 28),(R u1 Z41 1)⟩,⟨Z1080,(R (R Z5381 u26 26) u90 90),Z1080,Z1080⟩,⟨(R (R Z2131 u107 107) u109 109),(R Z5972 u80 80),(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,⟨Z3339,Z6794,Z3339,Z3339⟩⟩,⟨⟨(R u71 Z325 71),Z5000,(R Z7701 u88 88),(R u71 Z325 71)⟩,⟨Z1376,(R Z5487 u109 109),Z1376,Z1376⟩,⟨Z2407,(R Z6196 u28 28),Z2407,Z2407⟩,⟨Z3596,Z6893,Z3596,Z3596⟩⟩,⟨⟨(R (R u76 Z594 76) u80 80),(R Z5151 u84 84),(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨Z1594,(R Z5630 u109 109),Z1594,Z1594⟩,⟨(R u116 Z2700 116),Z6418,(R u116 Z2700 116),(R u116 Z2700 116)⟩,⟨Z3818,(R Z7074 u80 80),Z3818,Z3818⟩⟩,⟨⟨(R u1 Z828 1),(R Z5286 u109 109),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R Z1817 u107 107),(R (R Z5791 u107 107) u109 109),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u57 Z3019 57),Z6660,(R u57 Z3019 57),(R u57 Z3019 57)⟩,⟨(R Z4183 u84 84),(R Z7294 u80 80),(R Z4183 u84 84),(R Z4183 u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4730,(R Z7563 u119 119),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1135 7),(R (R (R Z5399 u26 26) u90 90) u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2187,Z6016,Z2187,Z2187⟩,⟨Z3386,Z6815,Z3386,Z3386⟩⟩,⟨⟨(R u71 Z361 71),(R Z5053 u117 117),(R Z7742 u28 28),(R u71 Z361 71)⟩,⟨(R u76 Z1430 76),Z5514,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2454,(R Z6256 u28 28),Z2454,Z2454⟩,⟨Z3651,Z6925,Z3651,Z3651⟩⟩,⟨⟨(R Z651 u109 109),(R Z5172 u84 84),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R (R Z1654 u88 88) u128 128),Z5667,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u62 (R u38 Z2780 38) 62),Z6468,(R u62 (R u38 Z2780 38) 62),(R u62 (R u38 Z2780 38) 62)⟩,⟨Z3863,Z7149,Z3863,Z3863⟩⟩,⟨⟨(R Z888 u26 26),(R (R Z5313 u26 26) u90 90),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u104 Z1855 104),(R Z5816 u107 107),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R Z3069 u107 107),Z6718,(R Z3069 u107 107),(R Z3069 u107 107)⟩,⟨(R (R Z4262 u26 26) u90 90),(R Z7355 u28 28),(R (R Z4262 u26 26) u90 90),(R (R Z4262 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4310 u26 26) u90 90),(R (R Z7440 u80 80) u88 88),(R u1 Z12 1)⟩,⟨(R Z967 u84 84),(R (R Z5338 u26 26) u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1977,Z5846,Z1977,Z1977⟩,⟨(R u126 Z3205 126),Z6748,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4942 u26 26) u90 90),Z7609,(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1207 u56 56),Z5426,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2256,Z6087,Z2256,Z2256⟩,⟨Z3489,(R (R Z6847 u28 28) u119 119),Z3489,Z3489⟩⟩,⟨⟨(R u76 Z467 76),(R (R (R Z5082 u26 26) u84 84) u90 90),Z7791,(R u76 Z467 76)⟩,⟨Z1499,(R Z5564 u109 109),Z1499,Z1499⟩,⟨Z2560,(R Z6322 u80 80),Z2560,Z2560⟩,⟨Z3733,(R (R Z6982 u28 28) u88 88),Z3733,Z3733⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5207 u26 26) u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1706,(R Z5694 u117 117),Z1706,Z1706⟩,⟨(R u57 Z2942 57),(R Z6539 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩,⟨Z3935,Z7211,Z3935,Z3935⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4462,(R Z7491 u28 28),(R u65 Z29 65)⟩,⟨Z1047,(R (R Z5357 u26 26) u90 90),Z1047,Z1047⟩,⟨(R u120 (R u104 Z2073 104) 120),(R Z5910 u88 88),(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,⟨(R Z3260 u128 128),(R Z6779 u80 80),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4975 u117 117),Z7660,(R u7 Z306 7)⟩,⟨Z1360,Z5467,Z1360,Z1360⟩,⟨Z2313,Z6148,Z2313,Z2313⟩,⟨Z3531,(R Z6873 u119 119),Z3531,Z3531⟩⟩,⟨⟨(R Z545 u107 107),(R Z5114 u84 84),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1566,(R Z5608 u107 107),Z1566,Z1566⟩,⟨(R Z2635 u52 52),Z6370,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3778,Z7046,Z3778,Z3778⟩⟩,⟨⟨Z761,Z5256,Z761,Z761⟩,⟨Z1767,Z5768,Z1767,Z1767⟩,⟨(R u121 Z2960 121),Z6608,(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨(R (R (R Z4126 u26 26) u84 84) u90 90),(R Z7253 u28 28),(R (R (R Z4126 u26 26) u84 84) u90 90),(R (R (R Z4126 u26 26) u84 84) u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4608 u107 107) u117 117),(R Z7527 u28 28),(R u65 Z62 65)⟩,⟨Z1089,(R (R (R Z5385 u26 26) u90 90) u107 107),Z1089,Z1089⟩,⟨(R Z2159 u46 46),Z5984,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3353,Z6799,Z3353,Z3353⟩⟩,⟨⟨(R u71 Z329 71),Z5019,(R Z7712 u88 88),(R u71 Z329 71)⟩,⟨Z1381,Z5494,Z1381,Z1381⟩,⟨Z2417,Z6208,Z2417,Z2417⟩,⟨Z3611,Z6898,Z3611,Z3611⟩⟩,⟨⟨Z599,(R Z5156 u84 84),Z599,Z599⟩,⟨Z1600,Z5638,Z1600,Z1600⟩,⟨(R u116 (R Z2716 u84 84) 116),Z6428,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,⟨Z3830,(R Z7097 u28 28),Z3830,Z3830⟩⟩,⟨⟨(R u65 Z845 65),Z5292,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1827,(R Z5796 u107 107),Z1827,Z1827⟩,⟨(R u57 Z3029 57),(R Z6670 u119 119),(R u57 Z3029 57),(R u57 Z3029 57)⟩,⟨(R Z4218 u107 107),(R Z7300 u80 80),(R Z4218 u107 107),(R Z4218 u107 107)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4911 u84 84),Z7574,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1143 7),(R (R (R Z5404 u26 26) u90 90) u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2198,(R Z6028 u119 119),Z2198,Z2198⟩,⟨Z3415,Z6822,Z3415,Z3415⟩⟩,⟨⟨(R u1 Z389 1),(R Z5061 u84 84),(R Z7748 u28 28),(R u1 Z389 1)⟩,⟨Z1458,Z5520,Z1458,Z1458⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),Z6272,(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,⟨Z3661,(R (R Z6936 u28 28) u80 80),Z3661,Z3661⟩⟩,⟨⟨Z657,(R Z5186 u84 84),Z657,Z657⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R Z5672 u107 107) u109 109),(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,⟨(R u62 (R u38 Z2792 38) 62),(R Z6492 u119 119),(R u62 (R u38 Z2792 38) 62),(R u62 (R u38 Z2792 38) 62)⟩,⟨Z3874,(R Z7173 u80 80),Z3874,Z3874⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R (R Z5318 u26 26) u90 90) u107 107),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u116 (R u104 Z1861 104) 116),(R Z5821 u109 109),(R u116 (R u104 Z1861 104) 116),(R u116 (R u104 Z1861 104) 116)⟩,⟨(R (R Z3094 u28 28) u64 64),Z6723,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩,⟨(R (R Z4276 u26 26) u90 90),Z7373,(R (R Z4276 u26 26) u90 90),(R (R Z4276 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4340 u109 109),(R Z7454 u80 80),(R u1 Z16 1)⟩,⟨Z973,(R (R (R Z5343 u26 26) u90 90) u107 107),Z973,Z973⟩,⟨(R u7 Z1995 7),Z5856,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3211,(R Z6753 u88 88),Z3211,Z3211⟩⟩,⟨⟨Z261,(R (R Z4947 u26 26) u90 90),(R Z7617 u119 119),Z261⟩,⟨(R u57 Z1251 57),(R Z5434 u107 107),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2280,Z6108,Z2280,Z2280⟩,⟨Z3503,Z6852,Z3503,Z3503⟩⟩,⟨⟨(R u76 Z479 76),(R (R (R Z5087 u26 26) u84 84) u90 90),(R Z7802 u119 119),(R u76 Z479 76)⟩,⟨(R u126 Z1541 126),Z5570,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2585,(R Z6336 u80 80),Z2585,Z2585⟩,⟨Z3739,(R Z6992 u28 28),Z3739,Z3739⟩⟩,⟨⟨(R u7 Z719 7),(R Z5227 u109 109),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1726,(R Z5703 u117 117),Z1726,Z1726⟩,⟨(R u57 Z2947 57),(R Z6558 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z4064,Z7219,Z4064,Z4064⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4478 u107 107),Z7498,(R u65 Z33 65)⟩,⟨Z1070,(R (R Z5362 u26 26) u90 90),Z1070,Z1070⟩,⟨(R u104 (R Z2078 u102 102) 104),(R Z5950 u119 119),(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨Z3319,(R (R Z6783 u28 28) u80 80),Z3319,Z3319⟩⟩,⟨⟨(R u7 Z316 7),(R Z4982 u107 107),(R (R Z7688 u28 28) u88 88),(R u7 Z316 7)⟩,⟨(R Z1366 u28 28),(R (R Z5473 u107 107) u109 109),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R Z2320 u46 46),(R Z6168 u119 119),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3548,Z6885,Z3548,Z3548⟩⟩,⟨⟨(R u76 Z580 76),(R Z5128 u84 84),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1580,Z5616,Z1580,Z1580⟩,⟨(R u116 Z2647 116),Z6392,(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3784,Z7059,Z3784,Z3784⟩⟩,⟨⟨(R Z780 u12 12),Z5272,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1779,(R Z5775 u117 117),Z1779,Z1779⟩,⟨(R u121 Z2964 121),(R Z6626 u119 119),(R u121 Z2964 121),(R u121 Z2964 121)⟩,⟨(R Z4142 u84 84),Z7262,(R Z4142 u84 84),(R Z4142 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4636 u109 109) u117 117),Z7535,(R u65 Z66 65)⟩,⟨Z1119,(R (R (R Z5390 u26 26) u90 90) u109 109),Z1119,Z1119⟩,⟨Z2169,(R Z5992 u28 28),Z2169,Z2169⟩,⟨Z3372,(R Z6805 u119 119),Z3372,Z3372⟩⟩,⟨⟨(R u71 Z333 71),(R Z5028 u107 107),(R Z7719 u88 88),(R u71 Z333 71)⟩,⟨Z1388,Z5501,Z1388,Z1388⟩,⟨Z2435,Z6222,Z2435,Z2435⟩,⟨Z3616,Z6913,Z3616,Z3616⟩⟩,⟨⟨Z621,(R (R Z5160 u84 84) u107 107),Z621,Z621⟩,⟨Z1604,Z5646,Z1604,Z1604⟩,⟨Z2731,Z6440,Z2731,Z2731⟩,⟨Z3839,(R Z7121 u88 88),Z3839,Z3839⟩⟩,⟨⟨(R u65 Z853 65),(R Z5299 u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1843 u40 40) u52 52),(R Z5802 u107 107),(R (R Z1843 u40 40) u52 52),(R (R Z1843 u40 40) u52 52)⟩,⟨(R u57 Z3033 57),(R Z6700 u119 119),(R u57 Z3033 57),(R u57 Z3033 57)⟩,⟨Z4246,(R Z7310 u28 28),Z4246,Z4246⟩⟩⟩,⟨⟨⟨Z141,(R Z4916 u84 84),(R Z7584 u88 88),Z141⟩,⟨(R u7 Z1149 7),(R (R Z5410 u26 26) u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2207,Z6040,Z2207,Z2207⟩,⟨Z3427,(R Z6830 u88 88),Z3427,Z3427⟩⟩,⟨⟨(R u65 Z418 65),(R Z5067 u84 84),(R Z7755 u28 28),(R u65 Z418 65)⟩,⟨(R Z1469 u30 30),Z5526,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u104 Z2491 104),(R Z6294 u80 80),(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3677,(R Z6942 u80 80),Z3677,Z3677⟩⟩,⟨⟨Z685,(R (R Z5193 u26 26) u90 90),Z685,Z685⟩,⟨(R u1 Z1672 1),(R (R Z5676 u107 107) u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2839,(R Z6502 u88 88),Z2839,Z2839⟩,⟨Z3878,Z7185,Z3878,Z3878⟩⟩,⟨⟨Z917,(R (R Z5322 u26 26) u90 90),Z917,Z917⟩,⟨Z1871,(R Z5827 u109 109),Z1871,Z1871⟩,⟨(R Z3120 u128 128),(R Z6730 u119 119),(R Z3120 u128 128),(R Z3120 u128 128)⟩,⟨(R (R (R Z4284 u26 26) u90 90) u109 109),(R (R Z7400 u80 80) u88 88),(R (R (R Z4284 u26 26) u90 90) u109 109),(R (R (R Z4284 u26 26) u90 90) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4400,(R (R Z7467 u80 80) u119 119),(R u65 Z20 65)⟩,⟨(R (R Z994 u28 28) u52 52),(R (R Z5347 u26 26) u90 90),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u104 (R u71 Z2010 71) 104),(R Z5864 u117 117),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨Z3231,Z6761,Z3231,Z3231⟩⟩,⟨⟨Z290,Z4952,(R (R Z7633 u28 28) u88 88),Z290⟩,⟨(R u121 Z1279 121),Z5438,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u76 Z2284 76),Z6120,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3510,Z6859,Z3510,Z3510⟩⟩,⟨⟨Z509,(R Z5101 u84 84),Z7820,Z509⟩,⟨Z1553,Z5580,Z1553,Z1553⟩,⟨(R u116 Z2602 116),Z6352,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3758,Z7001,Z3758,Z3758⟩⟩,⟨⟨(R u7 Z725 7),Z5234,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1758,(R Z5755 u107 107),Z1758,Z1758⟩,⟨(R u121 Z2951 121),Z6576,(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R Z4108 u117 117),(R Z7228 u28 28),(R Z4108 u117 117),(R Z4108 u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4566,(R (R Z7512 u28 28) u88 88),(R u1 Z37 1)⟩,⟨(R Z1075 u117 117),(R (R Z5376 u26 26) u90 90),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u57 Z2095 57),Z5962,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3324,(R Z6787 u80 80),Z3324,Z3324⟩⟩,⟨⟨(R u71 Z320 71),(R Z4987 u117 117),(R (R Z7693 u28 28) u88 88),(R u71 Z320 71)⟩,⟨Z1372,(R Z5479 u107 107),Z1372,Z1372⟩,⟨(R (R Z2396 u102 102) u109 109),Z6180,(R (R Z2396 u102 102) u109 109),(R (R Z2396 u102 102) u109 109)⟩,⟨Z3579,Z6889,Z3579,Z3579⟩⟩,⟨⟨(R u76 Z587 76),(R (R Z5134 u84 84) u117 117),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1586,(R Z5623 u107 107),Z1586,Z1586⟩,⟨(R u120 (R u116 Z2693 116) 120),(R Z6408 u88 88),(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,⟨Z3801,(R Z7068 u80 80),Z3801,Z3801⟩⟩,⟨⟨Z811,(R Z5278 u107 107),Z811,Z811⟩,⟨(R Z1813 u107 107),(R Z5784 u117 117),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6642,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨(R Z4171 u84 84),Z7274,(R Z4171 u84 84),(R Z4171 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4666,Z7548,(R u65 Z70 65)⟩,⟨(R Z1127 u118 118),(R (R (R Z5395 u26 26) u90 90) u109 109),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2180,Z6002,Z2180,Z2180⟩,⟨Z3378,Z6810,Z3378,Z3378⟩⟩,⟨⟨(R u7 Z337 7),Z5040,(R Z7737 u28 28),(R u7 Z337 7)⟩,⟨Z1392,Z5509,Z1392,Z1392⟩,⟨(R (R Z2450 u107 107) u109 109),Z6240,(R (R Z2450 u107 107) u109 109),(R (R Z2450 u107 107) u109 109)⟩,⟨Z3642,(R Z6921 u88 88),Z3642,Z3642⟩⟩,⟨⟨Z646,(R (R Z5167 u84 84) u109 109),Z646,Z646⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5663 u107 107),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2740,(R Z6452 u88 88),Z2740,Z2740⟩,⟨Z3859,(R (R Z7136 u28 28) u119 119),Z3859,Z3859⟩⟩,⟨⟨Z864,Z5306,Z864,Z864⟩,⟨(R u116 (R u104 Z1850 104) 116),(R Z5809 u107 107),(R u116 (R u104 Z1850 104) 116),(R u116 (R u104 Z1850 104) 116)⟩,⟨(R u121 Z3048 121),Z6714,(R u121 Z3048 121),(R u121 Z3048 121)⟩,⟨(R (R Z4254 u26 26) u90 90),(R Z7332 u88 88),(R (R Z4254 u26 26) u90 90),(R (R Z4254 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z4929 u109 109),(R Z7591 u28 28),(R Z166 u12 12)⟩,⟨(R (R Z1177 u88 88) u119 119),(R (R Z5417 u26 26) u90 90),(R (R Z1177 u88 88) u119 119),(R (R Z1177 u88 88) u119 119)⟩,⟨Z2243,Z6052,Z2243,Z2243⟩,⟨Z3443,(R Z6835 u88 88),Z3443,Z3443⟩⟩,⟨⟨(R u65 Z427 65),(R Z5072 u84 84),Z7769,(R u65 Z427 65)⟩,⟨Z1481,(R Z5542 u107 107),Z1481,Z1481⟩,⟨(R u57 Z2518 57),(R Z6304 u80 80),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3712,Z6962,Z3712,Z3712⟩⟩,⟨⟨(R Z699 u80 80),(R (R Z5198 u26 26) u90 90),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R u65 Z1692 65),(R (R Z5683 u109 109) u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2849 u56 56),(R Z6518 u88 88),(R Z2849 u56 56),(R Z2849 u56 56)⟩,⟨Z3882,(R Z7193 u80 80),Z3882,Z3882⟩⟩,⟨⟨Z932,(R (R Z5327 u26 26) u90 90),Z932,Z932⟩,⟨(R (R Z1919 u102 102) u109 109),(R (R Z5833 u109 109) u117 117),(R (R Z1919 u102 102) u109 109),(R (R Z1919 u102 102) u109 109)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6734,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩,⟨(R (R Z4293 u26 26) u90 90),(R (R Z7413 u28 28) u80 80),(R (R Z4293 u26 26) u90 90),(R (R Z4293 u26 26) u90 90)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4306 u26 26) u90 90),(R Z7427 u80 80),(R u1 Z5 1)⟩,⟨Z956,(R (R Z5333 u26 26) u90 90),Z956,Z956⟩,⟨(R (R (R u38 Z1945 38) u40 40) u46 46),Z5841,(R (R (R u38 Z1945 38) u40 40) u46 46),(R (R (R u38 Z1945 38) u40 40) u46 46)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),Z6744,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4937 u26 26) u90 90),Z7601,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1203,(R Z5423 u109 109),Z1203,Z1203⟩,⟨Z2250,Z6074,Z2250,Z2250⟩,⟨Z3471,(R Z6842 u28 28),Z3471,Z3471⟩⟩,⟨⟨Z440,(R (R (R (R Z5079 u26 26) u84 84) u90 90) u107 107),Z7779,Z440⟩,⟨Z1496,(R Z5558 u107 107),Z1496,Z1496⟩,⟨(R u121 Z2542 121),(R Z6316 u80 80),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3722,Z6975,Z3722,Z3722⟩⟩,⟨⟨(R Z704 u80 80),(R (R Z5203 u26 26) u90 90),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R u65 Z1701 65),Z5691,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2939 57),(R (R Z6532 u88 88) u119 119),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R Z3903 u84 84),Z7202,(R Z3903 u84 84),(R Z3903 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4450,(R Z7483 u80 80),(R u65 Z26 65)⟩,⟨Z1041,(R (R (R Z5354 u26 26) u90 90) u107 107),Z1041,Z1041⟩,⟨(R u104 Z2061 104),(R Z5894 u80 80),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨Z3256,Z6772,Z3256,Z3256⟩⟩,⟨⟨(R Z298 u102 102),Z4965,(R Z7646 u28 28),(R Z298 u102 102)⟩,⟨Z1353,Z5453,Z1353,Z1353⟩,⟨Z2306,Z6136,Z2306,Z2306⟩,⟨Z3521,Z6866,Z3521,Z3521⟩⟩,⟨⟨(R u76 Z522 76),(R (R Z5107 u84 84) u109 109),Z7837,(R u76 Z522 76)⟩,⟨Z1563,Z5592,Z1563,Z1563⟩,⟨Z2631,(R Z6363 u28 28),Z2631,Z2631⟩,⟨Z3764,Z7024,Z3764,Z3764⟩⟩,⟨⟨(R u71 Z749 71),Z5246,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1763 u102 102),(R Z5762 u109 109),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u121 Z2957 121),(R Z6600 u119 119),(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R Z4122 u84 84),(R Z7248 u28 28),(R Z4122 u84 84),(R Z4122 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4602 u107 107),(R Z7523 u28 28),(R u1 Z42 1)⟩,⟨Z1082,(R (R (R (R Z5382 u26 26) u90 90) u107 107) u109 109),Z1082,Z1082⟩,⟨Z2136,Z5976,Z2136,Z2136⟩,⟨Z3341,(R Z6795 u88 88),Z3341,Z3341⟩⟩,⟨⟨(R u71 Z326 71),(R Z5012 u107 107),(R Z7705 u88 88),(R u71 Z326 71)⟩,⟨Z1377,Z5488,Z1377,Z1377⟩,⟨Z2411,Z6200,Z2411,Z2411⟩,⟨Z3606,Z6894,Z3606,Z3606⟩⟩,⟨⟨(R (R u76 Z595 76) u80 80),(R Z5152 u84 84),(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨Z1595,(R Z5631 u109 109),Z1595,Z1595⟩,⟨(R u120 (R u116 Z2703 116) 120),Z6420,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,⟨Z3823,(R Z7075 u80 80),Z3823,Z3823⟩⟩,⟨⟨(R u1 Z830 1),(R Z5287 u109 109),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1818,(R (R (R Z5792 u107 107) u109 109) u117 117),Z1818,Z1818⟩,⟨(R u57 Z3020 57),Z6661,(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨(R (R Z4192 u26 26) u90 90),(R (R Z7297 u28 28) u80 80),(R (R Z4192 u26 26) u90 90),(R (R Z4192 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4904 u84 84),(R Z7568 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1137 7),(R (R Z5401 u26 26) u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2188,Z6018,Z2188,Z2188⟩,⟨Z3388,(R Z6817 u119 119),Z3388,Z3388⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z5056,(R Z7744 u28 28),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u76 Z1439 76),Z5515,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2461,Z6260,Z2461,Z2461⟩,⟨Z3653,Z6928,Z3653,Z3653⟩⟩,⟨⟨Z652,(R Z5173 u84 84),Z652,Z652⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z5668 u117 117),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u62 Z2781 62),Z6472,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3866,Z7154,Z3866,Z3866⟩⟩,⟨⟨Z897,(R (R Z5314 u26 26) u90 90),Z897,Z897⟩,⟨(R u116 (R u104 Z1856 104) 116),(R Z5817 u109 109),(R u116 (R u104 Z1856 104) 116),(R u116 (R u104 Z1856 104) 116)⟩,⟨Z3071,Z6719,Z3071,Z3071⟩,⟨(R (R Z4266 u26 26) u90 90),(R Z7359 u28 28),(R (R Z4266 u26 26) u90 90),(R (R Z4266 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4316,(R (R Z7444 u28 28) u80 80),(R u1 Z13 1)⟩,⟨(R Z968 u84 84),(R (R Z5339 u26 26) u90 90),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u7 Z1990 7),(R Z5848 u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z3206 126),(R Z6749 u80 80),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z4943 u26 26) u90 90) u107 107),Z7612,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1235,(R Z5427 u117 117),Z1235,Z1235⟩,⟨Z2259,Z6092,Z2259,Z2259⟩,⟨Z3498,Z6848,Z3498,Z3498⟩⟩,⟨⟨(R u76 Z470 76),(R (R (R Z5083 u26 26) u84 84) u90 90),Z7797,(R u76 Z470 76)⟩,⟨(R u126 Z1530 126),(R Z5565 u109 109),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R Z2581 u52 52),(R Z6324 u80 80),(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3735,(R Z6984 u88 88),Z3735,Z3735⟩⟩,⟨⟨(R u7 Z713 7),(R Z5213 u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1712,Z5696,Z1712,Z1712⟩,⟨(R u57 Z2943 57),(R Z6542 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨(R Z4050 u84 84),Z7212,(R Z4050 u84 84),(R Z4050 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4466,Z7493,(R u65 Z30 65)⟩,⟨Z1049,(R (R Z5358 u26 26) u90 90),Z1049,Z1049⟩,⟨(R u104 Z2074 104),Z5918,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R (R Z3261 u119 119) u128 128),(R Z6780 u80 80),(R (R Z3261 u119 119) u128 128),(R (R Z3261 u119 119) u128 128)⟩⟩,⟨⟨(R u7 Z308 7),Z4978,Z7663,(R u7 Z308 7)⟩,⟨(R Z1362 u28 28),Z5468,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R Z2316 u46 46),Z6154,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3545,Z6878,Z3545,Z3545⟩⟩,⟨⟨(R u76 Z574 76),(R (R Z5119 u84 84) u109 109),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1574,(R Z5609 u109 109),Z1574,Z1574⟩,⟨(R Z2637 u52 52),Z6374,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3780,Z7054,Z3780,Z3780⟩⟩,⟨⟨Z773,Z5257,Z773,Z773⟩,⟨Z1770,Z5772,Z1770,Z1770⟩,⟨(R u121 Z2961 121),Z6614,(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R Z4131 u84 84),(R (R Z7256 u28 28) u119 119),(R Z4131 u84 84),(R Z4131 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4614 u107 107),(R Z7528 u28 28),(R u65 Z63 65)⟩,⟨(R Z1102 u30 30),(R (R (R (R Z5386 u26 26) u90 90) u107 107) u117 117),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R Z2161 u46 46),(R Z5986 u88 88),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3355,Z6800,Z3355,Z3355⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z5021 u107 107) u109 109),(R Z7714 u88 88),(R u71 Z330 71)⟩,⟨Z1384,(R Z5495 u117 117),Z1384,Z1384⟩,⟨Z2425,Z6212,Z2425,Z2425⟩,⟨Z3613,(R Z6900 u119 119),Z3613,Z3613⟩⟩,⟨⟨Z609,(R (R (R Z5157 u84 84) u107 107) u109 109),Z609,Z609⟩,⟨Z1601,(R Z5639 u117 117),Z1601,Z1601⟩,⟨Z2722,Z6434,Z2722,Z2722⟩,⟨Z3833,Z7099,Z3833,Z3833⟩⟩,⟨⟨(R u65 Z847 65),(R Z5294 u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1833,(R (R Z5798 u107 107) u117 117),Z1833,Z1833⟩,⟨(R u57 Z3030 57),(R Z6672 u119 119),(R u57 Z3030 57),(R u57 Z3030 57)⟩,⟨(R Z4224 u109 109),(R Z7303 u80 80),(R Z4224 u109 109),(R Z4224 u109 109)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4912 u84 84) u107 107),(R (R Z7578 u28 28) u88 88),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1145 7),(R (R Z5406 u26 26) u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2200,Z6030,Z2200,Z2200⟩,⟨Z3422,Z6823,Z3422,Z3422⟩⟩,⟨⟨(R u1 Z392 1),(R Z5063 u84 84),(R Z7750 u28 28),(R u1 Z392 1)⟩,⟨Z1459,Z5522,Z1459,Z1459⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),Z6280,(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,⟨Z3663,(R Z6937 u80 80),Z3663,Z3663⟩⟩,⟨⟨Z663,(R (R Z5188 u84 84) u117 117),Z663,Z663⟩,⟨Z1659,(R Z5673 u107 107),Z1659,Z1659⟩,⟨Z2836,(R (R Z6494 u28 28) u88 88),Z2836,Z2836⟩,⟨Z3875,(R Z7178 u28 28),Z3875,Z3875⟩⟩,⟨⟨(R Z913 u84 84),(R (R (R Z5319 u26 26) u90 90) u109 109),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u104 Z1862 104),(R Z5822 u109 109),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),Z6724,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩,⟨(R (R (R Z4278 u26 26) u90 90) u107 107),Z7379,(R (R (R Z4278 u26 26) u90 90) u107 107),(R (R (R Z4278 u26 26) u90 90) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4356 u117 117),(R Z7457 u80 80),(R u1 Z17 1)⟩,⟨Z976,(R (R (R Z5344 u26 26) u90 90) u109 109),Z976,Z976⟩,⟨(R u7 Z1996 7),(R Z5858 u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3228,(R Z6754 u28 28),Z3228,Z3228⟩⟩,⟨⟨(R u38 Z267 38),(R (R (R Z4948 u26 26) u90 90) u117 117),Z7619,(R u38 Z267 38)⟩,⟨(R u121 Z1274 121),(R Z5435 u109 109),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u76 Z2281 76),(R Z6112 u80 80),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3505,Z6853,Z3505,Z3505⟩⟩,⟨⟨(R u76 Z481 76),(R Z5088 u84 84),Z7812,(R u76 Z481 76)⟩,⟨(R u126 Z1542 126),Z5571,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2586 u52 52),(R Z6338 u80 80),(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3754,(R Z6993 u28 28),Z3754,Z3754⟩⟩,⟨⟨(R u7 Z720 7),Z5228,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u38 Z1729 38),Z5707,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R u57 Z2948 57),(R Z6560 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩,⟨Z4082,Z7220,Z4082,Z4082⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4490,(R Z7502 u28 28),(R u65 Z34 65)⟩,⟨(R Z1072 u117 117),(R (R (R Z5373 u26 26) u90 90) u107 107),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2083,Z5956,Z2083,Z2083⟩,⟨Z3320,(R Z6784 u80 80),Z3320,Z3320⟩⟩,⟨⟨(R u7 Z317 7),(R Z4983 u109 109),(R (R Z7689 u28 28) u88 88),(R u7 Z317 7)⟩,⟨Z1368,(R Z5474 u107 107),Z1368,Z1368⟩,⟨(R u126 Z2386 126),Z6172,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3550,(R Z6886 u80 80),Z3550,Z3550⟩⟩,⟨⟨(R u76 Z581 76),(R Z5131 u84 84),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1581,(R (R Z5617 u107 107) u109 109),Z1581,Z1581⟩,⟨(R u116 Z2648 116),(R Z6400 u119 119),(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3786,Z7060,Z3786,Z3786⟩⟩,⟨⟨(R Z781 u12 12),(R Z5273 u117 117),(R Z781 u12 12),(R Z781 u12 12)⟩,⟨Z1787,Z5777,Z1787,Z1787⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6628 u119 119),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,⟨(R (R Z4154 u84 84) u107 107),Z7265,(R (R Z4154 u84 84) u107 107),(R (R Z4154 u84 84) u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4644 u109 109),Z7539,(R u65 Z67 65)⟩,⟨(R (R Z1124 u88 88) u118 118),(R (R (R Z5391 u26 26) u90 90) u109 109),(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨Z2171,Z5996,Z2171,Z2171⟩,⟨Z3373,(R Z6807 u88 88),Z3373,Z3373⟩⟩,⟨⟨Z334,(R Z5029 u109 109),(R Z7727 u88 88),Z334⟩,⟨Z1389,Z5502,Z1389,Z1389⟩,⟨Z2437,Z6224,Z2437,Z2437⟩,⟨Z3618,Z6918,Z3618,Z3618⟩⟩,⟨⟨Z623,(R (R Z5163 u84 84) u107 107),Z623,Z623⟩,⟨Z1605,(R Z5648 u117 117),Z1605,Z1605⟩,⟨Z2732,(R Z6446 u119 119),Z2732,Z2732⟩,⟨Z3840,(R Z7128 u28 28),Z3840,Z3840⟩⟩,⟨⟨(R u65 Z854 65),Z5301,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1844 u40 40) u52 52),(R (R Z5803 u107 107) u117 117),(R (R Z1844 u40 40) u52 52),(R (R Z1844 u40 40) u52 52)⟩,⟨(R u57 Z3034 57),(R Z6706 u119 119),(R u57 Z3034 57),(R u57 Z3034 57)⟩,⟨Z4248,(R Z7322 u28 28),Z4248,Z4248⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4919 u84 84),(R Z7588 u28 28),(R Z162 u12 12)⟩,⟨(R u71 Z1167 71),(R (R Z5411 u26 26) u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2210,(R Z6044 u80 80),Z2210,Z2210⟩,⟨Z3428,(R Z6831 u88 88),Z3428,Z3428⟩⟩,⟨⟨(R u65 Z421 65),(R Z5068 u84 84),(R Z7763 u28 28),(R u65 Z421 65)⟩,⟨(R Z1470 u30 30),Z5527,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R (R Z2503 u80 80) u128 128),(R Z6296 u80 80),(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3707,(R Z6949 u28 28),Z3707,Z3707⟩⟩,⟨⟨Z687,(R (R Z5194 u26 26) u90 90),Z687,Z687⟩,⟨(R u1 Z1677 1),(R Z5678 u107 107),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2842,(R Z6506 u88 88),Z2842,Z2842⟩,⟨Z3879,(R Z7188 u80 80),Z3879,Z3879⟩⟩,⟨⟨Z919,(R (R (R Z5323 u26 26) u90 90) u117 117),Z919,Z919⟩,⟨(R u38 Z1879 38),(R (R Z5828 u109 109) u117 117),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨Z3124,Z6731,Z3124,Z3124⟩,⟨(R (R Z4286 u26 26) u90 90),(R (R Z7401 u28 28) u80 80),(R (R Z4286 u26 26) u90 90),(R (R Z4286 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4404,(R Z7468 u80 80),(R u65 Z21 65)⟩,⟨(R (R Z996 u28 28) u52 52),(R (R (R Z5348 u26 26) u90 90) u117 117),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u104 (R u71 Z2012 71) 104),Z5868,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R Z3232 u64 64),(R Z6763 u119 119),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z294,Z4953,(R Z7636 u88 88),Z294⟩,⟨(R u121 Z1280 121),(R Z5439 u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u76 Z2286 76),Z6124,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3512,Z6860,Z3512,Z3512⟩⟩,⟨⟨(R Z514 u12 12),(R Z5102 u84 84),(R Z7822 u119 119),(R Z514 u12 12)⟩,⟨Z1554,(R Z5583 u117 117),Z1554,Z1554⟩,⟨(R Z2611 u118 118),Z6356,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3759,Z7005,Z3759,Z3759⟩⟩,⟨⟨(R u71 Z742 71),(R Z5239 u109 109),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1759 u102 102),(R (R Z5757 u107 107) u117 117),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u121 Z2953 121),Z6580,(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨Z4114,(R Z7240 u88 88),Z4114,Z4114⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4582,(R Z7514 u88 88),(R u1 Z38 1)⟩,⟨Z1076,(R (R Z5377 u26 26) u90 90),Z1076,Z1076⟩,⟨(R u57 Z2100 57),Z5964,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3326,(R Z6789 u80 80),Z3326,Z3326⟩⟩,⟨⟨(R u71 Z321 71),Z4989,(R (R (R Z7696 u28 28) u88 88) u119 119),(R u71 Z321 71)⟩,⟨Z1373,(R Z5480 u107 107),Z1373,Z1373⟩,⟨Z2401,Z6184,Z2401,Z2401⟩,⟨Z3589,(R Z6890 u88 88),Z3589,Z3589⟩⟩,⟨⟨(R u76 Z588 76),(R Z5136 u84 84),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1588,(R Z5624 u107 107),Z1588,Z1588⟩,⟨(R u116 Z2695 116),(R Z6410 u28 28),(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3803,(R Z7069 u80 80),Z3803,Z3803⟩⟩,⟨⟨(R u1 Z814 1),(R Z5279 u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1814,Z5788,Z1814,Z1814⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6644,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,⟨(R (R Z4174 u84 84) u117 117),Z7275,(R (R Z4174 u84 84) u117 117),(R (R Z4174 u84 84) u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4670,Z7549,(R u65 Z71 65)⟩,⟨(R (R Z1128 u88 88) u118 118),(R (R (R Z5396 u26 26) u90 90) u109 109),(R (R Z1128 u88 88) u118 118),(R (R Z1128 u88 88) u118 118)⟩,⟨Z2183,Z6004,Z2183,Z2183⟩,⟨Z3382,Z6811,Z3382,Z3382⟩⟩,⟨⟨(R u7 Z339 7),Z5041,(R Z7738 u28 28),(R u7 Z339 7)⟩,⟨Z1393,Z5511,Z1393,Z1393⟩,⟨(R Z2451 u109 109),Z6244,(R Z2451 u109 109),(R Z2451 u109 109)⟩,⟨Z3645,(R Z6922 u28 28),Z3645,Z3645⟩⟩,⟨⟨(R Z647 u109 109),(R (R (R Z5168 u84 84) u109 109) u117 117),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5664 u109 109),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2741,(R Z6456 u28 28),Z2741,Z2741⟩,⟨Z3860,Z7138,Z3860,Z3860⟩⟩,⟨⟨Z877,(R Z5308 u117 117),Z877,Z877⟩,⟨(R u104 Z1851 104),(R Z5810 u107 107),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u121 Z3055 121),Z6715,(R u121 Z3055 121),(R u121 Z3055 121)⟩,⟨(R (R Z4256 u26 26) u90 90),(R Z7333 u28 28),(R (R Z4256 u26 26) u90 90),(R (R Z4256 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4930,(R Z7593 u28 28),(R Z190 u84 84)⟩,⟨Z1187,Z5418,Z1187,Z1187⟩,⟨Z2244,Z6056,Z2244,Z2244⟩,⟨Z3445,(R (R Z6838 u88 88) u119 119),Z3445,Z3445⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z5073 u26 26) u84 84) u90 90),Z7772,(R u65 Z428 65)⟩,⟨Z1484,Z5549,Z1484,Z1484⟩,⟨(R u57 Z2521 57),(R (R Z6306 u80 80) u88 88),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3713,Z6963,Z3713,Z3713⟩⟩,⟨⟨(R Z700 u80 80),(R (R (R Z5199 u26 26) u90 90) u107 107),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨(R u65 Z1694 65),(R Z5685 u109 109),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2850 u56 56),(R Z6520 u88 88),(R Z2850 u56 56),(R Z2850 u56 56)⟩,⟨Z3883,(R Z7194 u80 80),Z3883,Z3883⟩⟩,⟨⟨Z938,(R (R Z5328 u26 26) u90 90),Z938,Z938⟩,⟨(R (R (R Z1921 u102 102) u109 109) u117 117),(R (R Z5834 u109 109) u117 117),(R (R (R Z1921 u102 102) u109 109) u117 117),(R (R (R Z1921 u102 102) u109 109) u117 117)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6735,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩,⟨(R (R Z4294 u26 26) u90 90),(R Z7414 u80 80),(R (R Z4294 u26 26) u90 90),(R (R Z4294 u26 26) u90 90)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4307 u26 26) u90 90),(R (R Z7436 u80 80) u88 88),(R u1 Z6 1)⟩,⟨(R Z964 u84 84),(R (R Z5335 u26 26) u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R u38 Z1949 38) u46 46),Z5842,(R (R u38 Z1949 38) u46 46),(R (R u38 Z1949 38) u46 46)⟩,⟨(R u126 Z3198 126),Z6745,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4939 u26 26) u90 90),Z7605,(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1205 u56 56),Z5424,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2253,Z6080,Z2253,Z2253⟩,⟨Z3472,(R Z6844 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R (R (R (R Z5080 u26 26) u84 84) u90 90) u109 109),(R Z7781 u119 119),(R (R Z461 u12 12) u26 26)⟩,⟨Z1497,(R Z5561 u109 109),Z1497,Z1497⟩,⟨(R u121 Z2547 121),(R Z6318 u80 80),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3725,Z6976,Z3725,Z3725⟩⟩,⟨⟨Z705,(R (R (R Z5204 u26 26) u90 90) u117 117),Z705,Z705⟩,⟨(R u65 Z1703 65),Z5692,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2940 57),(R Z6536 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R (R Z3911 u26 26) u90 90),(R Z7204 u88 88),(R (R Z3911 u26 26) u90 90),(R (R Z3911 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4453 u117 117),(R (R Z7485 u80 80) u119 119),(R u65 Z27 65)⟩,⟨Z1044,(R (R (R Z5355 u26 26) u90 90) u109 109),Z1044,Z1044⟩,⟨(R u120 (R u104 Z2062 104) 120),Z5902,(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,⟨(R (R Z3258 u119 119) u128 128),Z6773,(R (R Z3258 u119 119) u128 128),(R (R Z3258 u119 119) u128 128)⟩⟩,⟨⟨(R u7 Z303 7),Z4966,(R Z7648 u28 28),(R u7 Z303 7)⟩,⟨Z1358,(R Z5464 u107 107),Z1358,Z1358⟩,⟨Z2308,Z6138,Z2308,Z2308⟩,⟨Z3524,(R Z6868 u119 119),Z3524,Z3524⟩⟩,⟨⟨(R u76 Z525 76),(R Z5110 u84 84),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1564,Z5596,Z1564,Z1564⟩,⟨Z2632,(R Z6364 u28 28),Z2632,Z2632⟩,⟨Z3775,Z7031,Z3775,Z3775⟩⟩,⟨⟨(R u71 Z751 71),Z5252,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1764 u102 102),(R (R Z5764 u109 109) u117 117),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R u121 Z2958 121),Z6602,(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨(R Z4123 u84 84),(R Z7249 u28 28),(R Z4123 u84 84),(R Z4123 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4603 u107 107),(R Z7524 u28 28),(R u1 Z43 1)⟩,⟨Z1086,(R (R (R Z5383 u26 26) u90 90) u107 107),Z1086,Z1086⟩,⟨Z2151,Z5979,Z2151,Z2151⟩,⟨Z3351,(R Z6796 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u71 Z327 71),(R Z5013 u109 109),(R Z7708 u88 88),(R u71 Z327 71)⟩,⟨Z1378,Z5492,Z1378,Z1378⟩,⟨Z2413,Z6202,Z2413,Z2413⟩,⟨Z3609,Z6895,Z3609,Z3609⟩⟩,⟨⟨(R (R u76 Z597 76) u80 80),(R (R Z5153 u84 84) u117 117),(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨Z1597,Z5636,Z1597,Z1597⟩,⟨(R u120 (R u116 Z2704 116) 120),Z6422,(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,⟨Z3824,(R Z7078 u80 80),Z3824,Z3824⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5288 u109 109) u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1820,(R (R Z5794 u107 107) u109 109),Z1820,Z1820⟩,⟨(R u57 Z3021 57),Z6662,(R u57 Z3021 57),(R u57 Z3021 57)⟩,⟨Z4196,(R Z7298 u80 80),Z4196,Z4196⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4905 u26 26) u84 84) u90 90),Z7570,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1139 7),(R (R Z5402 u26 26) u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2194,Z6020,Z2194,Z2194⟩,⟨Z3390,(R Z6818 u88 88),Z3390,Z3390⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R (R (R Z5057 u26 26) u84 84) u90 90),(R Z7745 u28 28),(R u104 (R u71 Z367 71) 104)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5516,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),Z6264,(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,⟨Z3656,(R Z6932 u80 80),Z3656,Z3656⟩⟩,⟨⟨Z653,(R Z5176 u84 84),Z653,Z653⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),Z5670,(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,⟨(R u62 (R u38 Z2789 38) 62),Z6484,(R u62 (R u38 Z2789 38) 62),(R u62 (R u38 Z2789 38) 62)⟩,⟨Z3868,Z7155,Z3868,Z3868⟩⟩,⟨⟨Z909,(R (R Z5315 u26 26) u90 90),Z909,Z909⟩,⟨(R u104 Z1857 104),(R Z5818 u109 109),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z6720 u88 88),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩,⟨(R (R Z4268 u26 26) u90 90),Z7366,(R (R Z4268 u26 26) u90 90),(R (R Z4268 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4319,(R (R Z7445 u28 28) u80 80),(R u1 Z14 1)⟩,⟨Z969,(R (R Z5340 u26 26) u90 90),Z969,Z969⟩,⟨(R u7 Z1992 7),(R Z5849 u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z3209 126),Z6750,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4944 u26 26) u90 90) u109 109),Z7614,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u57 Z1248 57),Z5431,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2264 u12 12),(R Z6100 u119 119),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3500,Z6849,Z3500,Z3500⟩⟩,⟨⟨Z473,(R (R (R (R Z5084 u26 26) u84 84) u90 90) u117 117),Z7799,Z473⟩,⟨(R u126 Z1535 126),Z5567,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2582 u52 52),(R Z6328 u80 80),(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3737,(R Z6985 u88 88),Z3737,Z3737⟩⟩,⟨⟨(R u7 Z714 7),Z5222,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u38 Z1723 38),(R Z5698 u117 117),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u57 Z2945 57),(R Z6548 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R (R Z4058 u26 26) u90 90),(R Z7216 u88 88),(R (R Z4058 u26 26) u90 90),(R (R Z4058 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4467,Z7494,(R u65 Z31 65)⟩,⟨Z1050,(R (R (R Z5359 u26 26) u90 90) u117 117),Z1050,Z1050⟩,⟨(R u120 (R u104 Z2075 104) 120),Z5930,(R u120 (R u104 Z2075 104) 120),(R u120 (R u104 Z2075 104) 120)⟩,⟨Z3317,(R Z6781 u80 80),Z3317,Z3317⟩⟩,⟨⟨(R u7 Z314 7),Z4979,Z7667,(R u7 Z314 7)⟩,⟨(R Z1363 u28 28),Z5471,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2318 u46 46),Z6156,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3546,(R Z6880 u119 119),Z3546,Z3546⟩⟩,⟨⟨(R u76 Z575 76),(R Z5125 u84 84),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1577,Z5610,Z1577,Z1577⟩,⟨(R u116 Z2642 116),Z6380,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3782,Z7055,Z3782,Z3782⟩⟩,⟨⟨Z774,(R Z5268 u107 107),Z774,Z774⟩,⟨Z1771,Z5773,Z1771,Z1771⟩,⟨(R u121 Z2962 121),Z6618,(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R Z4134 u84 84),Z7258,(R Z4134 u84 84),(R Z4134 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4618 u107 107),(R (R Z7530 u28 28) u119 119),(R u65 Z64 65)⟩,⟨Z1107,(R (R (R Z5388 u26 26) u90 90) u107 107),Z1107,Z1107⟩,⟨(R Z2162 u46 46),(R Z5988 u88 88),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3357,Z6802,Z3357,Z3357⟩⟩,⟨⟨(R u71 Z331 71),(R Z5022 u107 107),(R Z7715 u88 88),(R u71 Z331 71)⟩,⟨Z1386,Z5498,Z1386,Z1386⟩,⟨Z2426,Z6218,Z2426,Z2426⟩,⟨Z3614,(R Z6902 u80 80),Z3614,Z3614⟩⟩,⟨⟨Z615,(R (R Z5158 u84 84) u107 107),Z615,Z615⟩,⟨Z1602,Z5642,Z1602,Z1602⟩,⟨Z2723,Z6436,Z2723,Z2723⟩,⟨Z3835,Z7100,Z3835,Z3835⟩⟩,⟨⟨(R u65 Z849 65),Z5296,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1839 u40 40) u52 52),(R Z5800 u107 107),(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,⟨(R u57 Z3031 57),Z6690,(R u57 Z3031 57),(R u57 Z3031 57)⟩,⟨Z4236,Z7308,Z4236,Z4236⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4914 u84 84),(R Z7580 u88 88),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1146 7),(R (R Z5407 u26 26) u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2204,Z6032,Z2204,Z2204⟩,⟨Z3424,Z6825,Z3424,Z3424⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z5064 u84 84) u107 107),(R Z7751 u28 28),(R u1 Z398 1)⟩,⟨Z1461,(R Z5523 u107 107),Z1461,Z1461⟩,⟨(R u104 Z2482 104),Z6284,(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3666,(R Z6938 u80 80),Z3666,Z3666⟩⟩,⟨⟨Z683,(R (R Z5189 u84 84) u117 117),Z683,Z683⟩,⟨(R u1 Z1663 1),(R Z5674 u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2837,(R (R Z6496 u28 28) u88 88),Z2837,Z2837⟩,⟨Z3876,Z7179,Z3876,Z3876⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5320 u26 26) u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u116 (R u104 Z1863 104) 116),(R (R Z5824 u109 109) u117 117),(R u116 (R u104 Z1863 104) 116),(R u116 (R u104 Z1863 104) 116)⟩,⟨(R u116 Z3106 116),Z6725,(R u116 Z3106 116),(R u116 Z3106 116)⟩,⟨(R (R (R Z4280 u26 26) u90 90) u107 107),Z7392,(R (R (R Z4280 u26 26) u90 90) u107 107),(R (R (R Z4280 u26 26) u90 90) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4371,(R Z7461 u80 80),(R u1 Z18 1)⟩,⟨Z982,(R (R Z5345 u26 26) u90 90),Z982,Z982⟩,⟨(R u7 Z1997 7),(R Z5859 u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3229,Z6756,Z3229,Z3229⟩⟩,⟨⟨Z268,(R (R Z4950 u26 26) u90 90),Z7627,Z268⟩,⟨(R u121 Z1276 121),Z5436,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2282,Z6114,Z2282,Z2282⟩,⟨Z3506,Z6856,Z3506,Z3506⟩⟩,⟨⟨(R Z491 u90 90),(R Z5089 u84 84),(R Z7814 u119 119),(R Z491 u90 90)⟩,⟨(R u126 Z1546 126),(R Z5573 u117 117),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u116 Z2589 116),(R Z6340 u80 80),(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3756,(R Z6997 u28 28),Z3756,Z3756⟩⟩,⟨⟨(R u7 Z722 7),Z5230,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1746,(R (R Z5753 u107 107) u109 109),Z1746,Z1746⟩,⟨(R u121 Z2949 121),(R (R Z6568 u28 28) u119 119),(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨(R Z4088 u107 107),Z7223,(R Z4088 u107 107),(R Z4088 u107 107)⟩⟩⟩,⟨⟨⟨Z35,(R Z4554 u107 107),Z7505,Z35⟩,⟨(R Z1073 u117 117),(R (R (R Z5374 u26 26) u90 90) u109 109),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u57 Z2086 57),Z5958,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3321,(R Z6785 u80 80),Z3321,Z3321⟩⟩,⟨⟨(R u71 Z318 71),Z4985,(R (R Z7690 u28 28) u88 88),(R u71 Z318 71)⟩,⟨Z1369,(R Z5475 u107 107),Z1369,Z1369⟩,⟨(R u126 Z2390 126),(R Z6176 u80 80),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3572,Z6887,Z3572,Z3572⟩⟩,⟨⟨(R u76 Z582 76),(R Z5132 u84 84),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1582,(R Z5618 u107 107),Z1582,Z1582⟩,⟨(R u116 Z2649 116),Z6404,(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3787,Z7061,Z3787,Z3787⟩⟩,⟨⟨Z782,Z5275,Z782,Z782⟩,⟨Z1788,Z5781,Z1788,Z1788⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6632,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,⟨(R Z4162 u84 84),Z7268,(R Z4162 u84 84),(R Z4162 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4646 u109 109),Z7542,(R u65 Z68 65)⟩,⟨(R (R Z1125 u88 88) u118 118),(R (R (R Z5392 u26 26) u90 90) u109 109),(R (R Z1125 u88 88) u118 118),(R (R Z1125 u88 88) u118 118)⟩,⟨Z2173,Z5998,Z2173,Z2173⟩,⟨Z3375,(R Z6808 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u7 Z335 7),(R Z5035 u109 109),(R Z7733 u28 28),(R u7 Z335 7)⟩,⟨Z1390,(R Z5505 u117 117),Z1390,Z1390⟩,⟨(R (R Z2448 u107 107) u109 109),(R Z6232 u119 119),(R (R Z2448 u107 107) u109 109),(R (R Z2448 u107 107) u109 109)⟩,⟨Z3619,Z6919,Z3619,Z3619⟩⟩,⟨⟨Z625,(R (R Z5164 u84 84) u107 107),Z625,Z625⟩,⟨Z1606,(R Z5649 u117 117),Z1606,Z1606⟩,⟨Z2735,(R Z6448 u119 119),Z2735,Z2735⟩,⟨Z3854,(R Z7130 u28 28),Z3854,Z3854⟩⟩,⟨⟨(R u65 Z856 65),Z5302,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u104 Z1845 104),(R Z5805 u107 107),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u121 Z3045 121),(R Z6708 u119 119),(R u121 Z3045 121),(R u121 Z3045 121)⟩,⟨Z4250,Z7326,Z4250,Z4250⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4921 u26 26) u90 90),(R Z7589 u28 28),(R Z163 u12 12)⟩,⟨(R u71 Z1169 71),(R (R (R Z5413 u26 26) u90 90) u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2212,Z6046,Z2212,Z2212⟩,⟨Z3430,(R Z6832 u88 88),Z3430,Z3430⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z5069 u84 84) u117 117),(R (R Z7765 u28 28) u119 119),(R u65 Z422 65)⟩,⟨Z1475,Z5530,Z1475,Z1475⟩,⟨(R u57 Z2509 57),(R Z6298 u80 80),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3708,Z6955,Z3708,Z3708⟩⟩,⟨⟨Z695,(R (R Z5195 u26 26) u90 90),Z695,Z695⟩,⟨(R u1 Z1678 1),(R Z5679 u107 107),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2843,(R Z6508 u88 88),Z2843,Z2843⟩,⟨Z3880,(R Z7189 u80 80),Z3880,Z3880⟩⟩,⟨⟨Z922,(R (R Z5325 u26 26) u90 90),Z922,Z922⟩,⟨Z1885,(R Z5830 u109 109),Z1885,Z1885⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6732,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩,⟨(R (R Z4288 u26 26) u90 90),(R Z7404 u80 80),(R (R Z4288 u26 26) u90 90),(R (R Z4288 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4408 u117 117),(R Z7470 u80 80),(R u65 Z22 65)⟩,⟨Z1023,(R (R Z5350 u26 26) u90 90),Z1023,Z1023⟩,⟨(R u71 Z2016 71),(R Z5871 u117 117),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z3233 u64 64),(R Z6764 u80 80),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z295 u102 102),Z4956,(R Z7639 u88 88),(R Z295 u102 102)⟩,⟨(R Z1282 u90 90),Z5442,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u76 Z2287 76),(R Z6128 u88 88),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3515,(R Z6862 u119 119),Z3515,Z3515⟩⟩,⟨⟨(R Z515 u12 12),(R Z5103 u84 84),Z7827,(R Z515 u12 12)⟩,⟨Z1555,Z5588,Z1555,Z1555⟩,⟨Z2613,(R Z6358 u88 88),Z2613,Z2613⟩,⟨Z3760,Z7009,Z3760,Z3760⟩⟩,⟨⟨(R u71 Z745 71),Z5240,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1760 u102 102),(R Z5759 u107 107),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u121 Z2954 121),Z6586,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨Z4116,(R Z7241 u88 88),Z4116,Z4116⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4590 u107 107) u109 109),(R Z7515 u88 88),(R u1 Z39 1)⟩,⟨Z1077,(R (R (R Z5378 u26 26) u90 90) u117 117),Z1077,Z1077⟩,⟨(R u121 Z2117 121),Z5968,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3333,(R (R Z6792 u80 80) u119 119),Z3333,Z3333⟩⟩,⟨⟨(R u71 Z322 71),Z4990,(R Z7697 u88 88),(R u71 Z322 71)⟩,⟨Z1374,(R (R Z5484 u109 109) u117 117),Z1374,Z1374⟩,⟨Z2402,Z6188,Z2402,Z2402⟩,⟨Z3591,(R Z6891 u28 28),Z3591,Z3591⟩⟩,⟨⟨(R u76 Z592 76),(R (R Z5148 u84 84) u107 107),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1589,(R Z5626 u109 109),Z1589,Z1589⟩,⟨(R u120 (R u116 Z2697 116) 120),(R Z6412 u28 28),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,⟨Z3805,(R (R Z7072 u28 28) u80 80),Z3805,Z3805⟩⟩,⟨⟨(R u1 Z817 1),(R Z5283 u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1815 u107 107),(R (R Z5789 u107 107) u109 109),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6650 u119 119),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,⟨(R (R Z4176 u84 84) u117 117),Z7287,(R (R Z4176 u84 84) u117 117),(R (R Z4176 u84 84) u117 117)⟩⟩⟩,⟨⟨⟨Z87,(R Z4716 u117 117),(R Z7551 u119 119),Z87⟩,⟨Z1129,(R (R Z5397 u26 26) u90 90),Z1129,Z1129⟩,⟨Z2185,Z6008,Z2185,Z2185⟩,⟨Z3384,Z6812,Z3384,Z3384⟩⟩,⟨⟨(R u7 Z340 7),Z5042,(R (R Z7740 u28 28) u119 119),(R u7 Z340 7)⟩,⟨(R u76 Z1426 76),(R Z5512 u107 107),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R Z2452 u107 107),Z6248,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3647,Z6923,Z3647,Z3647⟩⟩,⟨⟨(R Z649 u109 109),(R (R Z5170 u84 84) u109 109),(R Z649 u109 109),(R Z649 u109 109)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5665,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2744,Z6460,Z2744,Z2744⟩,⟨Z3861,Z7145,Z3861,Z3861⟩⟩,⟨⟨(R Z885 u26 26),(R Z5309 u117 117),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u116 Z1852 116),(R (R Z5812 u107 107) u117 117),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u121 Z3057 121),(R Z6716 u80 80),(R u121 Z3057 121),(R u121 Z3057 121)⟩,⟨(R (R Z4258 u26 26) u90 90),(R Z7349 u88 88),(R (R Z4258 u26 26) u90 90),(R (R Z4258 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨Z194,Z4931,(R Z7594 u28 28),Z194⟩,⟨Z1193,Z5419,Z1193,Z1193⟩,⟨Z2245,(R Z6060 u88 88),Z2245,Z2245⟩,⟨Z3446,(R Z6839 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z5075 u26 26) u84 84) u90 90),(R Z7775 u119 119),(R u65 Z430 65)⟩,⟨Z1485,Z5550,Z1485,Z1485⟩,⟨(R u57 Z2522 57),(R (R Z6308 u80 80) u88 88),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3715,Z6964,Z3715,Z3715⟩⟩,⟨⟨(R Z701 u80 80),(R (R (R Z5200 u26 26) u90 90) u109 109),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨(R u65 Z1695 65),(R Z5686 u109 109),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2851,(R Z6522 u88 88),Z2851,Z2851⟩,⟨Z3884,(R Z7195 u80 80),Z3884,Z3884⟩⟩,⟨⟨Z940,(R (R Z5330 u26 26) u90 90),Z940,Z940⟩,⟨(R (R (R Z1922 u102 102) u109 109) u117 117),(R Z5837 u109 109),(R (R (R Z1922 u102 102) u109 109) u117 117),(R (R (R Z1922 u102 102) u109 109) u117 117)⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z6737 u88 88),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩,⟨(R (R Z4295 u26 26) u90 90),(R Z7415 u80 80),(R (R Z4295 u26 26) u90 90),(R (R Z4295 u26 26) u90 90)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4308 u26 26) u90 90),(R (R Z7437 u80 80) u88 88),(R u1 Z7 1)⟩,⟨(R Z966 u84 84),(R (R (R Z5336 u26 26) u90 90) u117 117),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R (R u38 Z1950 38) u40 40) u46 46),Z5845,(R (R (R u38 Z1950 38) u40 40) u46 46),(R (R (R u38 Z1950 38) u40 40) u46 46)⟩,⟨(R u126 Z3199 126),(R Z6747 u119 119),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4940 u26 26) u90 90),Z7608,(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1206 u56 56),Z5425,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2254,Z6086,Z2254,Z2254⟩,⟨Z3473,(R Z6845 u28 28),Z3473,Z3473⟩⟩,⟨⟨(R Z462 u12 12),(R (R (R Z5081 u26 26) u84 84) u90 90),Z7783,(R Z462 u12 12)⟩,⟨Z1498,(R (R Z5562 u109 109) u117 117),Z1498,Z1498⟩,⟨(R Z2556 u117 117),(R Z6320 u80 80),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3729,Z6978,Z3729,Z3729⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z5206 u26 26) u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1704 65),Z5693,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2941 57),(R Z6538 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z3918,(R Z7205 u28 28),Z3918,Z3918⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4454 u117 117),Z7489,(R u65 Z28 65)⟩,⟨Z1046,(R (R Z5356 u26 26) u90 90),Z1046,Z1046⟩,⟨(R u120 (R u104 Z2064 104) 120),Z5906,(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,⟨(R (R Z3259 u119 119) u128 128),Z6775,(R (R Z3259 u119 119) u128 128),(R (R Z3259 u119 119) u128 128)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4971 u109 109),Z7656,(R u7 Z304 7)⟩,⟨Z1359,(R Z5465 u109 109),Z1359,Z1359⟩,⟨Z2310,Z6142,Z2310,Z2310⟩,⟨Z3525,Z6870,Z3525,Z3525⟩⟩,⟨⟨Z531,(R (R Z5111 u84 84) u117 117),Z531,Z531⟩,⟨Z1565,Z5597,Z1565,Z1565⟩,⟨(R Z2634 u52 52),Z6368,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3776,Z7045,Z3776,Z3776⟩⟩,⟨⟨(R Z754 u80 80),(R Z5254 u117 117),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1765,(R Z5766 u109 109),Z1765,Z1765⟩,⟨(R u121 Z2959 121),Z6606,(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨(R Z4124 u84 84),(R Z7250 u28 28),(R Z4124 u84 84),(R Z4124 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4604 u107 107),(R Z7525 u28 28),(R u1 Z44 1)⟩,⟨Z1088,(R (R (R Z5384 u26 26) u90 90) u107 107),Z1088,Z1088⟩,⟨(R Z2157 u46 46),Z5980,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3352,Z6798,Z3352,Z3352⟩⟩,⟨⟨(R u71 Z328 71),Z5016,(R Z7709 u88 88),(R u71 Z328 71)⟩,⟨Z1379,Z5493,Z1379,Z1379⟩,⟨Z2415,Z6204,Z2415,Z2415⟩,⟨Z3610,Z6897,Z3610,Z3610⟩⟩,⟨⟨(R (R u76 Z598 76) u80 80),(R Z5155 u84 84),(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨Z1598,Z5637,Z1598,Z1598⟩,⟨(R u120 (R u116 Z2709 116) 120),Z6424,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,⟨Z3825,(R Z7085 u28 28),Z3825,Z3825⟩⟩,⟨⟨(R u65 Z843 65),(R Z5290 u109 109),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1822,(R (R Z5795 u107 107) u109 109),Z1822,Z1822⟩,⟨(R u57 Z3022 57),Z6664,(R u57 Z3022 57),(R u57 Z3022 57)⟩,⟨Z4200,(R Z7299 u80 80),Z4200,Z4200⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4908 u84 84),Z7571,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1141 7),(R (R Z5403 u26 26) u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2196,(R Z6026 u119 119),Z2196,Z2196⟩,⟨Z3413,Z6821,Z3413,Z3413⟩⟩,⟨⟨Z387,(R Z5059 u84 84),(R (R Z7747 u28 28) u119 119),Z387⟩,⟨Z1447,(R Z5517 u117 117),Z1447,Z1447⟩,⟨(R (R Z2477 u46 46) u64 64),Z6268,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3658,(R Z6933 u80 80),Z3658,Z3658⟩⟩,⟨⟨Z654,(R Z5178 u84 84),Z654,Z654⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),Z5671,(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,⟨(R u62 Z2790 62),(R Z6490 u119 119),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3873,Z7167,Z3873,Z3873⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5317 u26 26) u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u116 Z1860 116),(R (R Z5819 u109 109) u117 117),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z6721 u28 28),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩,⟨(R (R Z4274 u26 26) u90 90),Z7370,(R (R Z4274 u26 26) u90 90),(R (R Z4274 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4336 u107 107),(R (R Z7446 u28 28) u80 80),(R u1 Z15 1)⟩,⟨Z971,(R (R Z5342 u26 26) u90 90),Z971,Z971⟩,⟨(R u7 Z1993 7),Z5852,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R u126 (R Z3210 u118 118) 126) u128 128),Z6751,(R (R u126 (R Z3210 u118 118) 126) u128 128),(R (R u126 (R Z3210 u118 118) 126) u128 128)⟩⟩,⟨⟨Z247,(R (R Z4946 u26 26) u90 90),Z7615,Z247⟩,⟨(R u57 Z1250 57),Z5433,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2267 u12 12),Z6104,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3501,Z6850,Z3501,Z3501⟩⟩,⟨⟨(R u76 Z477 76),(R (R (R Z5086 u26 26) u84 84) u90 90),Z7800,(R u76 Z477 76)⟩,⟨(R u126 Z1536 126),(R Z5568 u117 117),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R Z2584 u52 52),(R Z6334 u80 80),(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3738,(R Z6988 u88 88),Z3738,Z3738⟩⟩,⟨⟨(R u7 Z716 7),Z5223,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u38 Z1724 38),Z5700,(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨(R u57 Z2946 57),(R Z6554 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R (R Z4060 u26 26) u90 90),(R Z7217 u28 28),(R (R Z4060 u26 26) u90 90),(R (R Z4060 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4473,Z7497,(R u65 Z32 65)⟩,⟨Z1054,(R (R Z5361 u26 26) u90 90),Z1054,Z1054⟩,⟨(R u120 (R u104 Z2076 104) 120),Z5942,(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,⟨Z3318,(R (R Z6782 u80 80) u88 88),Z3318,Z3318⟩⟩,⟨⟨(R u7 Z315 7),Z4981,Z7669,(R u7 Z315 7)⟩,⟨(R Z1365 u28 28),Z5472,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2319 u46 46),Z6160,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3547,Z6884,Z3547,Z3547⟩⟩,⟨⟨(R u76 Z576 76),(R Z5126 u84 84),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1579,Z5615,Z1579,Z1579⟩,⟨(R u116 Z2643 116),Z6386,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3783,(R Z7058 u28 28),Z3783,Z3783⟩⟩,⟨⟨(R Z779 u12 12),Z5271,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1773,Z5774,Z1773,Z1773⟩,⟨(R u121 Z2963 121),Z6620,(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨(R Z4136 u84 84),Z7261,(R Z4136 u84 84),(R Z4136 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4624 u109 109),Z7531,(R u65 Z65 65)⟩,⟨Z1108,(R (R (R Z5389 u26 26) u90 90) u107 107),Z1108,Z1108⟩,⟨Z2164,(R Z5990 u28 28),Z2164,Z2164⟩,⟨Z3359,Z6803,Z3359,Z3359⟩⟩,⟨⟨(R u71 Z332 71),(R Z5027 u107 107),(R (R Z7717 u88 88) u119 119),(R u71 Z332 71)⟩,⟨Z1387,(R Z5499 u117 117),Z1387,Z1387⟩,⟨Z2427,Z6220,Z2427,Z2427⟩,⟨Z3615,Z6909,Z3615,Z3615⟩⟩,⟨⟨Z620,(R (R Z5159 u84 84) u107 107),Z620,Z620⟩,⟨Z1603,(R Z5643 u117 117),Z1603,Z1603⟩,⟨Z2729,Z6438,Z2729,Z2729⟩,⟨Z3837,(R Z7120 u88 88),Z3837,Z3837⟩⟩,⟨⟨(R u65 Z851 65),Z5298,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1842 u52 52),(R Z5801 u107 107),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u57 Z3032 57),(R Z6698 u119 119),(R u57 Z3032 57),(R u57 Z3032 57)⟩,⟨(R Z4240 u117 117),(R Z7309 u88 88),(R Z4240 u117 117),(R Z4240 u117 117)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4915 u84 84),(R Z7581 u88 88),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1148 7),(R (R (R Z5408 u26 26) u90 90) u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2206,Z6036,Z2206,Z2206⟩,⟨Z3425,(R (R Z6829 u28 28) u88 88),Z3425,Z3425⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z5065 u84 84) u109 109),(R (R Z7753 u28 28) u119 119),(R u65 Z415 65)⟩,⟨Z1464,(R Z5524 u109 109),Z1464,Z1464⟩,⟨(R u104 Z2485 104),(R Z6292 u119 119),(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3675,(R Z6939 u80 80),Z3675,Z3675⟩⟩,⟨⟨Z684,(R Z5192 u84 84),Z684,Z684⟩,⟨(R u1 Z1666 1),(R Z5675 u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2838,(R Z6500 u88 88),Z2838,Z2838⟩,⟨Z3877,Z7184,Z3877,Z3877⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5321 u26 26) u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u116 Z1864 116),(R Z5826 u109 109),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u116 Z3117 116),Z6727,(R u116 Z3117 116),(R u116 Z3117 116)⟩,⟨(R (R (R Z4282 u26 26) u90 90) u109 109),(R Z7398 u80 80),(R (R (R Z4282 u26 26) u90 90) u109 109),(R (R (R Z4282 u26 26) u90 90) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4392 u109 109),(R Z7464 u80 80),(R u65 Z19 65)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R Z5346 u26 26) u90 90),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u104 (R u71 Z2007 71) 104),Z5862,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨Z3230,Z6757,Z3230,Z3230⟩⟩,⟨⟨Z287,(R (R Z4951 u26 26) u90 90),(R Z7629 u119 119),Z287⟩,⟨(R u121 Z1277 121),Z5437,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u76 Z2283 76),Z6116,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3509,Z6857,Z3509,Z3509⟩⟩,⟨⟨Z493,(R Z5097 u84 84),Z7819,Z493⟩,⟨(R Z1547 u90 90),Z5576,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u116 Z2590 116),(R (R Z6348 u80 80) u119 119),(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3757,(R (R Z7000 u28 28) u119 119),Z3757,Z3757⟩⟩,⟨⟨(R u7 Z723 7),(R Z5231 u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1752,(R Z5754 u107 107),Z1752,Z1752⟩,⟨(R u121 Z2950 121),Z6572,(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨(R Z4092 u109 109),Z7224,(R Z4092 u109 109),(R Z4092 u109 109)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4562,Z7508,(R u1 Z36 1)⟩,⟨(R Z1074 u117 117),(R (R Z5375 u26 26) u90 90),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u57 Z2089 57),Z5960,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3322,(R Z6786 u80 80),Z3322,Z3322⟩⟩,⟨⟨(R u71 Z319 71),Z4986,(R (R Z7691 u28 28) u88 88),(R u71 Z319 71)⟩,⟨Z1370,(R Z5476 u107 107),Z1370,Z1370⟩,⟨(R u126 Z2393 126),Z6178,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3574,Z6888,Z3574,Z3574⟩⟩,⟨⟨(R u76 Z586 76),(R Z5133 u84 84),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1583,(R (R Z5621 u107 107) u117 117),Z1583,Z1583⟩,⟨(R Z2665 u119 119),(R Z6406 u88 88),(R Z2665 u119 119),(R Z2665 u119 119)⟩,⟨Z3789,Z7064,Z3789,Z3789⟩⟩,⟨⟨(R Z783 u12 12),(R (R Z5277 u107 107) u109 109),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1791,Z5782,Z1791,Z1791⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6638,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,⟨(R Z4170 u84 84),Z7269,(R Z4170 u84 84),(R Z4170 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4660 u117 117),Z7546,(R u65 Z69 65)⟩,⟨(R (R Z1126 u88 88) u118 118),(R (R (R (R Z5393 u26 26) u90 90) u109 109) u117 117),(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨Z2177,Z6000,Z2177,Z2177⟩,⟨Z3376,Z6809,Z3376,Z3376⟩⟩,⟨⟨(R u7 Z336 7),Z5037,(R Z7734 u28 28),(R u7 Z336 7)⟩,⟨Z1391,Z5508,Z1391,Z1391⟩,⟨(R (R Z2449 u107 107) u109 109),(R Z6236 u80 80),(R (R Z2449 u107 107) u109 109),(R (R Z2449 u107 107) u109 109)⟩,⟨Z3620,Z6920,Z3620,Z3620⟩⟩,⟨⟨Z631,(R (R Z5165 u84 84) u109 109),Z631,Z631⟩,⟨Z1614,Z5652,Z1614,Z1614⟩,⟨Z2738,(R Z6450 u88 88),Z2738,Z2738⟩,⟨Z3858,(R Z7134 u28 28),Z3858,Z3858⟩⟩,⟨⟨Z859,Z5305,Z859,Z859⟩,⟨(R u104 Z1849 104),(R Z5806 u107 107),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u121 Z3046 121),Z6713,(R u121 Z3046 121),(R u121 Z3046 121)⟩,⟨Z4252,Z7328,Z4252,Z4252⟩⟩⟩,⟨⟨⟨Z164,Z4927,(R Z7590 u28 28),Z164⟩,⟨(R u71 Z1172 71),(R (R (R Z5414 u26 26) u90 90) u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2242,Z6048,Z2242,Z2242⟩,⟨Z3441,(R Z6833 u88 88),Z3441,Z3441⟩⟩,⟨⟨(R u65 Z424 65),(R Z5071 u84 84),(R (R Z7767 u28 28) u119 119),(R u65 Z424 65)⟩,⟨Z1476,Z5531,Z1476,Z1476⟩,⟨(R u57 Z2512 57),(R Z6300 u80 80),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3710,(R Z6961 u28 28),Z3710,Z3710⟩⟩,⟨⟨Z696,(R (R Z5196 u26 26) u90 90),Z696,Z696⟩,⟨(R u65 Z1689 65),(R Z5681 u109 109),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2848 u56 56),(R Z6512 u88 88),(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z3881,(R (R Z7191 u80 80) u88 88),Z3881,Z3881⟩⟩,⟨⟨Z926,(R (R Z5326 u26 26) u90 90),Z926,Z926⟩,⟨Z1897,(R Z5831 u109 109),Z1897,Z1897⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6733 u80 80),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩,⟨(R (R Z4291 u26 26) u90 90),(R Z7408 u80 80),(R (R Z4291 u26 26) u90 90),(R (R Z4291 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4416,(R Z7471 u80 80),(R u65 Z23 65)⟩,⟨Z1032,(R (R Z5351 u26 26) u90 90),Z1032,Z1032⟩,⟨(R u71 Z2018 71),Z5874,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z3234 u64 64),(R Z6769 u28 28),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z296 u102 102),Z4959,(R Z7643 u28 28),(R Z296 u102 102)⟩,⟨Z1341,Z5448,Z1341,Z1341⟩,⟨(R u76 Z2288 76),(R Z6130 u28 28),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3517,Z6863,Z3517,Z3517⟩⟩,⟨⟨(R Z518 u12 12),(R Z5105 u84 84),(R Z7829 u119 119),(R Z518 u12 12)⟩,⟨Z1557,(R Z5589 u107 107),Z1557,Z1557⟩,⟨Z2625,(R Z6360 u88 88),Z2625,Z2625⟩,⟨Z3762,Z7012,Z3762,Z3762⟩⟩,⟨⟨(R u71 Z746 71),Z5242,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1761 u102 102),(R Z5760 u107 107),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u121 Z2955 121),Z6588,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨Z4120,(R Z7244 u88 88),Z4120,Z4120⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4594 u107 107),(R Z7518 u88 88),(R u1 Z40 1)⟩,⟨Z1079,(R (R Z5380 u26 26) u90 90),Z1079,Z1079⟩,⟨(R u121 Z2119 121),(R Z5970 u80 80),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3335,Z6793,Z3335,Z3335⟩⟩,⟨⟨(R u71 Z324 71),Z4992,(R Z7698 u88 88),(R u71 Z324 71)⟩,⟨Z1375,(R Z5486 u109 109),Z1375,Z1375⟩,⟨Z2404,(R Z6192 u88 88),Z2404,Z2404⟩,⟨Z3594,Z6892,Z3594,Z3594⟩⟩,⟨⟨(R (R u76 Z593 76) u80 80),(R Z5150 u84 84),(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨Z1592,(R (R Z5628 u109 109) u117 117),Z1592,Z1592⟩,⟨(R u120 (R u116 Z2698 116) 120),Z6416,(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,⟨Z3806,(R Z7073 u80 80),Z3806,Z3806⟩⟩,⟨⟨(R u1 Z823 1),(R Z5284 u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1816 u107 107),(R (R Z5790 u107 107) u109 109),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z3018,(R Z6652 u119 119),Z3018,Z3018⟩,⟨(R Z4182 u84 84),(R Z7293 u80 80),(R Z4182 u84 84),(R Z4182 u84 84)⟩⟩⟩,⟨⟨⟨Z88,(R Z4720 u117 117),Z7561,Z88⟩,⟨(R u7 Z1132 7),(R (R Z5398 u26 26) u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2186,Z6014,Z2186,Z2186⟩,⟨Z3385,Z6814,Z3385,Z3385⟩⟩,⟨⟨(R u7 Z342 7),(R Z5043 u117 117),(R Z7741 u28 28),(R u7 Z342 7)⟩,⟨Z1427,(R Z5513 u109 109),Z1427,Z1427⟩,⟨(R (R Z2453 u107 107) u109 109),(R Z6252 u88 88),(R (R Z2453 u107 107) u109 109),(R (R Z2453 u107 107) u109 109)⟩,⟨Z3649,Z6924,Z3649,Z3649⟩⟩,⟨⟨(R Z650 u109 109),(R (R Z5171 u84 84) u109 109),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨Z1633,Z5666,Z1633,Z1633⟩,⟨(R u62 Z2777 62),Z6464,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3862,Z7148,Z3862,Z3862⟩⟩,⟨⟨Z887,Z5312,Z887,Z887⟩,⟨(R u116 Z1854 116),(R (R Z5813 u107 107) u117 117),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u121 Z3059 121),Z6717,(R u121 Z3059 121),(R u121 Z3059 121)⟩,⟨(R (R Z4260 u26 26) u90 90),(R Z7354 u28 28),(R (R Z4260 u26 26) u90 90),(R (R Z4260 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4933 u117 117),(R (R Z7596 u28 28) u119 119),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1194,Z5421,Z1194,Z1194⟩,⟨Z2247,(R Z6062 u28 28),Z2247,Z2247⟩,⟨Z3469,(R Z6840 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z5076 u26 26) u84 84) u90 90),Z7776,(R u65 Z431 65)⟩,⟨Z1487,(R Z5552 u107 107),Z1487,Z1487⟩,⟨(R u121 Z2535 121),(R (R Z6310 u28 28) u80 80),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3716,Z6967,Z3716,Z3716⟩⟩,⟨⟨(R Z702 u80 80),(R (R Z5201 u26 26) u90 90),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R u65 Z1698 65),Z5687,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2933 57),(R Z6524 u88 88),(R u57 Z2933 57),(R u57 Z2933 57)⟩,⟨Z3885,(R Z7198 u80 80),Z3885,Z3885⟩⟩,⟨⟨Z942,(R (R (R Z5331 u26 26) u90 90) u107 107),Z942,Z942⟩,⟨(R (R Z1923 u109 109) u117 117),Z5838,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6740,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩,⟨(R (R (R Z4298 u26 26) u90 90) u117 117),(R Z7416 u80 80),(R (R (R Z4298 u26 26) u90 90) u117 117),(R (R (R Z4298 u26 26) u90 90) u117 117)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33324 ok33324)
