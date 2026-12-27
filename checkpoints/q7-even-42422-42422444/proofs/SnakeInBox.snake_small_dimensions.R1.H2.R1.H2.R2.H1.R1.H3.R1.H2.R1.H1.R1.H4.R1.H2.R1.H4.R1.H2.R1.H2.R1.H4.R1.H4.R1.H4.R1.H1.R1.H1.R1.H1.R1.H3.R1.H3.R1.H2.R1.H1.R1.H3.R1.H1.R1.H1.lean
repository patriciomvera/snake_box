import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s29116 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16643981364) (lf 57349) (lf 57349)) (node (lf 125355399856260) (lf 1117004866230616140) (lf 125355399856260) (lf 125355399856260)) (node (lf 119311307530437) (lf 16845832262) (lf 119311307530437) (lf 119311307530437)) (lf 3293463)) (node (node (lf 106507) (lf 131956697071716) (lf 106507) (lf 106507)) (node (lf 131954281685136) (lf 1130514566271811592) (lf 131954281685136) (lf 131954281685136)) (node (lf 14832804045) (lf 972852292208476168) (lf 14832804045) (lf 14832804045)) (lf 3309929)) (node (node (lf 10182981046450943836164) (lf 1008922871206674484) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 106115624206496) (lf 137999715434518) (lf 106115624206496) (lf 106115624206496)) (node (lf 8121016421) (lf 855768595756695574) (lf 8121016421) (lf 8121016421)) (lf 117656804573236)) (node (node (lf 990879889489035404) (lf 112157300195386) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 58829979607107) (lf 1130534359092019232) (lf 58829979607107) (lf 58829979607107)) (lf 8523800679) (lf 774704901304713244))) (node (node (node (lf 1597573) (lf 868410) (lf 1597573) (lf 1597573)) (node (lf 1400875) (lf 1008923972731666518) (lf 1400875) (lf 1400875)) (node (lf 122610110882003) (lf 134703328313412) (lf 122610110882003) (lf 122610110882003)) (lf 3309863)) (node (node (lf 6346382602072256233604) (lf 1116987273641361452) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1107989974220161190) (lf 1130493675819008012) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 123160269373654) (lf 7453223270889304653832) (lf 123160269373654) (lf 123160269373654)) (lf 3424633)) (node (node (lf 14563942549) (lf 918834384642457654) (lf 14563942549) (lf 14563942549)) (node (lf 55531042054213) (lf 134704670638102) (lf 55531042054213) (lf 55531042054213)) (node (lf 1957999) (lf 882790194058133530) (lf 1957999) (lf 1957999)) (lf 7114014727)) (node (node (lf 14966579355) (lf 1117015860944044090) (lf 14966579355) (lf 14966579355)) (node (lf 112713566560397) (lf 1103500666968145956) (lf 112713566560397) (lf 112713566560397)) (lf 1121531563521802424) (lf 900805692213379100))) (node (node (node (lf 4630585349) (lf 126457259802696) (lf 4630585349) (lf 4630585349)) (node (lf 97318390292645) (lf 1035953265735155812) (lf 97318390292645) (lf 97318390292645)) (node (lf 66526963769429) (lf 1103500669518282826) (lf 66526963769429) (lf 66526963769429)) (lf 3277119)) (node (node (lf 1302673) (lf 864785694911365164) (lf 1302673) (lf 1302673)) (node (lf 434221) (lf 1103503963892465676) (lf 434221) (lf 434221)) (node (lf 15101272225) (lf 882806691161735176) (lf 15101272225) (lf 15101272225)) (lf 963856091224653852)) (node (node (lf 50029725442067) (lf 8486457137089800208438) (lf 50029725442067) (lf 50029725442067)) (node (lf 8412634141899923931268) (lf 138001058578458) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1966319) (lf 8191327237512327004198) (lf 1966319) (lf 1966319)) (lf 963886877550231636)) (node (node (lf 10805813393) (lf 900825487046672448) (lf 10805813393) (lf 10805813393)) (node (lf 16174915785) (lf 1103500667102363686) (lf 16174915785) (lf 16174915785)) (lf 3219847) (lf 8265096193911231774748))) (node (node (node (lf 73735) (lf 123159664394326) (lf 73735) (lf 73735)) (node (lf 7449468971) (lf 1130493675550572552) (lf 7449468971) (lf 7449468971)) (node (lf 1794139) (lf 630578719320277000) (lf 1794139) (lf 1794139)) (lf 3424597)) (node (node (lf 11879456905) (lf 918839882200645684) (lf 11879456905) (lf 11879456905)) (node (lf 105565935550622) (lf 1103486372243030036) (lf 105565935550622) (lf 105565935550622)) (node (lf 1099008066820014244) (lf 76970511745036) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 13422878792)) (node (node (lf 1286173) (lf 900825483422728250) (lf 1286173) (lf 1286173)) (node (lf 40136939708425) (lf 1103475377931894816) (lf 40136939708425) (lf 40136939708425)) (node (lf 2023603) (lf 972888582535184458) (lf 2023603) (lf 2023603)) (lf 119856096591962)) (node (node (lf 15235063971) (lf 8855473088855513284672) (lf 15235063971) (lf 15235063971)) (node (lf 5839151123) (lf 1130522265135022122) (lf 5839151123) (lf 5839151123)) (lf 3244301) (lf 126455380754476)))) (node (node (node (node (lf 548869) (lf 119858981978166) (lf 548869) (lf 548869)) (node (lf 30239724199971) (lf 9150548947436481200212) (lf 30239724199971) (lf 30239724199971)) (node (lf 9003002018649834406084) (lf 134705074077790) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3244315)) (node (node (lf 1155211) (lf 131956831289446) (lf 1155211) (lf 1155211)) (node (lf 12282388627) (lf 1130525561388253192) (lf 12282388627) (lf 12282388627)) (node (lf 1826911) (lf 6125039683181291503624) (lf 1826911) (lf 1826911)) (lf 3211631)) (node (node (lf 10537312389) (lf 981902372551442484) (lf 10537312389) (lf 10537312389)) (node (lf 5033730115) (lf 138000118136854) (lf 5033730115) (lf 5033730115)) (node (lf 7584129097) (lf 999890383049900054) (lf 7584129097) (lf 7584129097)) (lf 864791188308672523)) (node (node (lf 4228128799) (lf 116556688949306) (lf 4228128799) (lf 4228128799)) (node (lf 112163810721930) (lf 1130496975964553252) (lf 112163810721930) (lf 112163810721930)) (lf 7986798647) (lf 8043555121041219354652))) (node (node (node (lf 1597575) (lf 109964048269376) (lf 1597575) (lf 1597575)) (node (lf 90067113590792198824411146) (lf 1035945570495938646) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1108007568621101266) (lf 1130522266879852612) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 3244331)) (node (node (lf 139271) (lf 900814488306401324) (lf 139271) (lf 139271)) (node (lf 136352328261814) (lf 1130496974353940492) (lf 136352328261814) (lf 136352328261814)) (node (lf 122610177982622) (lf 747672309632122888) (lf 122610177982622) (lf 122610177982622)) (lf 3219847)) (node (node (lf 12416458889) (lf 1035927976698921014) (lf 12416458889) (lf 12416458889)) (node (lf 125907571876035) (lf 134706147213334) (lf 125907571876035) (lf 125907571876035)) (node (lf 62129856929839) (lf 792721500045443104) (lf 62129856929839) (lf 62129856929839)) (lf 900825487650652224)) (node (node (lf 53330676293661) (lf 126450951569466) (lf 53330676293661) (lf 53330676293661)) (node (lf 14832738445) (lf 1130534359360454692) (lf 14832738445) (lf 14832738445)) (lf 2056413) (lf 981870486714007580))) (node (node (node (lf 4630683653) (lf 13422805064) (lf 4630683653) (lf 4630683653)) (node (lf 130304007577741) (lf 136347898544234) (lf 130304007577741) (lf 130304007577741)) (node (lf 136904298930391) (lf 1103512764146368586) (lf 136904298930391) (lf 136904298930391)) (lf 3211591)) (node (node (lf 1187857) (lf 1035927976698888244) (lf 1187857) (lf 1187857)) (node (lf 35738356244535) (lf 134700106694676) (lf 35738356244535) (lf 35738356244535)) (node (lf 15504023779) (lf 999900281473581064) (lf 15504023779) (lf 15504023779)) (lf 1026906486007955484)) (node (node (lf 85231410240267290920763402) (lf 963870384271835190) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 47833655337027) (lf 1130511268944838682) (lf 47833655337027) (lf 47833655337027)) (node (lf 16175194289) (lf 972874282441424944) (lf 16175194289) (lf 16175194289)) (lf 1117009264881107028)) (node (node (lf 123705863938193) (lf 8265096213702441074752) (lf 123705863938193) (lf 123705863938193)) (node (lf 16174915729) (lf 1130534359494672422) (lf 16174915729) (lf 16174915729)) (lf 3293443) (lf 1035913683316555804))) (node (node (node (lf 1122439) (lf 136353804124246) (lf 1122439) (lf 1122439)) (node (lf 1450033) (lf 1130496974085505032) (lf 1450033) (lf 1450033)) (node (lf 122610245001371) (lf 666607513118081032) (lf 122610245001371) (lf 122610245001371)) (lf 3424599)) (node (node (lf 1450129) (lf 1008911876090232884) (lf 1450129) (lf 1450129)) (node (lf 12819284126) (lf 1103492969312894996) (lf 12819284126) (lf 12819284126)) (node (lf 6912794663) (lf 855785093665898508) (lf 6912794663) (lf 6912794663)) (lf 14630871130)) (node (node (lf 15944730714125) (lf 981890277923356730) (lf 15944730714125) (lf 15944730714125)) (node (lf 5973286981) (lf 138001058627616) (lf 5973286981) (lf 5973286981)) (node (lf 1859795) (lf 972881979022819390) (lf 1859795) (lf 1859795)) (lf 1035953267681312868)) (node (node (lf 12013887651) (lf 1080969472141819968) (lf 12013887651) (lf 12013887651)) (node (lf 14295916691) (lf 138001058758704) (lf 14295916691) (lf 14295916691)) (lf 3211535) (lf 475188)))) (node (node (node (node (lf 286739) (lf 13422362682) (lf 286739) (lf 286739)) (node (lf 10847144912193109417990) (lf 8486529211176512684116) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 9003002018649834291348) (lf 1103489673596534846) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3211553)) (node (node (lf 1155085) (lf 1032298) (lf 1155085) (lf 1155085)) (node (lf 11437512784544503578662) (lf 1130484879725854732) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 69825364451415) (lf 7231844327605877866504) (lf 69825364451415) (lf 69825364451415)) (lf 3309935)) (node (node (lf 954848892909928580) (lf 1008926169741606964) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 15235326147) (lf 134702925594646) (lf 15235326147) (lf 15235326147)) (node (lf 61030076604459) (lf 122058139484182) (lf 61030076604459) (lf 61030076604459)) (lf 1008906381149601846)) (node (node (lf 6375596059) (lf 117654858416186) (lf 6375596059) (lf 6375596059)) (node (lf 1679437) (lf 1103486373316771876) (lf 1679437) (lf 1679437)) (lf 16577781975) (lf 864776894657495068))) (node (node (node (lf 1335443) (lf 125357211287616) (lf 1335443) (lf 1335443)) (node (lf 11544125578) (lf 1035947769519194202) (lf 11544125578) (lf 11544125578)) (node (lf 1777753) (lf 1130534361507938372) (lf 1777753) (lf 1777753)) (lf 3178801)) (node (node (lf 253963) (lf 1008900880973905964) (lf 253963) (lf 253963)) (node (lf 34638576050203) (lf 1103486371706159116) (lf 34638576050203) (lf 34638576050203)) (node (lf 1585320401457315872) (lf 765686708141637640) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3408255)) (node (node (lf 101165808386184) (lf 7822284278442500816950) (lf 101165808386184) (lf 101165808386184)) (node (lf 125908377215173) (lf 1103472078994309146) (lf 125908377215173) (lf 125908377215173)) (node (lf 69826438324327) (lf 909815090625691680) (lf 69826438324327) (lf 69826438324327)) (lf 918844284206678088)) (node (node (lf 87046201075363972919820304) (lf 131948912394298) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 8707854107422429315212) (lf 134702523793446) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 137455329968348) (lf 85770363158556))) (node (node (node (lf 13221568645) (lf 117661971955796) (lf 13221568645) (lf 13221568645)) (node (lf 1062944631225090188) (lf 1130484879457419272) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 15101272277) (lf 1130534362850115672) (lf 15101272277) (lf 15101272277)) (lf 3342663)) (node (node (lf 2214731785) (lf 116553870164020) (lf 2214731785) (lf 2214731785)) (node (lf 69823350956087) (lf 1103469879568367636) (lf 69823350956087) (lf 69823350956087)) (node (lf 15504007331) (lf 7969876220142187741192) (lf 15504007331) (lf 15504007331)) (lf 11543830572)) (node (node (lf 87421711769747) (lf 8486511180285328752694) (lf 87421711769747) (lf 87421711769747)) (node (lf 98530627489893313900199942) (lf 1103500666297057306) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2023669) (lf 972881985465417790) (lf 2023669) (lf 2023669)) (lf 1035945568885194763)) (node (node (lf 8265006124671624773776) (lf 8265105220901695832128) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 16175079569) (lf 1130507971483648042) (lf 16175079569) (lf 16175079569)) (lf 3383707) (lf 11543199788))) (node (node (node (lf 9740205138888510980100) (lf 14630600794) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 91882494649641645491191824) (lf 138001058430984) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 9224371956382669815962) (lf 7231790284410349322248) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3318163)) (node (node (lf 1812127763) (lf 1080969471201902644) (lf 1812127763) (lf 1812127763)) (node (lf 35738356162593) (lf 1130525562193559572) (lf 35738356162593) (lf 35738356162593)) (node (lf 135805726941351) (lf 972854491232124940) (lf 135805726941351) (lf 135805726941351)) (lf 16107233392)) (node (node (lf 86322065875085) (lf 105560230330426) (lf 86322065875085) (lf 86322065875085)) (node (lf 14564270277) (lf 1130511269347491872) (lf 14564270277) (lf 14564270277)) (node (lf 2040053) (lf 972888576092618822) (lf 2040053) (lf 2040053)) (lf 126452293746699)) (node (node (lf 55528894341157) (lf 9150539933640156676168) (lf 55528894341157) (lf 55528894341157)) (node (lf 14698569923) (lf 1130514568956166192) (lf 14698569923) (lf 14698569923)) (lf 3326223) (lf 14227767348)))) (node (node (node (node (lf 1106053) (lf 14630469690) (lf 1106053) (lf 1106053)) (node (lf 126455045701766) (lf 981902374967394390) (lf 126455045701766) (lf 126455045701766)) (node (lf 48934106488855) (lf 1103500668712976446) (lf 48934106488855) (lf 48934106488855)) (lf 3162407)) (node (node (lf 81000834017453136398098442) (lf 900814488306352172) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 855785096552530086) (lf 1130488178260787212) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 123710025195735) (lf 8781370829800298774536) (lf 123710025195735) (lf 123710025195735)) (lf 3391859)) (node (node (lf 10256777044239291965446) (lf 123153758814260) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 42336097181763) (lf 16442245142) (lf 42336097181763) (lf 42336097181763)) (node (lf 16175177901) (lf 999917870841004054) (lf 16175177901) (lf 16175177901)) (lf 119855827861562)) (node (node (lf 10805829787) (lf 119853881704506) (lf 10805829787) (lf 10805829787)) (node (lf 15906480331) (lf 134701180829732) (lf 15906480331) (lf 15906480331)) (lf 206716307161176) (lf 1035913683047710748))) (node (node (node (lf 1089541) (lf 12885934144) (lf 1089541) (lf 1089541)) (node (lf 26941055131685) (lf 1117012562812010586) (lf 26941055131685) (lf 26941055131685)) (node (lf 53332287348809) (lf 134705073340486) (lf 53332287348809) (lf 53332287348809)) (lf 3309873)) (node (node (lf 647215) (lf 7527136367765052981292) (lf 647215) (lf 647215)) (node (lf 483357) (lf 137998105100300) (lf 483357) (lf 483357)) (node (lf 123710025179297) (lf 792708305905909768) (lf 123710025179297) (lf 123710025179297)) (lf 116557292929035)) (node (node (lf 118759605141640) (lf 864791192469504054) (lf 118759605141640) (lf 118759605141640)) (node (lf 125907840311429) (lf 1103475377529241626) (lf 125907840311429) (lf 125907840311429)) (node (lf 110620845065368920025317422) (lf 972878685722574886) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 1026930675263766600)) (node (node (lf 123705863954589) (lf 7822320312737077985344) (lf 123705863954589) (lf 123705863954589)) (node (lf 6375989319) (lf 134701315047462) (lf 6375989319) (lf 6375989319)) (lf 1720444884563509310) (lf 864776897476165660))) (node (node (node (lf 11074183301) (lf 14227947604) (lf 11074183301) (lf 11074183301)) (node (lf 4228259887) (lf 1130488177992351752) (lf 4228259887) (lf 4228259887)) (node (lf 15101272265) (lf 6124949611188743929864) (lf 15101272265) (lf 15101272265)) (lf 3391821)) (node (node (lf 10805715085) (lf 126450682773556) (lf 10805715085) (lf 10805715085)) (node (lf 96114251527134608856825886) (lf 1130494775867523092) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 125909316706469) (lf 972852292208869384) (lf 125909316706469) (lf 125909316706469)) (lf 1138740)) (node (node (lf 8043492070650799079562) (lf 9150620988537844842550) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 98531217821735768159698950) (lf 1103472079396962336) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 2007219) (lf 972885284000301124) (lf 2007219) (lf 2007219)) (lf 1035947770391609434)) (node (node (lf 2886000675) (lf 981890280339488832) (lf 2886000675) (lf 2886000675)) (node (lf 1728595) (lf 138000118366250) (lf 1728595) (lf 1728595)) (lf 3260681) (lf 117659287601196))) (node (node (node (lf 13490004101) (lf 136354475212896) (lf 13490004101) (lf 13490004101)) (node (lf 132503030833297) (lf 1130511267736879112) (lf 132503030833297) (lf 132503030833297)) (node (lf 14832853149) (lf 8191020976244990836744) (lf 14832853149) (lf 14832853149)) (lf 3440993)) (node (node (lf 945853788618653843) (lf 1008916274136809524) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 106115691323553) (lf 137999044263958) (lf 106115691323553) (lf 106115691323553)) (node (lf 135255434215590) (lf 7969876226739257507860) (lf 135255434215590) (lf 135255434215590)) (lf 981879282806915079)) (node (node (lf 720662262378037388) (lf 1080973869248479290) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1663051) (lf 1103500666699710496) (lf 1663051) (lf 1663051)) (lf 8523817079) (lf 109961632350236)) (node (node (lf 125905692565637) (lf 8265123239698251857992) (lf 125905692565637) (lf 125905692565637)) (node (lf 1531272257522516036) (lf 134702926594110) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3162391) (lf 15301640244))))) (node (node (node (node (node (lf 90117) (lf 1032244) (lf 90117) (lf 90117)) (node (lf 1026915284114751620) (lf 8043744303011894837332) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 121510599237829) (lf 134703731900490) (lf 121510599237829) (lf 121510599237829)) (lf 3326231)) (node (node (lf 221195) (lf 136354743648356) (lf 221195) (lf 221195)) (node (lf 3691421747) (lf 1103500665089097736) (lf 3691421747) (lf 3691421747)) (node (lf 14832803997) (lf 5903651732698609958920) (lf 14832803997) (lf 14832803997)) (lf 3342697)) (node (node (lf 10537312403) (lf 1035944469373550644) (lf 10537312403) (lf 10537312403)) (node (lf 106115221553312) (lf 134701314785302) (lf 106115221553312) (lf 106115221553312)) (node (lf 8121098343) (lf 855771894291628054) (lf 8121098343) (lf 8121098343)) (lf 123154362794036)) (node (node (lf 1302559) (lf 1117004865827602490) (lf 1302559) (lf 1302559)) (node (lf 99739700883462732043010058) (lf 1103473179177041956) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 8523800663) (lf 774704901707366428))) (node (node (node (lf 1138823) (lf 16107044922) (lf 1138823) (lf 1138823)) (node (lf 58827026571307) (lf 8486529212276024311894) (lf 58827026571307) (lf 58827026571307)) (node (lf 135804653084887) (lf 138001863196740) (lf 135804653084887) (lf 135804653084887)) (lf 3326247)) (node (node (lf 7526974222789667537028) (lf 94566456131628) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12953526455) (lf 1103473177566429196) (lf 12953526455) (lf 12953526455)) (node (lf 1008928926708973726) (lf 6494001586253917896712) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3449251)) (node (node (lf 12416360585) (lf 963870381587251254) (lf 12416360585) (lf 12416360585)) (node (lf 55531042086981) (lf 138003205521430) (lf 55531042086981) (lf 55531042086981)) (node (lf 62129856929895) (lf 738678304516898848) (lf 62129856929895) (lf 62129856929895)) (lf 9060565050)) (node (node (lf 14966841503) (lf 123153758814266) (lf 14966841503) (lf 14966841503)) (node (lf 14832738501) (lf 1103503965503078436) (lf 14832738501) (lf 14832738501)) (lf 136905573990584) (lf 918820090991296540))) (node (node (node (lf 1409392645) (lf 13422641224) (lf 1409392645) (lf 1409392645)) (node (lf 97318390292621) (lf 9150621013826612281444) (lf 97318390292621) (lf 97318390292621)) (node (lf 66526426865737) (lf 1130522267282505802) (lf 66526426865737) (lf 66526426865737)) (lf 3350935)) (node (node (lf 1302667) (lf 981879283881033772) (lf 1302667) (lf 1302667)) (node (lf 434205) (lf 1130525561656688652) (lf 434205) (lf 434205)) (node (lf 1013431976714764448) (lf 101164197134344) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 981870489734168604)) (node (node (lf 50031738724379) (lf 8043744286519220420662) (lf 50031738724379) (lf 50031738724379)) (node (lf 8412670170696942895236) (lf 1103486372645683226) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1958118) (lf 855785095679164458) (lf 1958118) (lf 1958118)) (lf 1008922873824018516)) (node (node (lf 12953329821) (lf 9150503900445091135552) (lf 12953329821) (lf 12953329821)) (node (lf 13758963857) (lf 1130522264866586662) (lf 13758963857) (lf 13758963857)) (lf 3227907) (lf 8265105201110486532124))) (node (node (node (lf 188423) (lf 125358687682646) (lf 188423) (lf 188423)) (node (lf 4228243495) (lf 1103473177297993736) (lf 4228243495) (lf 4228243495)) (node (lf 52232909840411) (lf 7453115184498247565320) (lf 52232909840411) (lf 52232909840411)) (lf 3473749)) (node (node (lf 1187977) (lf 954868679756480564) (lf 1187977) (lf 1187977)) (node (lf 12886466742) (lf 1130507970007253012) (lf 12886466742) (lf 12886466742)) (node (lf 1892455) (lf 693631313126834188) (lf 1892455) (lf 1892455)) (lf 14228185172)) (node (node (lf 18143888236565) (lf 918839882200645690) (lf 18143888236565) (lf 18143888236565)) (node (lf 5973286983) (lf 1130496975696117792) (lf 5973286983) (lf 5973286983)) (node (lf 2056419) (lf 999917876880851032) (lf 2056419) (lf 2056419)) (lf 1026943869403299936)) (node (node (lf 11476983971) (lf 1035933475868033088) (lf 11476983971) (lf 11476983971)) (node (lf 14430150867) (lf 1130525563669954602) (lf 14430150867) (lf 14430150867)) (lf 3260685) (lf 11543593004)))) (node (node (node (node (lf 548871) (lf 125356540198966) (lf 548871) (lf 548871)) (node (lf 10846928735012479320070) (lf 8265123246295321624660) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 9003002018649834406036) (lf 138003608961118) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3277083)) (node (node (lf 1269899) (lf 136354877866086) (lf 1269899) (lf 1269899)) (node (lf 3557072917) (lf 1103512759717183496) (lf 3557072917) (lf 3557072917)) (node (lf 53332690034775) (lf 6493974564656153624584) (lf 53332690034775) (lf 53332690034775)) (lf 3244399)) (node (node (lf 14295474325) (lf 1008923970718318644) (lf 14295474325) (lf 14295474325)) (node (lf 5033746499) (lf 138000520839190) (lf 5033746499) (lf 5033746499)) (node (lf 8121000009) (lf 104465953177622) (lf 8121000009) (lf 8121000009)) (lf 900819990092513334)) (node (node (lf 6375612447) (lf 981902372551442490) (lf 6375612447) (lf 6375612447)) (node (lf 119860459298954) (lf 1130500274499485732) (lf 119860459298954) (lf 119860459298954)) (lf 16712130791) (lf 8855211860285916020764))) (node (node (node (lf 1204363) (lf 117660629778496) (lf 1204363) (lf 1204363)) (node (lf 90068884478223274941366282) (lf 117656200757334) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 135254427492562) (lf 1103503967650562116) (lf 135254427492562) (lf 135254427492562)) (lf 3260715)) (node (node (lf 253969) (lf 954857684640153644) (lf 253969) (lf 253969)) (node (lf 4228341803) (lf 1130500272888872972) (lf 4228341803) (lf 4228341803)) (node (lf 1843297) (lf 7453232278088559411208) (lf 1843297) (lf 1843297)) (lf 3416479)) (node (node (lf 14563942537) (lf 100062672142390) (lf 14563942537) (lf 14563942537)) (node (lf 125907840311491) (lf 138004682096662) (lf 125907840311491) (lf 125907840311491)) (node (lf 69826572574823) (lf 101165807747104) (lf 69826572574823) (lf 69826572574823)) (lf 963875882433953856)) (node (node (lf 53330676293649) (lf 1080990361923141690) (lf 53330676293649) (lf 53330676293649)) (node (lf 15906480269) (lf 1103475378334548006) (lf 15906480269) (lf 15906480269)) (lf 2007277) (lf 1008892084880883740))) (node (node (node (lf 9463472261) (lf 116561923440716) (lf 9463472261) (lf 9463472261)) (node (lf 130303739076749) (lf 1103458883646619656) (lf 130303739076749) (lf 130303739076749)) (node (lf 15101272279) (lf 1130534361910591562) (lf 15101272279) (lf 15101272279)) (lf 3227975)) (node (node (lf 1140957193) (lf 105557411708980) (lf 1140957193) (lf 1140957193)) (node (lf 35738356244527) (lf 137998641578004) (lf 35738356244527) (lf 35738356244527)) (node (lf 15369789635) (lf 7969849198544423469064) (lf 15369789635) (lf 15369789635)) (lf 1035913685262712860)) (node (node (lf 85232590831888008332066826) (lf 8265123229802647207990) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 47834058006599) (lf 134700509741082) (lf 47834058006599) (lf 47834058006599)) (node (lf 16175177905) (lf 882809992917844030) (lf 16175177905) (lf 16175177905)) (lf 981902375571374166)) (node (node (lf 123708011454621) (lf 9150539929242110165056) (lf 123708011454621) (lf 123708011454621)) (node (lf 16175079625) (lf 1130500274902138922) (lf 16175079625) (lf 16175079625)) (lf 3318163) (lf 85770363551772))) (node (node (node (lf 1368199) (lf 14362329174) (lf 1368199) (lf 1368199)) (node (lf 62126769446957) (lf 1103478674856214536) (lf 62126769446957) (lf 62126769446957)) (node (lf 9224371956933029675210) (lf 5903624711100845686792) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3359067)) (node (node (lf 1204243) (lf 1026926274868150324) (lf 1204243) (lf 1204243)) (node (lf 1581121) (lf 1130514567077117972) (lf 1581121) (lf 1581121)) (node (lf 61029808365639) (lf 101164465569804) (lf 61029808365639) (lf 61029808365639)) (lf 15033491552)) (node (node (lf 18143888187405) (lf 1008911876090232890) (lf 18143888187405) (lf 18143888187405)) (node (lf 48933166948361) (lf 1103486373048336416) (lf 48933166948361) (lf 48933166948361)) (node (lf 1859763) (lf 999903577189695550) (lf 1859763) (lf 1859763)) (lf 126452897759334)) (node (node (lf 15235113123) (lf 1116998269160849472) (lf 15235113123) (lf 15235113123)) (node (lf 14698602707) (lf 1130507971886301232) (lf 14698602707) (lf 14698602707)) (lf 3244303) (lf 12885426228)))) (node (node (node (node (lf 548883) (lf 13690830906) (lf 548883) (lf 548883)) (node (lf 88859811120685952352403462) (lf 116556689129556) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1761367) (lf 1130511271360757822) (lf 1761367) (lf 1761367)) (lf 3244321)) (node (node (lf 80999653353768227677749252) (lf 136355548954736) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 101717107957927) (lf 134699569823756) (lf 101717107957927) (lf 101717107957927)) (node (lf 69825364451359) (lf 720650711867850760) (lf 69825364451359) (lf 69825364451359)) (lf 3342703)) (node (node (lf 47832446984211) (lf 119855223881780) (lf 47832446984211) (lf 47832446984211)) (node (lf 15235375299) (lf 138001460477974) (lf 15235375299) (lf 15235375299)) (node (lf 1630363545429098538) (lf 107756837699606) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 1035927978913873974)) (node (node (lf 4228112407) (lf 117656200593466) (lf 4228112407) (lf 4228112407)) (node (lf 42336231399437) (lf 1130507971080994852) (lf 42336231399437) (lf 42336231399437)) (lf 16577781943) (lf 954848888547082268))) (node (node (node (lf 1597587) (lf 126456722931776) (lf 1597587) (lf 1597587)) (node (lf 94569476931722) (lf 1080983764853407834) (lf 94569476931722) (lf 94569476931722)) (node (lf 53332287348821) (lf 138002265882694) (lf 53332287348821) (lf 53332287348821)) (lf 3211569)) (node (node (lf 385035) (lf 1035922479140782124) (lf 385035) (lf 385035)) (node (lf 532539) (lf 1130507969470382092) (lf 532539) (lf 532539)) (node (lf 193520556769312) (lf 7453250292487068925960) (lf 193520556769312) (lf 193520556769312)) (lf 3441023)) (node (node (lf 118757994430600) (lf 8043645207327418089526) (lf 118757994430600) (lf 118757994430600)) (node (lf 117111478853765) (lf 1130493676758532122) (lf 117111478853765) (lf 117111478853765)) (node (lf 61030076833871) (lf 855785095276511268) (lf 61030076833871) (lf 61030076833871)) (lf 954873081225707592)) (node (node (lf 10625756967207516225552) (lf 136347495776314) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 5302214727) (lf 138001058676774) (lf 5302214727) (lf 5302214727)) (lf 69826438225983) (lf 7379562406379015110684))) (node (node (node (lf 10000375941) (lf 123159530176596) (lf 10000375941) (lf 10000375941)) (node (lf 1062946280693858444) (lf 134699301388296) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14564368585) (lf 1130534363252768862) (lf 14564368585) (lf 14564368585)) (lf 3162443)) (node (node (lf 3288473609) (lf 117653516009524) (lf 3288473609) (lf 3288473609)) (node (lf 34638576148527) (lf 1130491477332590612) (lf 34638576148527) (lf 34638576148527)) (node (lf 1876069) (lf 8191237149027105013768) (lf 1876069) (lf 1876069)) (lf 11543085067)) (node (node (lf 120407194837147) (lf 8486529194683838267446) (lf 120407194837147) (lf 120407194837147)) (node (lf 98531217785703672605851654) (lf 1130522264061280282) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2056437) (lf 999903583229689918) (lf 2056437) (lf 2056437)) (lf 1117010364392734806)) (node (node (lf 1335331) (lf 981890278997311552) (lf 1335331) (lf 1335331)) (node (lf 123158994157712) (lf 1103489672254357546) (lf 123158994157712) (lf 123158994157712)) (lf 3178761) (lf 105564659515436))) (node (node (node (lf 9740205138888510980100) (lf 14630764634) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11216124835161333678096) (lf 1103486371437723656) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 15101305051) (lf 666607516339306504) (lf 15101305051) (lf 15101305051)) (lf 3342687)) (node (node (lf 10403094675) (lf 1116998268757737524) (lf 10403094675) (lf 10403094675)) (node (lf 4362477601) (lf 1103512760522489876) (lf 4362477601) (lf 4362477601)) (node (lf 135255904018658) (lf 101165002440724) (lf 135255904018658) (lf 135255904018658)) (lf 16644104312)) (node (node (lf 88521223348365) (lf 1080969471201902650) (lf 88521223348365) (lf 88521223348365)) (node (lf 13490495625) (lf 134700912394272) (lf 13490495625) (lf 13490495625)) (node (lf 2007269) (lf 999917870841004102) (lf 2007269) (lf 2007269)) (lf 94568469331996)) (node (node (lf 10773132750418740527108) (lf 8265105225299742343240) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 14698569875) (lf 1130522265537675312) (lf 14698569875) (lf 14698569875)) (lf 3178773) (lf 14362001460)))) (node (node (node (node (lf 1138821) (lf 15033172026) (lf 1138821) (lf 1138821)) (node (lf 1035927981061849222) (lf 8412724221582542372950) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 52232641372183) (lf 1130522266477199422) (lf 52232641372183) (lf 52232641372183)) (lf 3211559)) (node (node (lf 95118293082253) (lf 981879282806980652) (lf 95118293082253) (lf 95118293082253)) (node (lf 1107989974287311026) (lf 1103469879031496716) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 123710025195679) (lf 6272631650169745866760) (lf 123710025195679) (lf 123710025195679)) (lf 3252619)) (node (node (lf 84023517546408279781031942) (lf 125352782102580) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 46734143692867) (lf 16844898326) (lf 46734143692867) (lf 46734143692867)) (node (lf 15906676941) (lf 7010483408616565243930) (lf 15906676941) (lf 15906676941)) (lf 119856096297018)) (node (node (lf 12819112095) (lf 1117012562409111610) (lf 12819112095) (lf 12819112095)) (node (lf 13758980237) (lf 137999715713060) (lf 13758980237) (lf 13758980237)) (lf 136905775325369) (lf 85770363109404))) (node (node (node (lf 872488965) (lf 116561655005256) (lf 872488965) (lf 872488965)) (node (lf 26941055131661) (lf 8486529217773582450784) (lf 26941055131661) (lf 26941055131661)) (node (lf 66526963769431) (lf 138003608223814) (lf 66526963769431) (lf 66526963769431)) (lf 3359031)) (node (node (lf 81605370723245044590002182) (lf 7822284272944942678060) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 532533) (lf 1103492968776024076) (lf 532533) (lf 532533)) (node (lf 15101321377) (lf 7453277314084833198088) (lf 15101321377) (lf 15101321377)) (lf 10470088732)) (node (node (lf 972878685320413320) (lf 7896107283534492270646) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 125908377182341) (lf 1130496975293464602) (lf 125908377182341) (lf 125908377182341)) (node (lf 110621361578709332567638062) (lf 882796791127900198) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 109960223506504)) (node (node (lf 12953329823) (lf 8265042170506912530496) (lf 12953329823) (lf 12953329823)) (node (lf 7449731143) (lf 137999849930790) (lf 7449731143) (lf 7449731143)) (lf 3162371) (lf 864776898818342940))) (node (node (node (lf 13221666949) (lf 136353669906516) (lf 13221666949) (lf 13221666949)) (node (lf 7449485359) (lf 1103469878763061256) (lf 7449485359) (lf 7449485359)) (node (lf 16711950553) (lf 6493884492663606050824) (lf 16711950553) (lf 16711950553)) (lf 3457357)) (node (node (lf 11879456909) (lf 131948912001076) (lf 11879456909) (lf 11879456909)) (node (lf 96114251527134608588390430) (lf 1103475377126588436) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1099008066820260036) (lf 999873890375745544) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 12214919222)) (node (node (lf 981871590655615114) (lf 1035927978309894198) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 1646665) (lf 1130493677161185312) (lf 1646665) (lf 1646665)) (node (lf 2056439) (lf 999906881764573252) (lf 2056439) (lf 2056439)) (lf 119853881704455)) (node (node (lf 11208532131) (lf 9150593972437638709312) (lf 11208532131) (lf 11208532131)) (node (lf 5839167571) (lf 1103492970789290026) (lf 5839167571) (lf 5839167571)) (lf 3293449) (lf 119858310889516))) (node (node (node (lf 13490069641) (lf 15033417824) (lf 13490069641) (lf 13490069641)) (node (lf 132504104607889) (lf 134699301781512) (lf 132504104607889) (lf 132504104607889)) (node (lf 15101305045) (lf 101164196741128) (lf 15101305045) (lf 15101305045)) (lf 3490145)) (node (node (lf 1220629) (lf 1026930672914726964) (lf 1220629) (lf 1220629)) (node (lf 106115288670369) (lf 134700912082966) (lf 106115288670369) (lf 106115288670369)) (node (lf 135255904018598) (lf 972858889278636052) (lf 135255904018598) (lf 135255904018598)) (lf 94567328989228)) (node (node (lf 990879889489084564) (lf 1117002666804314170) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 50032947060803) (lf 1130522264463933472) (lf 50032947060803) (lf 50032947060803)) (lf 8121147495) (lf 125354795368476)) (node (node (lf 94569074278532) (lf 9150593976835685220424) (lf 94569074278532) (lf 94569074278532)) (node (lf 1531272257522515988) (lf 138001461477438) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3211543) (lf 15435874356))))) (node (node (node (node (node (lf 155653) (lf 12214288438) (lf 155653) (lf 155653)) (node (lf 125355869642884) (lf 8265105231896812109908) (lf 125355869642884) (lf 125355869642884)) (node (lf 119311307415701) (lf 138002266783818) (lf 119311307415701) (lf 119311307415701)) (lf 3162395)) (node (node (lf 352267) (lf 15301853284) (lf 352267) (lf 352267)) (node (lf 3959873587) (lf 1130522262853320712) (lf 3959873587) (lf 3959873587)) (node (lf 14832738461) (lf 693629114103578632) (lf 14832738461) (lf 14832738461)) (lf 3391851)) (node (node (lf 14295408787) (lf 1117009263874179124) (lf 14295408787) (lf 14295408787)) (node (lf 1597507) (lf 137999849668630) (lf 1597507) (lf 1597507)) (node (lf 8121016393) (lf 87965628104726) (lf 8121016393) (lf 8121016393)) (lf 126452897726516)) (node (node (lf 2214846491) (lf 1035944469373550650) (lf 2214846491) (lf 2214846491)) (node (lf 99740291233317385788735498) (lf 1130494776941264932) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 8523800631) (lf 7084324429206577840156))) (node (node (node (lf 1204359) (lf 16643981370) (lf 1204359) (lf 1204359)) (node (lf 58827831877675) (lf 9150611998930776129622) (lf 58827831877675) (lf 58827831877675)) (node (lf 1108007568621101266) (lf 1130514570298343492) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 3162411)) (node (node (lf 7527046280383705464964) (lf 8486322023603420708908) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16711622839) (lf 1130494775330652172) (lf 16711622839) (lf 16711622839)) (node (lf 123160269373598) (lf 828753600028393480) (lf 123160269373598) (lf 123160269373598)) (lf 3506553)) (node (node (lf 14563844233) (lf 981884780365168694) (lf 14563844233) (lf 14563844233)) (node (lf 97926681079912863791333380) (lf 134705073340438) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 69826572574827) (lf 747685503771656224) (lf 69826572574827) (lf 69826572574827)) (lf 9060728890)) (node (node (lf 999903581619609754) (lf 1035953265466703930) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 15906480325) (lf 1130525563267301412) (lf 15906480325) (lf 15906480325)) (lf 2056411) (lf 954848888547131420))) (node (node (node (lf 2483134469) (lf 131954818023496) (lf 2483134469) (lf 2483134469)) (node (lf 95119232770189) (lf 1080990361923174502) (lf 95119232770189) (lf 95119232770189)) (node (lf 66526963769417) (lf 1103503968053215306) (lf 66526963769417) (lf 66526963769417)) (lf 3195205)) (node (node (lf 1302663) (lf 100059450884148) (lf 1302663) (lf 1302663)) (node (lf 368669) (lf 1103512759985618956) (lf 368669) (lf 368669)) (node (lf 7181475939) (lf 909828288926007304) (lf 7181475939) (lf 7181475939)) (lf 981870490002604060)) (node (node (lf 50031738740763) (lf 8265105215404137693238) (lf 50031738740763) (lf 50031738740763)) (node (lf 8412670172895966150788) (lf 1130507970409906202) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1974385) (lf 855785096081817648) (lf 1974385) (lf 1974385)) (lf 1026937272333533268)) (node (node (lf 15100813469) (lf 918839885556187200) (lf 15100813469) (lf 15100813469)) (node (lf 16175079629) (lf 1130525563401519142) (lf 16175079629) (lf 16175079629)) (lf 3252619) (lf 8265123215508996046876))) (node (node (node (lf 319495) (lf 126458199326806) (lf 319495) (lf 319495)) (node (lf 7449468967) (lf 1130494775062216712) (lf 7449468967) (lf 7449468967)) (node (lf 1558297154224275530) (lf 7969624018563054534664) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3490133)) (node (node (lf 11879587985) (lf 963875879145439284) (lf 11879587985) (lf 11879587985)) (node (lf 12886466718) (lf 1103489670777962516) (lf 12886466718) (lf 12886466718)) (node (lf 7449927751) (lf 720652910891106316) (lf 7449927751) (lf 7449927751)) (lf 14362402902)) (node (node (lf 18143888236557) (lf 954868679756480570) (lf 18143888236557) (lf 18143888236557)) (node (lf 48933166964745) (lf 1130500274231050272) (lf 48933166964745) (lf 48933166964745)) (node (lf 2056403) (lf 1071975470918910040) (lf 2056403) (lf 2056403)) (lf 1035951068658057312)) (node (node (lf 12013854883) (lf 1080969471202246720) (lf 12013854883) (lf 12013854883)) (node (lf 14698586323) (lf 1103512761998884906) (lf 14698586323) (lf 14698586323)) (lf 3293453) (lf 136350985551916)))) (node (node (node (node (lf 286731) (lf 12214845494) (lf 286731) (lf 286731)) (node (lf 10847144907794593103878) (lf 9150593983432754987092) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 9002984002601856041108) (lf 134706147819630) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3293467)) (node (node (lf 1400971) (lf 15436071014) (lf 1400971) (lf 1400971)) (node (lf 1499191) (lf 1130534357481406472) (lf 1499191) (lf 1499191)) (node (lf 69825498701915) (lf 828750301493461000) (lf 69825498701915) (lf 69825498701915)) (lf 3260783)) (node (node (lf 14295408773) (lf 1035945568885194804) (lf 14295408773) (lf 14295408773)) (node (lf 13624713411) (lf 16443179030) (lf 13624713411) (lf 13624713411)) (node (lf 8121098313) (lf 12348604438) (lf 8121098313) (lf 8121098313)) (lf 954863185621057590)) (node (node (lf 2080595991) (lf 1008923970718318650) (lf 2080595991) (lf 2080595991)) (node (lf 981896882577490058) (lf 134702523777060) (lf 981896882577490058) (lf 981896882577490058)) (lf 16712130775) (lf 819740897712701468))) (node (node (node (lf 1335435) (lf 119859653066816) (lf 1335435) (lf 1335435)) (node (lf 90068884532267570048622602) (lf 1035947768177016922) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 135254830153943) (lf 1130525565414785092) (lf 135254830153943) (lf 135254830153943)) (lf 3309867)) (node (node (lf 385041) (lf 963864884029112364) (lf 385041) (lf 385041)) (node (lf 4228341787) (lf 134702523580428) (lf 4228341787) (lf 4228341787)) (node (lf 53332690018337) (lf 7969741112153366380552) (lf 53332690018337) (lf 53332690018337)) (lf 3359103)) (node (node (lf 14564139169) (lf 100064014319670) (lf 14564139169) (lf 14564139169)) (node (lf 125908377182403) (lf 1103469879971020826) (lf 125908377182403) (lf 125908377182403)) (node (lf 62129856897103) (lf 972878685319921696) (lf 62129856897103) (lf 62129856897103)) (lf 1035933476472012864)) (node (node (lf 10625612834976808796176) (lf 1117019159478976570) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 121509793800333) (lf 1130496976098770982) (lf 121509793800333) (lf 121509793800333)) (lf 2007261) (lf 1035913683047759900))) (node (node (node (lf 10000343173) (lf 126457528238156) (lf 10000343173) (lf 10000343173)) (node (lf 1062946280693907620) (lf 1130480481410842632) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14564384969) (lf 1130525566756962392) (lf 14564384969) (lf 14564384969)) (lf 3260743)) (node (node (lf 2214731789) (lf 109955995090996) (lf 2214731789) (lf 2214731789)) (node (lf 69823350956091) (lf 1103466581033435156) (lf 69823350956091) (lf 69823350956091)) (node (lf 15369789603) (lf 882780298453483528) (lf 15369789603) (lf 15369789603)) (lf 1116978478555529244)) (node (node (lf 85232590957989897477251082) (lf 8486484158687564480566) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 56630151028807) (lf 137999044624410) (lf 56630151028807) (lf 56630151028807)) (node (lf 132507124990128) (lf 104465953243198) (lf 132507124990128) (lf 132507124990128)) (lf 1008923973335646294)) (node (node (lf 15100813457) (lf 954868682575216704) (lf 15100813457) (lf 15100813457)) (node (lf 15101141137) (lf 134702523826218) (lf 15101141137) (lf 15101141137)) (lf 3350935) (lf 11543150636))) (node (node (node (lf 1122313) (lf 125358956118106) (lf 1122313) (lf 1122313)) (node (lf 11215908654132681342992) (lf 1130500272620437512) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 9224371956933029675162) (lf 6124985639985762959368) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3391835)) (node (node (lf 1543675923) (lf 1035933474257109044) (lf 1543675923) (lf 1543675923)) (node (lf 4362592305) (lf 1103500665894404116) (lf 4362592305) (lf 4362592305)) (node (lf 61029808136231) (lf 972878683977744396) (lf 61029808136231) (lf 61029808136231)) (lf 15301927012)) (node (node (lf 88521223397525) (lf 1026926274868150330) (lf 88521223397525) (lf 88521223397525)) (node (lf 4899512329) (lf 1130507970812559392) (lf 4899512329) (lf 4899512329)) (node (lf 1728691) (lf 8191327250706466537534) (lf 1728691) (lf 1728691)) (lf 1117019160485757030)) (node (node (lf 8338730055520019054755) (lf 7896161336625625464904) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14430134467) (lf 1130511270421233712) (lf 14430134467) (lf 14430134467)) (lf 3260687) (lf 13422362676)))) (node (node (node (node (lf 548899) (lf 14227767354) (lf 548899) (lf 548899)) (node (lf 127005875298467) (lf 1117009264277127252) (lf 127005875298467) (lf 127005875298467)) (node (lf 52232775721031) (lf 138001460543550) (lf 52232775721031) (lf 52232775721031)) (lf 3277089)) (node (node (lf 81000833945388945089052676) (lf 94561892728876) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 105015777091751) (lf 137998104707084) (lf 105015777091751) (lf 105015777091751)) (node (lf 105784551419033653416149022) (lf 7453205256490795139080) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3482023)) (node (node (lf 10256632915856606773254) (lf 1035951066443415604) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1017928978064244931) (lf 134703328296982) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 16175177957) (lf 118753161953302) (lf 16175177957) (lf 16175177957)) (lf 105557411708939)) (node (node (lf 6375596055) (lf 1008926169741606970) (lf 6375596055) (lf 6375596055)) (node (lf 182524098199620) (lf 1103489671851704356) (lf 182524098199620) (lf 182524098199620)) (lf 16577650871) (lf 963856087936040988))) (node (node (node (lf 1597603) (lf 12885770304) (lf 1597603) (lf 1597603)) (node (lf 11476942986) (lf 119855224012890) (lf 11476942986) (lf 11476942986)) (node (lf 48934106603593) (lf 134704670638150) (lf 48934106603593) (lf 48934106603593)) (lf 3244337)) (node (node (lf 647179) (lf 94566456180780) (lf 647179) (lf 647179)) (node (lf 483381) (lf 1103489670241091596) (lf 483381) (lf 483381)) (node (lf 15101321437) (lf 828759097586614280) (lf 15101321437) (lf 15101321437)) (lf 3506559)) (node (node (lf 118759605141652) (lf 8486367065097252634678) (lf 118759605141652) (lf 118759605141652)) (node (lf 125907571875973) (lf 1103473178505953306) (lf 125907571875973) (lf 125907571875973)) (node (lf 69826438324303) (lf 972878685588357156) (lf 69826438324303) (lf 69826438324303)) (lf 963880280480464968)) (node (node (lf 10805829789) (lf 8456585274) (lf 10805829789) (lf 10805829789)) (node (lf 6375989323) (lf 1130507971215212582) (lf 6375989323) (lf 6375989323)) (lf 1720444884563640414) (lf 7822284264148849655836))) (node (node (node (lf 11074117765) (lf 125358553464916) (lf 11074117765) (lf 11074117765)) (node (lf 3288719403) (lf 137997836271624) (lf 3288719403) (lf 3288719403)) (node (lf 16711885013) (lf 5682227753418909384712) (lf 16711885013) (lf 16711885013)) (lf 3195211)) (node (node (lf 3288604689) (lf 123151745237044) (lf 3288604689) (lf 3288604689)) (node (lf 69823216705591) (lf 1103472078591655956) (lf 69823216705591) (lf 69823216705591)) (node (lf 6778560549) (lf 8781532959386884407304) (lf 6778560549) (lf 6778560549)) (lf 11543863340)) (node (node (lf 120407060603027) (lf 1035927976967716918) (lf 120407060603027) (lf 120407060603027)) (node (lf 98531217821732469624815622) (lf 1130525562596212762) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 2007267) (lf 1071961177267748926) (lf 2007267) (lf 2007267)) (lf 117656804900950)) (node (node (lf 2617548835) (lf 8855419045659984740416) (lf 2617548835) (lf 2617548835)) (node (lf 131955087179920) (lf 1130511270018580522) (lf 131955087179920) (lf 131955087179920)) (lf 3211529) (lf 109962706092076))) (node (node (node (lf 1188989884648439812) (lf 125359358771296) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 106114751766673) (lf 1130507969201946632) (lf 106114751766673) (lf 106114751766673)) (node (lf 14832853205) (lf 7453151213295266594824) (lf 14832853205) (lf 14832853205)) (lf 3375457)) (node (node (lf 12013707411) (lf 105561572507700) (lf 12013707411) (lf 12013707411)) (node (lf 106115691389105) (lf 1130534358286712852) (lf 106115691389105) (lf 106115691389105)) (node (lf 1108016365720846502) (lf 972878684514615316) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 94567328596012)) (node (node (lf 121506840682637) (lf 105561572507706) (lf 121506840682637) (lf 121506840682637)) (node (lf 14564270217) (lf 137999447277600) (lf 14564270217) (lf 14564270217)) (lf 2007253) (lf 10469408796)) (node (node (lf 10773348923200854310916) (lf 8486466154184659615816) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1744981) (lf 1130525564072607792) (lf 1744981) (lf 1744981)) (lf 3195157) (lf 14630469684)))) (node (node (node (node (lf 1204357) (lf 15301640250) (lf 1204357) (lf 1204357)) (node (lf 126456052375686) (lf 1008923971389489238) (lf 126456052375686) (lf 126456052375686)) (node (lf 103367511432038939215151174) (lf 1130525565012131902) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3227943)) (node (node (lf 95118293049477) (lf 1008900880973856812) (lf 95118293049477) (lf 95118293049477)) (node (lf 1107986675685277862) (lf 1130491476795719692) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 123710025162911) (lf 828752500516749320) (lf 123710025162911) (lf 123710025162911)) (lf 3375481)) (node (node (lf 10805747849) (lf 126452293746740) (lf 10805747849) (lf 10805747849)) (node (lf 46734412161093) (lf 134703730999318) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906676909) (lf 720660607472500762) (lf 15906676909) (lf 15906676909)) (lf 126452897726522)) (node (node (lf 14966595743) (lf 119855223881786) (lf 14966595743) (lf 14966595743)) (node (lf 121509793849541) (lf 1103492970386636836) (lf 121509793849541) (lf 121509793849541)) (lf 136905708437720) (lf 8486322014807327686684))) (node (node (node (lf 1409359877) (lf 117661166649416) (lf 1409359877) (lf 1409359877)) (node (lf 24741897609229) (lf 1080987063388291168) (lf 24741897609229) (lf 24741897609229)) (node (lf 66526426882121) (lf 134706147213382) (lf 66526426882121) (lf 66526426882121)) (lf 3162431)) (node (node (lf 1187979) (lf 864785693569187884) (lf 1187979) (lf 1187979)) (node (lf 532525) (lf 1130514566540247052) (lf 532525) (lf 532525)) (node (lf 15101305049) (lf 7969786148149640167432) (lf 15101305049) (lf 15101305049)) (lf 819740903148535836)) (node (node (lf 1269787) (lf 8265042165009354391606) (lf 1269787) (lf 1269787)) (node (lf 8412670172896167502018) (lf 1130500273828397082) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 110621361578709332299202606) (lf 972868784883286054) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 954875280248963148)) (node (node (lf 15100813471) (lf 8412616123096857378880) (lf 15100813471) (lf 15100813471)) (node (lf 7449862223) (lf 1103492970520854566) (lf 7449862223) (lf 7449862223)) (lf 3187075) (lf 8043681221830785957916))) (node (node (node (lf 13221798021) (lf 14228111444) (lf 13221798021) (lf 13221798021)) (node (lf 3154468903) (lf 1130491476527284232) (lf 3154468903) (lf 3154468903)) (node (lf 16711885001) (lf 828739306377019400) (lf 16711885001) (lf 16711885001)) (lf 3375445)) (node (node (lf 1187981) (lf 8456192052) (lf 1187981) (lf 1187981)) (node (lf 96114251522628260181950494) (lf 1130496974890811412) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1099008066820260004) (lf 7969903241739952013320) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 1105978)) (node (node (lf 981870491076804746) (lf 1080963973644107830) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 48933166964805) (lf 1103473178908606496) (lf 48933166964805) (lf 48933166964805)) (node (lf 2023651) (lf 118759604551750) (lf 2023651) (lf 2023651)) (lf 119856096428122)) (node (node (lf 11476967587) (lf 1008911878103760960) (lf 11476967587) (lf 11476967587)) (node (lf 6107603027) (lf 1130514568553513002) (lf 6107603027) (lf 6107603027)) (lf 3178765) (lf 123156845821996))) (node (node (node (lf 900799099506311300) (lf 126459138850916) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 105564995944592) (lf 137997836664840) (lf 105564995944592) (lf 105564995944592)) (node (lf 15101305037) (lf 882780298318888968) (lf 15101305037) (lf 15101305037)) (lf 3514795)) (node (node (lf 46732801187861) (lf 1117002666804314164) (lf 46732801187861) (lf 46732801187861)) (node (lf 106115624272048) (lf 137999446966294) (lf 106115624272048) (lf 106115624272048)) (node (lf 1108016365720846502) (lf 999880487445512212) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 100064618266676)) (node (node (lf 990879889489084556) (lf 109959619084346) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 58829979623499) (lf 1103503965234642976) (lf 58829979623499) (lf 58829979623499)) (lf 8121147479) (lf 126454307012636)) (node (node (lf 125355869642914) (lf 1117002667207360584) (lf 125355869642914) (lf 125355869642914)) (node (lf 1531270608053633044) (lf 134703329247300) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3227927) (lf 868404))))) (node (node (node (node (node (lf 286725) (lf 105565330604086) (lf 286725) (lf 286725)) (node (lf 1368103) (lf 8486466160781729382484) (lf 1368103) (lf 1368103)) (node (lf 121510330671253) (lf 134704671424600) (lf 121510330671253) (lf 121510330671253)) (lf 3195163)) (node (node (lf 614411) (lf 15435907174) (lf 614411) (lf 614411)) (node (lf 12282388643) (lf 1103503963624030216) (lf 12282388643) (lf 12282388643)) (node (lf 8265136760400524181660) (lf 7969687068957837836296) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3162479)) (node (node (lf 117108525670547) (lf 116556688949300) (lf 117108525670547) (lf 117108525670547)) (node (lf 4765294659) (lf 134701583253526) (lf 4765294659) (lf 4765294659)) (node (lf 8121098341) (lf 91264163037206) (lf 8121098341) (lf 8121098341)) (lf 136348502523956)) (node (node (lf 2214846487) (lf 1117009263874179130) (lf 2214846487) (lf 2214846487)) (node (lf 981896882577490058) (lf 1103475378200330276) (lf 981896882577490058) (lf 981896882577490058)) (lf 7986798679) (lf 7379472334386467536924))) (node (node (node (lf 1335431) (lf 1032250) (lf 1335431) (lf 1335431)) (node (lf 58827831894059) (lf 1035945569153761366) (lf 58827831894059) (lf 58827831894059)) (node (lf 122060287959250) (lf 1103500669115629636) (lf 122060287959250) (lf 122060287959250)) (lf 3195179)) (node (node (lf 7527046286980976582794) (lf 864785690750566444) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 16711688377) (lf 1103475376589717516) (lf 16711688377) (lf 16711688377)) (node (lf 123160269340830) (lf 7231871349203642138632) (lf 123160269340830) (lf 123160269340830)) (lf 3187075)) (node (node (lf 14564139157) (lf 1008906378532044854) (lf 14564139157) (lf 14564139157)) (node (lf 117111478853827) (lf 138003608223766) (lf 117111478853827) (lf 117111478853827)) (node (lf 62129856929871) (lf 765699902281170976) (lf 62129856929871) (lf 62129856929871)) (lf 9329164346)) (node (node (lf 1318945) (lf 125351439925306) (lf 1318945) (lf 1318945)) (node (lf 13758931085) (lf 1103512761596231716) (lf 13758931085) (lf 13758931085)) (lf 2056429) (lf 963856087936090140))) (node (node (node (lf 2483200005) (lf 136352864600136) (lf 2483200005) (lf 2483200005)) (node (lf 97318390243469) (lf 1117019159881777254) (lf 97318390243469) (lf 97318390243469)) (node (lf 14564384981) (lf 1130525565817438282) (lf 14564384981) (lf 14564384981)) (lf 3162439)) (node (node (lf 86871083401350) (lf 864791188308672564) (lf 86871083401350) (lf 86871083401350)) (node (lf 1564735) (lf 1130534357749841932) (lf 1564735) (lf 1564735)) (node (lf 7181492323) (lf 972878683709308936) (lf 7181492323) (lf 7181492323)) (lf 1008892087498440732)) (node (node (lf 50031738707987) (lf 9150548930943806783542) (lf 50031738707987) (lf 50031738707987)) (node (lf 8412670172896167501956) (lf 1103489671180615706) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 7584210993) (lf 972878686393663536) (lf 7584210993) (lf 7584210993)) (lf 1035944471588290644)) (node (node (lf 106113677893777) (lf 7896161332227578953792) (lf 106113677893777) (lf 106113677893777)) (node (lf 15101173905) (lf 1103512761730449446) (lf 15101173905) (lf 15101173905)) (lf 3285391) (lf 981870489130188828))) (node (node (node (lf 581639) (lf 131955757547606) (lf 581639) (lf 581639)) (node (lf 7449600047) (lf 1103475376321282056) (lf 7449600047) (lf 7449600047)) (node (lf 1558297154224275482) (lf 8190984947447971807240) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3359063)) (node (node (lf 1319057) (lf 981890277923356724) (lf 1319057) (lf 1319057)) (node (lf 105565935550622) (lf 134700107087892) (lf 105565935550622) (lf 105565935550622)) (node (lf 7449927719) (lf 747674508655378444) (lf 7449927719) (lf 7449927719)) (lf 14630838362)) (node (node (lf 2214830107) (lf 963875879145439290) (lf 2214830107) (lf 2214830107)) (node (lf 4899528713) (lf 134702523744288) (lf 4899528713) (lf 4899528713)) (node (lf 2056371) (lf 882809985267433534) (lf 2056371) (lf 2056371)) (lf 1117015861950873696)) (node (node (lf 15235080355) (lf 105561572851776) (lf 15235080355) (lf 15235080355)) (node (lf 14295916739) (lf 1130534359763107882) (lf 14295916739) (lf 14295916739)) (lf 3162383) (lf 11543756844)))) (node (node (node (node (lf 548875) (lf 12885426234) (lf 548875) (lf 548875)) (node (lf 10847144912192639614982) (lf 1008922873220038740) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 9003002017000365523092) (lf 138004682702958) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3178785)) (node (node (lf 1663115) (lf 16107044970) (lf 1663115) (lf 1663115)) (node (lf 34638307581975) (lf 1103463281961631756) (lf 34638307581975) (lf 34638307581975)) (node (lf 69825498701911) (lf 7010483398720960593928) (lf 69825498701911) (lf 69825498701911)) (lf 3285391)) (node (node (lf 117108525670533) (lf 117656200593460) (lf 117108525670533) (lf 117108525670533)) (node (lf 14161584323) (lf 16845832214) (lf 14161584323) (lf 14161584323)) (node (lf 1621357445350457416) (lf 118759604551702) (lf 1621357445350457416) (lf 1621357445350457416)) (lf 963870384875814966)) (node (node (lf 4228112411) (lf 1035945568885194810) (lf 4228112411) (lf 4228112411)) (node (lf 119860392116362) (lf 138001058660388) (lf 119860392116362) (lf 119860392116362)) (lf 16712130743) (lf 85765799706652))) (node (node (node (lf 1597579) (lf 123158187999296) (lf 1597579) (lf 1597579)) (node (lf 90068884532267569981440010) (lf 8855473103149164445786) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 135254830145746) (lf 1103512763743715396) (lf 135254830145746) (lf 135254830145746)) (lf 3326251)) (node (node (lf 647185) (lf 981879282807029804) (lf 647185) (lf 647185)) (node (lf 3959775259) (lf 138001058463756) (lf 3959775259) (lf 3959775259)) (node (lf 193520556818520) (lf 828755799051681800) (lf 193520556818520) (lf 193520556818520)) (lf 3383707)) (node (node (lf 14564139145) (lf 7527136373262611120182) (lf 14564139145) (lf 14564139145)) (node (lf 125907840344261) (lf 1130491477735243802) (lf 125907840344261) (lf 125907840344261)) (node (lf 69826572574799) (lf 882793492593016864) (lf 69826572574799) (lf 69826572574799)) (lf 105561572507659)) (node (node (lf 10625756950164884652048) (lf 126452293746746) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 130305886822541) (lf 1130500274633703462) (lf 130305886822541) (lf 130305886822541)) (lf 1941725) (lf 85769020981276))) (node (node (node (lf 11074084997) (lf 136353133035596) (lf 11074084997) (lf 11074084997)) (node (lf 1062946280693907596) (lf 1103463281693196296) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 16711885015) (lf 1103512765085892696) (lf 16711885015) (lf 16711885015)) (lf 3293511)) (node (node (lf 3288473613) (lf 112155286782004) (lf 3288473613) (lf 3288473613)) (node (lf 35738356211759) (lf 1130488178797658132) (lf 35738356211759) (lf 35738356211759)) (node (lf 15504007363) (lf 7453367386077380771848) (lf 15504007363) (lf 15504007363)) (lf 11543085063)) (node (node (lf 85232590957989897410068490) (lf 981884782781349942) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 56630687899719) (lf 1130514567479771162) (lf 56630687899719) (lf 56630687899719)) (node (lf 1666396739890462770) (lf 909831590682116158) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 1035945571099918422)) (node (node (lf 15101075617) (lf 8043744292016778559552) (lf 15101075617) (lf 15101075617)) (node (lf 16174882961) (lf 138001058709546) (lf 16174882961) (lf 16174882961)) (lf 3514795) (lf 100067101294636))) (node (node (node (lf 1188959098322862084) (lf 126458467762266) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 11216124826914795126800) (lf 134702523547656) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 9224362949183415074970) (lf 828743704423596040) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3277151)) (node (node (lf 1812111379) (lf 105560230330420) (lf 1812111379) (lf 1812111379)) (node (lf 4362592289) (lf 1103503964429336596) (lf 4362592289) (lf 4362592289)) (node (lf 131407143526567) (lf 882782497476739084) (lf 131407143526567) (lf 131407143526567)) (lf 15436144742)) (node (node (lf 88521223397517) (lf 1035933474257109050) (lf 88521223397517) (lf 88521223397517)) (node (lf 5973286921) (lf 1103489671583268896) (lf 5973286921) (lf 5973286921)) (node (lf 9224480056518695862450) (lf 972885277557702724) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 126452897923174)) (node (node (lf 1351717) (lf 8265096218100487585864) (lf 1351717) (lf 1351717)) (node (lf 14430134419) (lf 138000521019440) (lf 14430134419) (lf 14430134419)) (lf 3293455) (lf 13690830900)))) (node (node (node (node (lf 77978150488493595035746308) (lf 14362001466) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 100066766635142) (lf 981902373625217110) (lf 100066766635142) (lf 100066766635142)) (node (lf 52232775720983) (lf 1130514569895690302) (lf 52232775720983) (lf 52232775720983)) (lf 3195173)) (node (node (lf 81000834017446539126980612) (lf 864785690750517292) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 135802102669479) (lf 1103466580496564236) (lf 135802102669479) (lf 135802102669479)) (node (lf 105785658223678075989245982) (lf 8191075019440519381000) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3359091)) (node (node (lf 10256777031044682629126) (lf 1117015860944044084) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1613893) (lf 138001863180310) (lf 1613893) (lf 1613893)) (node (lf 16175177933) (lf 122052099489814) (lf 16175177933) (lf 16175177933)) (lf 109960223064122)) (node (node (lf 6375858207) (lf 1035947767908483130) (lf 6375858207) (lf 6375858207)) (node (lf 13758980293) (lf 1130511269615927332) (lf 13758980293) (lf 13758980293)) (lf 2039929) (lf 1008892084880834588))) (node (node (node (lf 7158066364012550996100) (lf 131954281152576) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1417261) (lf 1080983765792981082) (lf 1417261) (lf 1417261)) (node (lf 66526426882133) (lf 138003205521478) (lf 66526426882133) (lf 66526426882133)) (lf 3260721)) (node (node (lf 385055) (lf 7379562415175108132908) (lf 385055) (lf 385055)) (node (lf 483373) (lf 134699570216972) (lf 483373) (lf 483373)) (node (lf 15101321433) (lf 7231916385199915925512) (lf 15101321433) (lf 15101321433)) (lf 112159246352395)) (node (node (lf 118759605043336) (lf 864791191127326774) (lf 118759605043336) (lf 118759605043336)) (node (lf 125908377247941) (lf 1130494776270176282) (lf 125908377247941) (lf 125908377247941)) (node (lf 69826438324271) (lf 855785095410728998) (lf 69826438324271) (lf 69826438324271)) (lf 1008916276754251848)) (node (node (lf 106113677910173) (lf 131949851967546) (lf 106113677910173) (lf 106113677910173)) (node (lf 7449731147) (lf 1130511269750145062) (lf 7449731147) (lf 7449731147)) (lf 1720444884563640382) (lf 8043645193033766928412))) (node (node (node (lf 13221601413) (lf 126458065109076) (lf 13221601413) (lf 13221601413)) (node (lf 3288719399) (lf 1103466580228128776) (lf 3288719399) (lf 3288719399)) (node (lf 136904298930377) (lf 5903588682303826657288) (lf 136904298930377) (lf 136904298930377)) (lf 3260747)) (node (node (lf 9731940489) (lf 125351036928052) (lf 9731940489) (lf 9731940489)) (node (lf 96111964126363120197550110) (lf 1103473178103300116) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1603336999258325028) (lf 909801896486158344) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 1105972)) (node (node (lf 711654513434574986) (lf 8855473083357955145782) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 98531217821735768226848774) (lf 1130534358689366042) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 2007251) (lf 107764488126532) (lf 2007251) (lf 2007251)) (lf 1035947770123173978)) (node (node (lf 2885984291) (lf 9150566950839874437184) (lf 2885984291) (lf 2885984291)) (node (lf 131956429357200) (lf 134701583482922) (lf 131956429357200) (lf 131956429357200)) (lf 3227913) (lf 116559775957036))) (node (node (node (lf 1188989885118226438) (lf 126458870415456) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 132504104607917) (lf 1103489669972656136) (lf 132504104607917) (lf 132504104607917)) (node (lf 14832853197) (lf 7969660047360073564168) (lf 14832853197) (lf 14832853197)) (lf 3408225)) (node (node (lf 14161191059) (lf 954873077803057204) (lf 14161191059) (lf 14161191059)) (node (lf 106115691389089) (lf 134700509380630) (lf 106115691389089) (lf 106115691389089)) (node (lf 130857387704486) (lf 882786895523250196) (lf 130857387704486) (lf 130857387704486)) (lf 900814492534374444)) (node (node (lf 121506572181645) (lf 1035937872303685690) (lf 121506572181645) (lf 121506572181645)) (node (lf 118760746287240) (lf 1130514567882424352) (lf 118760746287240) (lf 118760746287240)) (lf 2023543) (lf 10469457948)) (node (node (lf 125905692565667) (lf 9150548940839411433544) (lf 125905692565667) (lf 125905692565667)) (node (lf 48933972254741) (lf 1130534360165761072) (lf 48933972254741) (lf 48933972254741)) (lf 3227925) (lf 15033172020)))) (node (node (node (node (lf 1335429) (lf 15435874362) (lf 1335429) (lf 1335429)) (node (lf 1035927981061849222) (lf 9150593984532266614870) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 103367511432038939215151126) (lf 1130534361105285182) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3260711)) (node (node (lf 112711552966797) (lf 94565113954348) (lf 112711552966797) (lf 112711552966797)) (node (lf 1107989974287311014) (lf 1103472078054785036) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 122610245099679) (lf 738665110377365512) (lf 122610245099679) (lf 122610245099679)) (lf 3408249)) (node (node (lf 12416458901) (lf 864791188308705334) (lf 12416458901) (lf 12416458901)) (node (lf 55530505183301) (lf 138002265882646) (lf 55530505183301) (lf 55530505183301)) (node (lf 15906480301) (lf 101165405093914) (lf 15906480301) (lf 15906480301)) (lf 126453166161978)) (node (node (lf 12819095707) (lf 1035951066443415610) (lf 12819095707) (lf 12819095707)) (node (lf 130305886871749) (lf 1130514568150859812) (lf 130305886871749) (lf 130305886871749)) (lf 136905708437688) (lf 864776894657544220))) (node (node (node (lf 2483101701) (lf 125357748158536) (lf 2483101701) (lf 2483101701)) (node (lf 26941055082509) (lf 1117015861346893920) (lf 26941055082509) (lf 26941055082509)) (node (lf 53332287332425) (lf 138004682096710) (lf 53332287332425) (lf 53332287332425)) (lf 3244351)) (node (node (lf 1187975) (lf 9150449846254446313516) (lf 1187975) (lf 1187975)) (node (lf 532509) (lf 1103500665357533196) (lf 532509) (lf 532509)) (node (lf 15101304993) (lf 855785093397463048) (lf 15101304993) (lf 15101304993)) (lf 900805696441352220)) (node (node (lf 32437539397651) (lf 918834387998048310) (lf 32437539397651) (lf 32437539397651)) (node (lf 7822338331541218279556) (lf 134702523695130) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16108085478) (lf 999890383050162214) (lf 16108085478) (lf 16108085478)) (lf 1026932874287022156)) (node (node (lf 123708011454623) (lf 9150485886046581620800) (lf 123708011454623) (lf 123708011454623)) (node (lf 15101173961) (lf 1130514568285077542) (lf 15101173961) (lf 15101173961)) (lf 3195139) (lf 8265042150715703230492))) (node (node (node (lf 1105927) (lf 119861129461846) (lf 1105927) (lf 1105927)) (node (lf 4228243499) (lf 1103472077786349576) (lf 4228243499) (lf 4228243499)) (node (lf 9150593986187843240136) (lf 7231754255613330292744) (lf 9150593986187843240136) (lf 9150593986187843240136)) (lf 3391829)) (node (node (lf 10805715081) (lf 900825483422728244) (lf 10805715081) (lf 10805715081)) (node (lf 106115691372703) (lf 134702523645972) (lf 106115691372703) (lf 106115691372703)) (node (lf 9003074083391570215076) (lf 8191327221019652587528) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 1138746)) (node (node (lf 981871590588432522) (lf 100064014712886) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 4899528773) (lf 1130494776672829472) (lf 4899528773) (lf 4899528773)) (node (lf 2023635) (lf 122058139484230) (lf 2023635) (lf 2023635)) (lf 119855828156506)) (node (node (lf 12013838499) (lf 1035933474525855808) (lf 12013838499) (lf 12013838499)) (node (lf 6107619411) (lf 1103500667370799146) (lf 6107619411) (lf 6107619411)) (lf 3195149) (lf 125355869110316))) (node (node (node (lf 1138699) (lf 15301689444) (lf 1138699) (lf 1138699)) (node (lf 131953275011216) (lf 1103492968507588616) (lf 131953275011216) (lf 131953275011216)) (node (lf 15101304989) (lf 74771488489480) (lf 15101304989) (lf 15101304989)) (lf 3391845)) (node (node (lf 10182836931262867980292) (lf 112158642372660) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 106115624272032) (lf 134701180551190) (lf 106115624272032) (lf 106115624272032)) (node (lf 7584145509) (lf 720660604922314774) (lf 7584145509) (lf 7584145509)) (lf 109960223064116)) (node (node (lf 990878240020267148) (lf 1035940071326974010) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 58829979639883) (lf 1130525562998865952) (lf 58829979639883) (lf 58829979639883)) (lf 8121147447) (lf 10470015004)) (node (node (lf 1026915284114751620) (lf 8486466156383682871372) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1531272257522401300) (lf 16443179078) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3277079) (lf 16107044916))))))
set_option maxRecDepth 524288 in
private def p29116 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x373c711824d1c4b078c11a4e239b9e37d46074e1589c60d62708c2eb035937d617a8de7852a0b8a6e7c1e717522f240ea8065016208dc6e780ab016e060c6f38b8105f22fdc17482e51bdb0a341758e149b9f2f2411380891c2237b45fb8df51b9e0b9417a8e1b9baa031a6e7c0b1044e090c5f3825d010a01940d18c531bae02ec2f585c50c3a37941468dce9beb2f2405882271bda2fdc1218be704ba079c17c8b81175207540448e1101a22a3470d819f16562d5c0788df51b9f373c1714df580ca0a346fa4e1f8c3e171e2e385ff0229386e03480c69bdb079c5d48bc903aa089c04480b1046e169c134824d046a00c46fc8b57010637b436980d5170237dc6074ded844e022411a80271c22375c06381a318a51b4e12b80650176378c2f582eb0b8a0b8c30e828d0415079e11380b1046e09141238be717ee021412a86d30306068c0cd8c5316562e046eb806301aa02ec2f585c50c3a079c5e48de31bca37a6175828d05c5376e6f686188f9716946f18dd71bd1079e03581db03ce085a369c2270f962e0470e8b571bb60a3470d8a8d00c2387c2de85f916561b4c710c18d0229387e11380b1048e2fdc70d8a8d01a609145f38255046e18c413682eb05c938760b78e049bb71f2c5c08ddb05c5386e3e58b810252303a70ac26d1b2a082a705c6a70c311f2e0d382270162091c17482e505460c0a113c2270186386a113cac70162384c17c8b81019a02042d48e1517ce382c70d80c50346067c6298b2b16ae05f40b280f100c6375c6f38dff017609745e48217051a04542fc85fb0b7a17043078607035e052c0a4848d044e1f2a70dc0b11c36384a705c0b11c26382c70dcdcf05c9382e56380b11c260be45c080311bf22d5c0b28e1517ce169c12881db179209740328035019a379c04085a503460e3c6298b2b1896375c07884631c15386635486069c2b2b1c0588e1305f22e040668de7010208dc2d28241046a2ea40188035008a37e45ab8165012617742de86051c2a0b940d1838f18a62cac6258e1781e2118c0a54e158162373c709c5a7049e094c707c08d1c1d384605885a7017a0304172827501ba093c1298e0f83ba08d2706c6a70c8d382e0a580bb0c0e195e35485e88017052c303860b0b82171c2f486570176002c1c142f983360be417240b18162303a6ffc0f100c637fa704c1ad1c0f02ec6ee860e9c0b1694701c08b02b537562b3855b00d60a746ea40b19bee02c45fb82f51bfb0b946fdc0c104f937de0cd82f705c902c66e08be7016208e45d4823b158e015404482550b4a2e046f38dfb151a37f40b080a1018237340ad828d052a2d5c5958bc901e207646fb4dfd80c203546f38255010a37f40d1819f18a62cac5ab8dd71c0303c405d8dff8bce17a42f585bd0b82171430786070bfa06bc0a5848b022d37f612a808505d20b9414a82eb179207641a64dfb80aa02242d480d703f60284018812302f637e60cf8dbe869b03546f38065035a183c30985bd0b8a179c30c85d70176083403b834d187d37de0328df5822a082c6f9c5ff0d1e187a6f8c11500de37be2fc8ded8d4e174a2fac6a90be9376e17b8c0e9b9f0bd46074dc1811a08c236ac39b07151b4e07580f11b811b3e2e58620816316942b2855b0fce1f6c05881a31b9e314a058c0b105c91a1635586848163303c17587e30fa21b541188be7044e1b3c36985a50fb602c417b82f517022fdc06a8de31bae0dfc6ed8c53189612941e3838a9bd7188405d85cb0bdd37a66bc8c52816302c45ab818d165507f60fe801f040902c66f38b81030602c405585a50116056c0b6816102de2bd456380430126177c2e086331bce2e040c180b701560b9417582f904da2fda6f3c187165537960ec820a9bc709b46f0c0bb1bbf18c46eec6a70bcd376e2d280d504da18c431b85bd0b8e179c30a80bb1bae314c25284ab036205846ed815b16ad376e0b0816302ca2bd45638dd980a602826ebc3b9187d375606282e89ba737245d44dd18b4a15942ad87e70fb6373e248848d0fb21f7422584289b9b03041744dcb80d637260ed82169b8f0c0c1724dc5806a07ea6e1c0511af537065ab8dbf8b4a36f6045815e83cf0a5460741e583ca079c2b745cf8b9e1a922e8c5d10d5936ee07d81329b7315e42dc45d18ba21a742cc4db78b0e0d3c20e4db58346129a6d9c5790b3136c66c780369b5f16142dc463b8d5e18ea6d6c4af0cbe1aac33b4dab838236a6085817a9b4f15d41f184470906042c2054da587ba0fea6d1c4770b61198635186609b43039c181466b8d5e19aa6cfc5710b39199e357866684f709ec06346a1895e1a8435186789b3b10d46cdc3db07f1366600e8033067d0006003800104ae08346cbc26f1b2b186435386308c7b1a9c31e4d938c9a364634785fe9b1f077c0f0856e9b1b023c1c74d8b8aba15a42144d89833a128a6c3c0330221361605f80c503a1168e2b885a29b0701a4070807c870f023c1c3442d885a157c21344bf897e16c26c0c4b50b6135fe1eb80c1094935f65408463151135de047830d1aed35ee03480e306e601f26bcc19d097612926bbc397070d108621081349aeb12142d8467f8d5619fa1e6c3cd018d25162db869d127b1abc35643e98ad2157c10b84f887cf0f9c1f480368a53149c29480ba927724f449d8445128924f621d843d1279) (q (ReplayFast.packedGroup 6 0x3766079817102b937461d380a48d5b1abc3568db89afb2cec2888b4e8fcf35f452c47d9828a124c5aa40a79bb20b94053826906061f643edc5a51af11f662d287db0fce156c2b2842f1ba21f626ecc0a70b4a156c2b281a3085e302c3f387db09221f626e8c4911815365e12a82571759230e0318be317b21e240ca88c28fbb018c5348bd906ce01da3ebc3b91775079e0798df8814f09a40f38e451bee16a47558ea7033e068c2a080a702f6042c09384c30fae1f946e887dd08823132053c0a70f020ad43c140a78182030c0538a911b2e37640b28dd116fd37666e88b549b2f37445614a918182030c6ec40a78b52154c2ad85650ee6028473180a700ae04cc20783c1078a10bc22f47738ee6365c54881631531365e0b58165159d1dce5698b2f02d22a720f3c5a90aa615940f38df71d5204bc091840b1d4e03040cf817b1cc61dcc6cb80cf01aa2a726cbcdc10fae365c3e680fd15b93aae15382a505c53aa60f38df71d4e39f40d18dc11b2e37445f14d9784ae01942a1854109c615146cb8e4c9d4f0ba415182e49d4b2ddc0c38b1e9cf739ec57c818515f93a8e08a80f101da2b3a0f3c0b1040e158c2ad84fd03cd3a4e11586578176195c31346258d4e1892550ce9315422aa2750c3bb0da739fc72e45c59cfe16f601d806e844f019412d80bb0bd6171430e85e70b7a18c40ec8e4d1bca1b4c271828d044e0b8c44882eb0a5609ca74fc08d046208d411b81d30da53a762d2838b1cfe0e4474dc03b01293a660ec84ed04253a5e0328de5042213b45ec4e9581a6033c5264e93847e08ec5c44e918c263a2e34d85d69d0b019473c4e45801601fc74285a5160a3a440c381951d162d7a03fc07f0106021459b8bad033e3912742c0d51d0a2d7a748c00b160a3a0403180b11d1a096c05d85e70bd616f42e2860f0bfa3a445af82f705c60a3408a4e919d02018c2d28115022e0a3420982e305d606cc25584a1178a106c5dd4e8f82c206b2746c3bb17753a2e6bc8bc49d1307142524e8780c602ec71c811a9d0b034c0948a649d0303ac0788e809d071694209841b09522f12740cdf9166d39fe2d2808f07160e6c55c4a4589ca291273ec0d501a629724efc9df13c214ac4f34e7b830e06345974aa184722a824aec95f12ba14ac4aa4e79807a01ba73bc5670ab6066c6fb829d05d139d65df84ed186539ce35485de9bc337841374e71851a3792737cb3709da2d32736c0550141186e30d8e6b8d52189a71bce370c3939a62928a309ccf06140b280bb012a39962f386a70bb9398e044804b014139864d785251351397e2d4804b009a05fa72ec3b7077630ca2e6c651017617342f845cb8c3218842de85cb0ba6193c0044e5b8b8a39662f580ba9caf02ec2f385eb0b7a17142e9864b001300240394e558d36192a729c6210ce2193a728c06500ce2eea727c1d3046939360ec820c8dab02242d286d49c97159c2ad829d06060b8a724cbef1c8f0c2c20d83589c8b36fc721c0310469390670e8b648df70eec5f741f1810a08ec0678e2a8017002c7098dc1016207c437d8bce910f17f408a478981d603c46fc8b3a8df702c400581f1010a1e2437d830305c60b9414681830346067c44346fb8f1202c400581f11c26066c37d8aae911f223c11288229c7701bc00281149c6338c405d46fb80d608ec37d8e3581ce031a421c41b18011bee04786fb0a2230123c4c0b1001607c45f445c1811e031a0f8ce131b8201ac2d485a5052a37dc17482170186060c0d1819f006a074c0ed817d071e07c42e08b65167a2aac5c58bcb17ea2fc40b28463047a1e222e0c0631c4e210c71a85c1047208ec5504e3584b62ddc55e8b4f188e03540b283bd1b99210e2d4817d0b4a2aa45c48b3b16c62f745f1823f02ca118c3c441f1818637040f88b08801701ac00581db108602c471a81830346067c0cd830305c60a3471d4e3f9c7202ea2e3c5c7017538f634d85fc93c327a44f2853113c138ee0448e251c4e221c5f44835906a20e42928836910f096c5878b691682018c07880d5022a221c71cc5fd1c6f1a6c2f545c78b8e17b271ac7e3011238ce03580c69c6317bc1388e2f8b9618e2716c18d03222c9a004c00906a538ae12d8de300c638a60338b1a9c4f020c0428b3a9c4701540fd4e018d4e17e2005c00b00d637762b1855b09e608626e6c0631c01371e031803f01a22e5e03780bb1bba174a461c41b0235221e5878c0b00c60ef405d487f80d6210e14a82168b83098404285a5076e1444461822b0c4e17042f480bb01aa2cbc2318b7e83e300c46fc80350b4a068c1c78b0b16022be458f8b270472144423188c28017169c0448e25049a01ac058800b052a08540f381f1044e2f3a3f1c0c101b2371a0f8c1e7003e02242d385630aa6221c44887fd0a56223c06e80a507820e9c03e884309be1be40f8887e8df32e5c53083611735089e11288270a62207a0f3c7e30fce14c43f0400b806237e401a801f0b4e0224712824d0b4a0b8c6e682e905d6029405081830346066c1c88161071e002c5858b0915fa2c9c5808af9163e096c04280d5077a118c11c86f91bc5002e2d3824d00c6002c0f38261010a2fc45cf8b77188e08e406a83bd1bc5079e28887e3056e2082005cb6317962cec5f18bdd01aa096c04180f1077a118c00540b18b4e02c4113808903ce) (ReplayFast.packedGroup 6 0x3d0e37c864b0d3617ac1468199033e060c0308f3b1e822e4c5ad808504be034405d4f3f9e0e15145ec8bef16ea305412f80d31e570bc413946f9851a393c0628f2b1e7e3724061806100da16945cf838f17360c14186841b0df20d427a0cf071e762e2279fcf2b1e4d385606280c30b4a305c1c78c15006a0c1420d8e15043d3c9e783828d1c9e06640cf8183018a030c2d28217006a0e3c5bb8c1717ba02147934f3d8836264a795cf07051a393c75e8199033e060c0438f2b0a222f445b182671e76371c5c44f3b818a3722795c28d1c9e03140308f2b1e76138c7238dc91735374e14680c51ba53cee062821f0a86076c5d44f2b810e3c1c7278199033e060c7958543010e3c1c03084e31c8e30545ba8f2717b13cae60f8b8117ce3c9e12f8dc69c9f02cc75e81990342067c0c18061160a2bf45898b271e0e03447928b09010a097c05d85e70bd61a9c34d85d30c96393c1468f27163e14440048b2a9e4f031406180610b4a0e3c58d8035060a0c3410f8b1709c63b4e1b083529c9f06845938f25033e2c4c0598b051e0e2c2412f819915fa03440c18061010a02ec2f786710d2217b434786410bd61a6c32585e70d4e174c75e80c5018616940048b2b0b66144416d8b1f05e20e3c5858035040e20262718218801301842a184e316360d9c0044207830603042d9853d05b615141758280816706640d0819f03060184059880915fa2c4c59380d104c63c941038f2b017617ac34d861d0e13030c6f2820b1c9e2c22103c19f10122c4c131819915fa034405985670ab6081c1508ebd00c20c0458582f10e123b4a404c19900da20247938f3981a239f45b24f278166060c7938f3784c637c279ac0c31bca082c70fce4f16c537c60308e3b0ce218841058011000e37c2404c0b30342060c06180611e4e098c70f88091c7619c43108de50416393c5f14e3b80c2176c3008e3a9c3f3c9c13180b30332060c03080d101962a746ec8f1315a62d8c0768e1f1bc9202679382630166060c03088090d1e17b430f820b0422003427180bb0a863cce1de8dd690133c9c059819f0ace156c10382a110123cb4799880c9c6f38dc1084f33833216cc798c66517012026059819f0ace156c10382a10b4a2022793c0b3033e159c2ad8207054206640d08183018601842d28ea916da3074068806f0ba6175c2ec86a70d361a3c2fc86131e5a045408c894f01d6123c7934f2f8b4a253c16689249e5b18542ff8183018601842d28115023203ac2458f2782ba05840d7472f81760b6c2f6868f0c811c560c180c300c2169408a81ad01d63c9a059c0b31d7a06640cf806115fa2c4c06882631e5a0c0479182f11da61c5416a872e9da7066457e819f16260bc40d08b271e4a060c05d8de30bce08dc3538eb10c622c2413982250a8a3b4c4ba4f2d9e5a2a5401d81a1164e3c940cf8b1304c6066457e80d1030601847958b969e5b06845938f25033e2c4c131819915fa03440c180611e5602ec2f386a70ba6376473c8aca9e5702140408b091e533c4c54a4f2587722c6a059c199033e030c03085a5051e3aa45b680d100de174c2ea86a70d52179c2fc85df1e4a02cc12b825d17d62f447588f13046a08dc559803101263c9e0b0815c9e4b067c0d08c1d030601847928ae301da045c20d8c149e4b067c0cc8b6d01a2068460e8183018601842d28dd901e62acc0ae808102c202ec1da83b91d3a305a791cbeb051e2c2a708c1830182169c1288b5b1c2209f2790c25d03b202142f6861f0176084c27185330a86375c6294f1f81e2063404282b1051e052477c8f1d9c7a182278dc93712e12e2e5c58e0f17953c6678c8b569e0707747814f1985622f9a78bc38f17e13c560ee824e8be317c41ab86518c861942789c089048608c2788c2b50f41399673280ba9e1f015412281dd03f53c362f480ba9d5703440658b5f1d562a92785c0ed16093a8e2d28ea3022a022c075815c9e132f2c1588bea9e0f02347124f0582c2059476b8aae9e07023412082329e033a440d6487f83b621fa77fc2b102913bf603080cb012601c477dce8b0bc13be607881149def0ac41144ef381ca3bca77ac19f05c93bce0cc8dbf004a022c0634ef187ba0fe2777c08504513b2e76580ba82b7022c2d485a504fa030406d815b1ddb36fc07981809dd7022c2d485a5003a016402a815d02be06640c04ee98b4e08d41284ee7856a0aec4b84ee580c203440c381ad022a38f43094ee38d1e18aa770c42b1dbf16942544a1d8b52156c2b28a1c9dbb19c42f24edb81b6091c13e4ed9822a00441154ed78112036c1238e6c9dab0be459e462d838605ea2e4c62d002e19c42e44ed383421504768cb270b662caa767c01d00963b360c0815c9c0f381c0d84ecb8d1e17b2764c11d02460bfa763cb2b0ccb15242a045cf8b9e1992762c2f505c528762568417091210a42618a1c9d8739145d7466d8d5619b2760c2f91c25197e355865e9d7f112c2614ebd90420ad43fe4eb7871e305a4d9c23517a1269e4d989a70a0226a249bc2eb126e3adc4da4ebb926e25c275cc0651bca082c7278b3a92bf0bd45a04937926e0b2416a89e6926f257c16689369d6f0b444954eb58b06123c2dc4eb39cfe305a758c08b04613abe0cf82e89d5b3a8c57c4eab833238726ecc08b0b4a3762754c08b0b4a00ec01e8ab315c6))) (q (q (ReplayFast.packedGroup 6 0x304a4d9c0c303a607644d94e1186b638446098361182938460598b4501e2020c0d381a501a2060c06080611c22045c2fc86a70bba183c71f81af09560f4c1c883a71d362aca71fc0c10186058c0b28ae31566014c71dc3a7014538462d28e10972f02cc14682e3051e2d1407881a7034a03440c180610b4a05845cb81af0c261a6c2fe81171c23104c25084b71836106460a4b978b52069c059817d051a0b8c1478b4501e206940c180c100c2169425584a10826045c2fc86a70ba62e5c1ad8c1506c20f4c1d38c12972f034403080769347169430486070d361aa42fe8611022e1c560d78413095612822dec2eb016a0a3417180d1034e02cc0c180610b522cdc5da808301e20b241688bb30b7a05840bd81490216049c304860713122f0c34d86a90bfa184408b8433035d16f60598b370182030c3d8816302ca06a456c8aa51346014c09380a317860e9c1df8bb706d625f205ac2eb01a202cc0c18061016a044c59b80831df217e42ff86a70d1e174c2f685bd01761c545c288b7807e01ba38ac0d10182030c030806f007200ec5528ed701422ebc1228d968c5700ec31545bd8ac6156c7468bc9042713e42a1411381a202cc0c1888702262cf41098b331e062cec12e8df084270344059818300c207546f88e3b04ca19c45ab86210e29044e0c18887022603440308ef90bf21a9c2e982130b7a2aaa443c0d104ae37c2109c06103063be42ff868f0c3e17e435385d301a2084c6f8806f04ca001c01f85330e2b083c27185428c570594049453397ce3c0c5d4421380c2060c77c85ff0d1e18ac30f85ed0106034406081d904ba02ec10984e304fa150c11b822b04523c8429982b10346307a165c1831716076412e80bb04261bec27182238a862fda05ac0b50b52069c059817d022701840c181131df217e435385d30bfe1a3c30f80d1030601846f8806f04ae09741328007007e2e2c1078f1309c6150c5f3411381a202cc0c18df104ae097459e8f13167502d62d481a7016605f40b080d10306018459b808301e23be42ff85fd0d1e1a6c2f686090292052c05a86d5177d02d604181830ace156c2318bc503460a845da893705960dfc05d40b38306030c2d285670ab6067c0d081990166393c05a811305423aac5da8bc516be3c9c5cb8bad1d6208d411b8031006a05741c78161177e021c11182f11e5e2ebc7968f130d1e2a942f1809284473c9c75581ad1dca1854785868f15b2178c6ec80931549044e0cc819f018616942d38f0702261c5411183b5077a0ee46eb8bd90a822dd460a8c330a920e2c73f86d5072e0c041278bef0782308c178823b06da22da38ac0850102021c55483558daa2f72111cf07016a393c0cc819f030601841118bd116c6034438a80bb0bd60d5434d8005110d1c56783826704b22f9c323c66517950d5672781991e0e2d8c068819f17a2044c05a81830182030c03085a50bce17ac353869b0bba183c2fe81150e2a03ac17582f102ba2f2c0b0827d1c2208dc049422386aa02d4727819f0306018411180051d52045412f8e3e84470d5408980b51c9e067c0c180c5018601842d2822302ba00c401980eb071e04542ff868f0bda193405d825f0432305c2718e4718290d560cc806d01a239f4065864716c9088e0cc806d04463ce40cf82231e86058408980b51c9e3af40cc818300c202ec2f385eb0bda3844353869b0d1e0d5430785fd0c8208ec112811916ca2fac0d7848f05b93d0e12f825517d5088e0b08113033e060c03082230c8e384405d825f04c23bae3328c1e9c2302d47278199030601842d285e70bd617b4353869b0d1e183c2fe8115023203b47088f2d0e2a06bc24782b31339384654e8dd915a5191e75e819901a22a7436a8f4516ed088e0b08f071d7a06640c180610122032c1aa8237044608f405d85e70d4e183c70881db1dd607ea1aac0cb022602d4727819f0306018404985e10bbe1a6c35485fd0bd2046405d841b043f097c60a41139e0e02d472781990342067c0c180c1018601842d28c1d16fe2f8c068808504be044c05d85e70bd61a9c34d85dd0c1e17f438a811505d60bc4075800501da2fd40ae8af104fa05846ec823701262b0a089cf0703422f8c04280c30b4a0b3c623838f187600cc18683bb02ba30b4629816100820d8436a85411586152477e823b17e902d672780b3033206840cf8183018a030c03085a5051a02d45e28c1d16fe3c1c0688be3010a097c79d8ba5007e075c6e3806f0ba61a9c32385bb059e311c1c78c3b006a0c14186821f002e30b4271811306c20d52167c3b3187502d60598199033e060c06180610b4a02d47558bb516be1f5c7938b97175a3ac411a8237006200d40ae838f02c22efc04382cf0d52177c0498aa51e262ebc17882591bc50b3e2f4861101760b3c0d64b9781663c9c3eb819f176a3aac0c18061010a097c5cb4f27807600f45528dd915b11be6030804106da01c205ac0c30b4a3c1c37c80b5076a0ef41dc8dd717b21504619838b071e39fc1cb8549006600ec6118bef02ba0db411d81611df91be60cc819f00c21be432386a70ba63d0c01f8f271e922db2793cf43007e1be432386a70ba63c1c0cc80611e4e2d8c7a4c0d100dd3d1e1338be69e4f3d0c37c864b0d3617ac75e819903060184036808504be02ec0688e7d16ca3c9c7a2c5111e61) (ReplayFast.packedGroup 6 0x1842d28265077a277c7918e1f041a188433885ef0c9e02ec70880cb182e2acc2318f1313a639162888bd09c3f13b460a49df84ca018406980bb0bce17ac353869b0c621874139820d0a8a148c27189de83e302cc5a280831366060c06080c300c206dc17d8f2301a6095c70f8c1f077a378c11b823117a207c411c8ab31cda2e4a70fc2570a8615042718545041a2bc66ca8272925b000c71f89330c1a01fc0598e77165e2bc4496825704ba09945b28b631702370413b8540925b02cc59780830306030c0308b6905ea2d94069892d1702150c2a084e30a8a09cc31a869b0c3a08347268e1e925b2d941de8e9f044e2d8a306c003016624b471f860d168a39dc5974e3f833a068c5b6460d800624b449982eb00fe2bc4567860d04ae09947758f228c1b26cc07880611bfe083431086710c9e384460b84630c19384606185a5071e3054182841b07720d626ffc4e30a86139c60f460d8106060c3068b8f857e052a34cc6ab0d32153a567c9b3030601845c78acf04152e3e12b82651dd62faa578c07f000639dc171828d0b7a095c1328f3116c916f603081830b792b3e31086710c023be2499cc1d1cee2dfa496c07f0ace156c163828f0542221a491c08304c6030c03082b102862f8c11a82311e26074c11b8ac30416032c01d80931dba1882443c80d10870b344024637851e098c0c18061033a16f677c85ff0d1e187c79a452d8d3617f477c434d96aa067459742cb925a12340de892680ff000c05980c30b4a159c2ad8565166e2d7c73b819d05422ed45e2807f016a118c5df838f177610bc01a841b046a2eb4158892305a2264a05ac5a51e5e0b24168899c80ff000c5af819d178a1f5c73b8bb50ace156c15080b3166e020c0c180c300c2169403f8bc90a82151405a8bad046a08c401a8237071e2efc231816704ee2ebc06982591c61059e2d2893313b20b544b440b580062d7c0ce8bc51cee2ed40598b370b4a156c2b282b1016a25d44b48491085e259a05ac00316be39dc5da825f00fe2f242a08545033a2f143eb81b7016a2ebc17d8bb2816b02cc59b808303060304061806101a638c411b823b04722a947368b8480ff000c5af819d178a39dc5da80b3166e16cc03f8bad056206ec4ba407f80062d7c0ce8bc51cee2ed42d982670fae02cc59b80830306030c03085a5046a08c401a8237071e2efc23189d917660bec5d780d31bc5000e05a816700060b2c03f828d1d8a2eca03fc2cb016a059c00181a3178a1f5c740807f01662cdc068818300c23be477285ff02ca1a3c55285ed1e2602ec5d682610cca2f22165c167016a000c0d385630ab62ebc72582131c89044e2e985d70d4e1a6c2fc8613022e16f40d940038346034403082cb0226184c30a869b0d1e175c2fe861d0bda18dc037818300c2001408b800317ea106c5f740038076001c001803901a2060c0308257110e09cc05d820d02c2151429685410699044e16580d1030601840d68161022617e42ff86a70d1e174c31885ed0c3e01bc01c8003000e00ec0208843110f060c06080c304ae09b413980bb041a08dc2a2852d0142150456348438182030c5558e3b17d9044e0c180d1035a05840d9888702260a3417181a705960c0c0d180b30182030c0308acf01e2059442181170c6a16f434d8ac3174a175c02a80a300de01041d38c2c959f2d5425685bd16a6045c0768127159d221e16580d10166060c061806115b2174c2eb86a70d3617e43098635036606b44218b3d04ae09b411b823904622cea421c1610346060c078816302ca045c2de8bf515862bc412b826d046e2a422dec5a50916123c43942cb82260a340d180d10166060c0308ec51682302c07882cb171e2b642e986a70bf2210c08b42cb81662d0404180d10306030c0308f031e0a2f3c0d68dff04ba185405d868f076a0ee42f18e9d1809044e0598183110e0b2c59e8b4105ea044a165c183110e0344030808301e23be477285f90bfe05840b286a70d1e044c2e985ed0c3e2b6416582f50b792b6603088b68b7b2abc76b8b8e82cf02d406880b3030601840b385bd110e2b645a28beb01e23be477285f902c205943538e111566174c0388ed7007e2e4a56cc18302ce16f40688f368b7b059c0d380b3034a02d4068818300c22cdc5da80f11df238fc77285fd154a05840b1869b15b218fc5488e8d175a097c169c2b105ad059e0d380b3034a02d42de8b37176a059c1694e8d846e01847898245175e2e1412c803f04da01bc727ce8b0c690b4e71f8aa501662cdc05a80d10306030c03081ad172e185416982b10d1e2eb431b82311e2608dc1368bae9c7f02cc59b8083016a03440c180c300c205940d68b970c2a0ac43478bad0bc608c411b803b01252e5e0788083134605222dec1a7016603440c180610b520a3c5a2808301e216f40b0817b02fa2e5c0d680530602184c30a8f130d361a3c5e885d70bfa17b412e8117017638fc038834b182938fe06080c3007e01045c98c13048e37422dec28f1c7d02d617580b5051a0b8c2de828f172e38fe4d98e1101662d140788083034e06940688183018601842d28e4f00e2174c35385bb0bf2005c08b830508260e3c2508c17095638fa727c0c1018600e401d8041156638ec6094e3f81662d1404180d10306018403885d30bae1a9c34d85bb0c26005c0d783091c7e)) (q (ReplayFast.packedGroup 6 0x2d1460e862b162602ec07885e90d52181c2eb8463171d175e0c1862b017617ac34d864b1c2a0a3460a841b1d0d14be0018f0717a202cc71380c300c2169401f81d7002e08ac18285278a223ada004c0030012150400585d70a4e0bc42a38c1e8a4f002400185410016069c18085d70f0e3c1c08980b30b4e14bc2938b5717ce1cbc12681db00063c1c0598f1916ae060c0628061042e0a3416b8b2b0a5a18fa293c0b300063c1c713818300c2149a297c0b300063c1c713818300c2307c293cde30a4e14bc4f347878a8209ac3c38835183d1e1e135880f04d6150405980031e0e20d478c45d7834e000c004854100160c0478380b30b4a175c3c389e913aa25cc4f2822516762f440a3814305aa3b9458447879e0e0bc44478bd08baf000c78380090a82002c08981a7060202cc0c180610b52169c3c382f10bae2d14048816502fa093c3c547879c4e38c44f4897313ca14d478c8c1e8baf0bc460f85d7076e0eec75945d78166000c7838e27030601846f040399cba30fc1d98c4a8013002405980031e0e389c0c180610f0e08dc3c482550476175c0d18ac300721b542e98c470d4e0b3c31ac5e70175175e3c38789047608dc01c87870f1208ec12a80030a8a069c0598f071c4e060c03085d30bae1a9c34d85e70c6a02ec79f8f2b07662acc03bc6d5182d00e606080c300c201dc37c806f06ce308c01c8dd115711e2600180090a8a3c1c0368be30346044c5e88b091e56393c3ee47878b4e000c004854501663c1c713818300c21e2412786d50f0e2f8c5ec8bdd03460ecc0898de08f0f169c0018f070f12093c36a80090a8a02cc713818300c2095449181a30f0e20141788b4d169e0ecc7184923800602cc7838e270306018461d8c4707663782402c2550b4e000c7838789049e1b542a281a70166389c0c180610b4a0c043c382f1056238c4138896912e218d4319837f0d361aa461985d70c4e0d9c114800700e51e260018545034e3c1c053830102261e1c17887d28f0f018460a836704de18e403b86710bb51cbe17882b1114d00260d380031e0e02cc06185a90b4a169c00483b507721cbc5ec8c3307161b546bb8e7f078205f41278c2302ca08ec1b68786801315142d3854d0912069c05980090349044e7a1825917a1002600180b31e0e389c0c180610012379c175811304aa18de31b80ba8227000c6f382eb1e0e060c030806d16121e2408987dc8013000c0d38f0706060b8c146800904aa2f3a004c0b300063c1c713818300c202ec2f385eb0d4e1a6c2e9864b0bfa002477c8b408e5f0ee45a6470981a615245b246379bbe09ca315c3b918291836306826504ce2ed2306cbc904c6307a2f2c6d5158d17167698c2c8597118c5f841f18b66118c0dfc2ad133901fe2888998800701fc00180b30306018457c8b05164e020c0df8f2503e22c241658b2b04ca139c2de80d301963ca458542cb800602cc57c807f164e2c1479281bf0106060c03085430a82138c29485bd04ae0b2a2decdeb041907c6001807f164e3c9458281bf01662be4041818300c209740f88b2b0a861504271820d0c4219c42f780bb0a53034c165c549161507c60018b0504ba01fc5938f2501662be42d281f1163e118c28882af133107c60df80b315f2020c0c180c300c216941c78b1b060a0c342768b1700820d841a986490c961aa434d85bf0bd6005c05d80ef01a22b2c57e811f161d01fe0018b0503462c4c0ce8afd0ace156c150807f05e224dc05a8b0b1d8e06fc0598af90106098c068818300c207c431086710bde176c05d837f0776171458f41f184c6082c16482d1104d01fe0018b05037e068c589826300c201fc10684e30a862cac2768b1a837f030c0e981d9046a2c2203fc0610006068c58980b315f22c140ce8afd01a201fc04182630ace156c15081830c42186433886a70bde18c40df8f23060209cc75d85450a52150459541bf8006067457e80d101662be40418b0503462c4c131818300c2188433885ef0176187434d863f0c5217940df8b0903b20ac416c822f0a6a3b1a0dfc0b315f2020c0ce8afd01a2030c1188f13046e18ac54a407f8106098c0c180c30b4a1c2431086190c3a19c4353869b0bde18c431f80bb05ae0ac45848235046200d411b838f04da2c7c58583b71d8d000e2b3855b000601fc30681f1058e0a3c150892d0b7a20140658637051e0b1c05981a50e5e03c414782630186018416582b1037e084410584e303a607542a1823517162e245f38aa90b663b5c0db8938837f060c2d286210c3a19c434d86010c7e046c16d848f0922059c0df894a900b060c1478f368f970eec5ba472f858e02cc0d28c0b17ea0bec0b38923123d16f6001807f0c1a07c414785670ab60b1c150892d04c6018406989330b7a18dc3978c528c6f0a3c31b892c8e5f020c131872f17c60ac4402472f8306030c2d28235046200d411b838f1bc60edc62345bd80c2098c14780d3126624b404180b30306030c2de82cb0f9616cc1de872e8f971f2c78c89df846e08c2499c5430a82138c2a28af1042124b613180b30306030c1a68eb90c321874353869b0c6218fc16d85b316ae15042a28665167a034c13942cb8b4a0b2c49241f1816624b45a2800316da01fc71f89330c1a2b3c5fd81f113be307c708c5430ac6156c27c49df81662d1404189b30306) (ReplayFast.packedGroup 6 0x2c4c38a89d4971317ac34d85fd0bce1a9c3078009000602cc0c18061034a37d45b48b89035a37a477c4b89925a000c06280c30b4a2c9c2318b1f071e20241868b168baf02cc0018f071c4e24b40c1806103e2248c60f8bd104c202ec06280c30b4a0e3c404830d182504fe0f889230166000c7838e2700c216942ad8565028604fc5c481a7033606744028b13085e2f4460f841b04c2285c28885d6971314bc0d189230a5e02c40018f070b4a156c2b2842f15222bc61308b0917c6106c50b853714312a462978009000637d449680b31e0e389c0c18061017617ac34d85fd161e275420d8c0a8a5f05840f8892d1246002405980031e0e389c0c1806117a2307c5b6826102c6059405d8ae3156617a476b8a910d522e4c11b85bf0c4e14ba24bce270b4a125c4ce814f01e23b4224bcf1905622c245f185b30836125a567c92d1246000c05980c5018616945c7838f10120c345a449e987220e2a4f3cb6302c62b724eac061022d171606080c30b4a0e2c0518abd08c62b0a0f8c0b300063c1c713892d03060184491894b017617b4347866f0bd61a6c2fe85e70d4e183c2d285c5171e374c5f38bdd13ce2d8c56789d513d207c45f149d58bce1a9c2e9800900063c1c030816102c63b5c56e8b8900a600fc57889d517a9374e49185c5171e02cc0018f071c4e24b40c18061129602ec2f486a90c4e0ac46eb8229046e374a6ebc923000603140e98ddc9ba7248c2e28b8f056202cc0018f071c4e24b40c18061129602ec2f6868f0c82002406080c50ac6156c279821d04fa0a3417582d69ba31594244855b085e16944ce899308c6106c58f4b8f80063c1c0598b8b9d7a35f45ab43858a220e12578c0c1018638ea4f4c0b300063c1c59d818300c227a2567c0031e0e2d8c0598b3b030601842d48aa902fa05943e38be313d32c2477c8b97059206b23e3c5a50b66118c3e349e7830606745848be3083616cc23184969297097c7a345c5925a248c05980031e0e389c0c180c5018601842d2837907160e3c1cb86d5072217145f38bd504ce202405d45c5806a24b449180b300063c1c7138183018a018412f80bb0b8a20246188b490b660ac4244855b0aca10bc79e8b16901317ac34d864b060a00d4030836110120d4a2e2c0b300063c1c713892d0306018412f80bb0bd61a6c32580c51296067440485c4929702cc0018f071c4e24b40c1806104be02ec2f386a70ba6252c4f28b709297097c49680b300063c1c713806112962c5c54a8af90082399a4a5c0b300063c1c713892d0306018412f80bb0bd61a6c2fe85e70d4e174c062894b1692279602089d586c201c24a5cef9126f0a3410b492d9246000c78380b3030601841dd83b900722d5c5f380b118a61b5460f819d158e0ac45c08b2b02ca2e5a491c665001122de209888f81e2045a41ac38f17b9201671f8c1d03362dfa3e5cdf51815088e6fa8b0e8013000c059818300c2002459e822317d6068c0058b0b17ea150c07884e317de0d9c1dc841b022e364c1ab422380063c1c0048bcb01662cf406185a90b4a0ac411186fb17ee15045f7836707720ecc5fa8bf1033a0e2c36a8b65078205f4555878b82ca1e82111c00904462fba3c4c511045e08b400882c502910e0612f82b1002600540a78381045d088e05980031e0e389c0048bcb04be060c03080bb0bd61a6c32580c30b4a0d9c1118353060a0c2c78b422389c61394111462b806a085a2e6c41b0b66264a004c0b300063c1c7138183001218ac2a1854109c615142e682590f1606743c487cb0fbb0d9c2f847cb8166000c7838e2704b2060c03080bb0bd21aa43038b4d18762f6458d82b101e2053c6f08463047639fc61947898b4e000c78380b3018616943c48b4d18762f641da82b118660e2c73f86d51aee0f0411d824f18460db445447898b4e000c78380b3018616941dc83b3069a2f8c62382b106ce0e2c36a83c11586093c3c4478b8b9a096431585410b4e000c2a184e3001202cc7838e270306030c2d28b2f16c62dd415883670be20ecc5bb838b0daa0f041278a9d0f1308ec45445f180c2395a2e6c62b0006150c271800901663c1c713818300c238fc2e68b6316ea2dfc12a836707722bf405d841b0be117360048e3f0c56000c2a184e301663c1c713818300c2066c5898113182a30741b3841b077217341ab462b801202cc0018f071c4e060c030800b022618ac71f8b45183e2f4460e8787162602ec07885e90bae1aa42318607055e053a315c62b00063c1c0058113001202cc713818300c21f2c3c380bb0f1617ac5978b6306021a6c158897512e2192c28887888f170674004800300163c1c089862b0f9602cc713818300c202ec2f385ed0d4e1a3c31886410fba16cc1a68be305620b5c1468f3b0f162e923eec0b300063c1c713800b0226060c03080bb0bda1a3c320862b05b60a3416c85e70d4e174c00487cb0fba22dc7a047dd8166000c7838e2703063af41128e2a8f9702cc0018f071c4e060c0308b8117ce3c640ce8c531bae02ec2f385ed0d4e1a3c318864105ae374c3c5c23904d918ae03080b3000600240058f0702260bb431547898f0e030c03085a50b6614c42e2819d16ee0e3c5ba8305061a0d4c1b08b708b8b030c03085a5188e0e3c61d8305061a17123c3c7cb077a0eec0ce8c3a8c573c1c71381831c7e)))) (q (q (q (ReplayFast.packedGroup 6 0xecc3ee4af184e636546f24a9185ea302a4c5cef90a5d24b606980cb1555248e030864b0c3a0d4c1b08e4d176d18e606983b909d21f72004c009017502ce23181910106000c03080b30a8215142a481b7106a305c5ee8bf105ca034c12a82eb04e618e433885ef01760ee461948358b4a20d2111c2f917e102ce23180b3000616942a085430a92138c0db82230dea20d6047838f005207c237ac0030a8215240db86470dea1b7406346f597e2169c37a42238322020c5ec835504460ee406582590fb906de0468235004e06da37ac089157a093c11d86f48c8f2fc45ee82c70b4e039c06e8b770602173655e824f042708ec39741f18b4a023c109838a836f169c0468231046a031c0ee81b6828f001403840b38286051c0598b27000607c460e82e905ca0a341758ee516fe37dc60541f1856207c45f18023804e008c11a40b3800616942a080b3011e0e2c1c783c9028b00a406340b38a86138c2a085490166118c0a38143028a020c001852f182e2fc417482e501a60a341758ee516ee39dc7838bdd186609541dc87dc8b8308e405340b388c6169415880b3004e008c0148235106907c600185a7056207c45f142138792031a059c0030b4e0ac40598bd903e30234118823503ba15040638549036f0374129413f811a08d401a85a5071d02ce1588463000602cc073807f0b822f72059c3b908c6020c03085a500fe2f745b18355011e0e2c068803b0722399c12c864680ff158c2ad808d1c4a084a004c5eb1d1601ca001c0b30012034c0658003167a2a6436a8665171d000e00480cb01a6169409f819b033a06dc73f81f1059617340018c1d188e314c158807e800717340f88009019606dc73f813f033616944968999133a000c2d98a90800707c42d2892d133a002406981b7059604fc59580031316105c2478c5109822652001c1830166000c7838e2703e204fc0cd85cd0012034c0db82cb1246182434d85fd159f2cac07880611347104c08b492d827e066c0db85cd056230522e6c003036e24b2165c5410a922fba0f8c1b70012032c73f8c33036e04fc0ce8463187506de09f819d0336002406580031e0e16942ad8565085e0b2c0db85290e120ac44cc898b133a260428885b303e21734593498198a6106c59547098aca156c21785a5183a2c4c60f8ab308361b545488a168a5315942ad842f0b4a2f445848be317ce106c2d98a18836f0b2c2b2813f033a156c217819b0012032c06980031e0e0d542948077056217340f88463036e2fd22e6c5e50b9a172636a8ac283e3312c62385b31ba106de0018f070012032c09f819d06aa066c03b82b10a5203c416580ad0166389c185846318a62b0c28881f1174a3b5c0db8eda80ef3074559846300ed14a629786d515290d565f18aa908c60d52165c565027e06742ad842f0336002406980031e0e16942a08529059615247848bf505bb106c4c542cb8012034c2a0813f033a032c2a48aab17ea1b5416542238a922f2a09fc00901a603440018b65027e37d45b4413f801203440658a9d0daa2ddc0018f0716c604fc5c085110b4a2db411182b1061226645b8837b074e2602111c00901a2032c54e86d516ee000c7838b63027e2e0428880d316ca02b40598e2716da0ac457e80f103e22d6c0ed82471c4507c6030803f03ae1724117413f801203443848540801302cc09f8b4d027e002405980031e0e389c0c1806105ba088c0cd819d043e07c405d85e90d52181c4d149239656248c60f49a396362f6460a892381e21e1e158814e8da71b4c5ba438196262c7c1c0838485bb04fc00480b300063c1c7138183018a030c03082230336067460a821f03e202ec2f6868f0c82248c16e462b85621444162822c8a5f2c9c2318b1e85bb3c1c5ec82b10b4a30fc61d84630b6630cc16e838f051a18aa111c2230a5e068c09f80b300063c1c713818300c22dd458d878701e2268a10fc21f125b3c1c5ec478796362f6460a80f11dfd14be2978923125a1e1c5c0492d827e1b4e0b286d3187d1c5634d85c28a5f088c0d1852e8baf252c6eb452f82c204fc00480b300063c1c713818316ea2c6c5ec8c1502ca097c55c8ed71b8e2e6a111c009000602cc0d28df5027e30020f8c6651e6630ea09fc0b300063c1c713818300c2248c496813f16ae2cec5678261017504fe0f8892300063c1c2d28223027e14bc4cc871503462f4460f85d71523144460b47158b4a088c09f852f1332267449180b30ac6156c0d280b10a6213cc4cb452f844604fc0f8818300c214bc38a81a31c7e2e5c5894715844624b449180b300063c1c713818300c206940588715017609846e980f116111c562978223171114be111892d1246050429781a31ba62a42111c1f11246000c78385a50ab615940d3819b033a20145e88c1f0bae2c4c217841b182e14442318a16827f04fc0f8892d124602cc0018f071c4e060c0308715044602ec6ee85a50ab6159421781a515e202c2111c1f1001202cc0018f071c4e060c2f486a90c0e052c078822316251c5609f81f1125a248c05980031e0e389c0c18061028e1c5405d8dd31bbb068c6ebcbd104c2307a6e9c0031e0e02cc0c180c300c216940d280b104c22c245f1841b08c627545ee85ff071e1a3c182830d0c9a0d441b08bd48e2b07c40c185a50bce17ac353869b0c1e17f45c481a31c7e) (ReplayFast.packedGroup 6 0x156c61d8c3f09fa16cc518899d146a1d7c29182b1146e2f646e8c08d0462371e13c80c6837f16cc0df4aa5975a3c4c5524d9589d22f22614cab31e262f4260fc0030ace156c17282e917db0bd414e4bc380060b942d28d791d4e0c0a5dbc0bb1c72045a5cdc5a5172f35e45b6407780ee000c51e4acf827a39ea548c0e91c6528f62d289e9894a12a42ad8565096e10aa391c3bb0b4a000c2548413094a018439183050616279473a883506ad27962d28d8c8e470eec2d280030952104c252806106a20d641b284ed0e4526de2a289b50a5626ae73089aa9327144449549918b4a35e45b249798b4a35e45b18f1315391e2e5f38f13158d1e2630386270f1109ae04785a5071e0c340148003094a0e2c1588221058e169c31086d51af212dc1e283bf049e0c043c5897d12f222a4135896092fb0d941b08c288f1716a409e817d17da2aac5b283610f15248e1788970916f0ac41d986f5007122462d28003159e12a2059c18f010602ca41ac365096e310a404c2c504511e26158825f031e020c3c447d9800601842d284a9094a104c1a8835906ca138c2a184b718a11f2e0018bd9077607c45f342239e0e0c2c00180610b4a12a4252841306a20d941114725800601842d28b05116e12a2391c4b7178517c61858061017617ac34d864b000616942f8462b846a009c310c0e9018d17c627685c98b920d622f7c4131d0d179625b84a48b93104c25445338bce1a9c2e98ad90a650f0e1478df080ff050403f8bd882830ecc0a0437b84b2098c5d74223896e2f820a0c07f17b902ce078828f1d0d01de0598077028230ec111837b06aa3074716822f98a608bc13083bb010601840ec84ed0b790d561bd8083031e0d521bdc0cb0b910d5662982610b4a30ec1dd808f00c202ec2f386a70bba26445fa86d5078e2b0a176c5311361088e059807718a6050461d83bb011e020c5f18e25178a09942768355044630740c782ec86ab0d540a042ed85da17c461d42ed8b4a30ec1b08d7718590506059807718a6000c62381410192034406980cb16fe2fd456182f9011230747898be30a220ac439180c685b313944d442af978a314c2b1855b187613f4113c4ed13510506059807718a6311c1db8141183a088c5f18511044e08be5e287cb0015089e059807718a6088c5f18083027a08bc5fa8891044e1f64410422f80062a4417242238106000c030808d1c4a37045e2823505d20b9411b826503a60a34175820b0c42186433886a70bde18c405d826d030a2fd417c8b7e828302cc03b8c53076e020c030818f04ce02ec2f486a90c0e189c0a08f0717c61444158862b045e00440a44141816601dc62983b70106063c0308267017617a43548627178a05045f1851105620764117414180ee02cc62983b70106063c0308267017605045fa854704ce02ec2f386a70c620bb41394141811a17a435485bf0bce1a9c2ee8077010601847898231046a2b0c11b81d30076262c049837b0282005a03bc0b30006088c39282af05b20f0c0658077028a002a1e1c7250166088c15782d9171e09840478f330322020c03085a50176179c35385dd1326002c5f583c700ed0b660c8808305620b64001808f00d6032406342d984be01ac11085a5011e3ccc00180610b4e02ec2f6868f0c8226442f285b305b21b546bb8835049e0e2c06389b7116a0f0c1358bed12fa0d845f745e59e66097c03080bb0bce1a9c2ee8bf7011e16942f283c7847627a44c5438d89ca2eea157c22300060abc0a28808855f1c94059838d171e09842ad82230ac613f479981910106018405d85eb0d36264c4f283c7171e248c27682af135d248e5da8ec317650f1e130808f000616942468d77106a0e2c1c78029060a031c49183c70a6214ac51e49e5971e30545dd822717dd264e4c88222828b023c2d28144871b02cc2ad82230ac613f439281910106000c158838d0b6626bc4da8523106a26da1c6c38d019617921c6cbc903b2097c2d2808f1e66018405d85e70bd21a9c35485d30c4e08a44c88bf70e4e08ec1868ac707420e324c8c5a5011e000c0a2c0e9028a0e3a392c22301663ccc0c880830006156c2b28725171e27947838bd917a20ba4172800b06aa0a3417582f9161210bc5b180f108363b947438143132214dc4c949e593ca04fc1114b8f8162307a4f2c725044602cc7998191010601845f38bad17a209941aa8e5b0bfa000c174828d11862c22404c6d512591c9e0308c3f13ca30c2392c223011e02cc7998191010601842d283550e4a01ac7838bd9129602ec6bb8bd510120e3a1aac08f000603240658355046a009c063472581660b1c30685a50446023c79981910106018405d85e70d4e17743928727046a00d41c7498b8076025a393c5b30166156c2b184fd17b22eb427682ad135d1c9604780830b4a2f9c1188235046e00d40ee838d17520e441cd803f012e2b1a111c0b308c6312c79981910106000c0308b8f17ba09843238c1705d20a3411180bb0bd61a6c2fe898a84470344069822316ed191e5ee82b10b661c9c39280c701d2191a5c7c0b308c6312c799819101062e3c06980cb17e23c4c55e4b8f80c202347128235177e074c1328b899cea16f2059c003016607c604785a5071e00a40f88540816702cc6238083000615042a48bf5036e2f8c71682550a86138c61d8b5b81a6)) (q (ReplayFast.packedGroup 6 0x1f640418061028e02cc0028f07022602ec2f5869b0bfa01dc00185a50b4e2f9c5e88497111e12a461d85b30a9a151c51b4497800a3c1c5e8821f0fb2020c03081470166044c05d85ed0d1e19bc2f486a90c0e01dc09e80030b4a14a405a8167060235e424b45299e0e020c2d2828d0a522c2425480f10bdd087e3ec808300c2051c05980051e0e044c05d85e90d52189c303821f0c72150c27187dd182918e603580770106000c2d282b10e36053c0088229047607c42a180c70dea138c06e8b5b1571087e783854309c61f745ec40058fb2020c0308e110c1a02ec2f385e90d4e1aa42e986070c72087c60a87d9010601dc158814f000a1c96030806e843f02cc001821f10110b2e2b1855b09e9087e3ec808300c2384430680bb0bd61a6c2fe80b300ee169c1658bc90e4a087c5e242cb8fb2384430682cb0c722f62165c08d0596051a31cc7d901060184708860d017617ac34d861d0bd21aa431386070bce1a9c2e981470c721c9c1588bb5171e13b472647278ab6158c27e8077010616944cc899d0e36053c0a68997002203bc0b0853104522bd439382370476016c563878781ba028231cc55b1c22158c27e860d0fb2051c03b808300c2169431c8bb517a22e3c04684ed145a16f451881d30a4a1c8e11982371bc118e603b8e110ab6158c27e87d90106018430680bb0bd61a6c32585a50c722f243918deb178918e603b8e110ab6158c27e87d90106018430680bb0bd61a6c30e85e70d4e18c40a3886f011a18e42a28de104e608dc05a8233051a074c10546398ab6158c27e80770b4a18e4276878704d118e60418061017617ac34d85fd028e224431c8c5290df16945f38e9709da265c16a8a30859708d41658230901306dc5e847d9831e06145cd87588ebb13a472642cb83a608dc3ec4147816601dc0a382cb17de002c5d78bf70b4a158c2ad84ed0bcb13f443742cb828e02cc001854305d2158c2ad84f9052a2fa20a3c0b3028e2fba10fc5b30a9a169451a85630ab628dc29184f51461051e0598beb031e020c03082cb17ee099c05d85eb0d36192c2f486a90caa01dc00185a50eba3c1c5e58147043e0d941aa85e517e51d765fb87230eb90b2e0598beb031e202478382cb17960d9c0a3480981662fac0c780770106000c030837b175e02ec2f486a90c0e189c0db8bcb1e12202250bc51110e1230e1188bd08fb3020c03080bb0bd61a6c30e80771bc6082c14680b48f0f39a4516475d8ab6158c27e85a517d62ebc5fb8bf50b6613b45184147810601840598f43017617a435486070bce1a9c2e9822100ee3c240a346c597ea106c585453797c62f74584830b1186106c301865106a109a62d28a37146614c4517421f97d6088c5fb41bf9b2e09745d740b3800602cc0a28665007102ce0598acf05f21f6c3ac40b381663c1c035826900ee04f400185a90b4a06fc10f82f905ca0ba4175828d059602c429b80e9028a031c044875d02fa14443628b7702ca2af229bc00316c62c2407480f1018e3b9404481651551087e0df80b31e0e01ac13480770106000c03082cb043e02ec2f5869b0bfa14dc7118533045d14de5c780e9028a308a299c5a51c3d08be2d28be71bd22f42111c5a5056216cc4ce41bf81663c1c03b8003037e0ba41468665016214cc1118a3d045d088e2ad8565091210bc11145338166000c783807701060184584814504c22c7c05d8dd51bbe17a2111c0830b4a03c420d8a17143214dc74341bf81663c1c03b8083000601842d286650bae02ec2f485eb0d521a6c32a864b0a6606fc3c38355094a05141118835061637543ec41bf810601840598f070cca175c05d806b00ee000c2d28e1f037d14ce5e88b8f028a375460b41bf80ee16940df85329c473c1c03580770006169461d84a9111e387e158871b0c41223e2098061111e2c223c3c5eb0d36192c2f486a90caa181c0598f0700ee020c00180610b4a0d542548413028a0d4411180130f0d0d5603b808318a62f8c1aa8c471bab0c2c1c2422f845e2f8a600c41b022d088e2f5869b0c963c1c1118bdc8eb3063c0c88c1c816702cc00182e505ea375403b85a50eb203a40a28665018e2efc058808d0eba14445d647598166000c17282f5180202cc00182e505ea375403b85a50ac6156c70880b109fa13b43ac86209c2b000c17282f505f22da26e8ce3701751d7e12e8de4816702cc0748077000619943af8c149847305c06385a5011a39143ae475f971e2ed42d285630ab613b427e87570eb2031a059c0b30cca1d7a369c5a50006129403b813d0b5200e4047838b0daa35dc6bc84b7077e05f461186d3186e0dac3de475f8006051401c40b3831e020c030875f0cca183405d85eb0d3617f4392875f031e020c030800300ee199430680bb0bce1a9c30785a5094a12ac25484130ace156c0598d7905422bf405a81b28ec309dc118475f80ee000c2d286651ba22f145e485b301d21d7c3b080c69ba3063c04180610cca18346e880ba9be32f8c0748ddc9bd316cc3b086208f8f05943e34dd18c1a01dc00185a50ac6156c27e8dd31bd213b43ab8a2d132e28c415885b30a4a2f8c6e88a2e9bd317a435486270c0e063c03b80831bd137ae2d984e5146137a629982b110130764404814c9bcf19246efc6a90ca9377604680c69baf023c1c54147828e053a6e9c5a50ac6) (ReplayFast.packedGroup 6 0x1840438355017617ac34d85fd134612a229bc5290b4a022c001815f01d600e475e80610a6e021c05d85eb0d3617f41aa85c90a22260408b45c980c230045f1435586aa2caa29bc06117ba2c7c623808508362eda0cbcbf1179614445fb414589721694001855b0aca14dc293860d00ee051404586370b4a000c0af80eb007201842f880bb0bd61a6c2fe86390a4e01dc30681450be21694045800302be03ac2b3855b054218dc01c81970bca3ac411b85c88be315942ad842f0ac613f40438c4b163e311c73a841b0ea117262ad856309fa01842e48de31bc213b473082c91ba117965f88f2316161b140438e86832f051431b803900c217940a38197010a07645c441458ab6158c27e8039000a16945ab8b4f166e05142768087000a2cf406985f116aa16cc4464527800a000c2d285270dd201ac5a6808b1c0a057c06380f30da51ba603b86e90116000c70285a502be009407980030deb031c369c5a90da51ba61bd8005167a2cdc0698af90787064c1e14527800616a42d28527011638140af802501e6031c369c0e701ba0602337cbbf07862c7a25cc0030b4a156c2b281930312004457e84a9094a12e42154637800603440698e411259179618583b3010e0dec2d2808b0006057c07580610176179c2f485eb0d4e1aa434d85d30b7e17f430e85e50c6e18e65828e83022d18de2d2808b0006057c07980eb00c2076400b803d15960a3c6f245e58b4a022c001815f01e62b747428bac8a6f12a42f284a48a4f01dc00285a5167a2d3c12c80870a86138c5ad8145831200446bc8b2e82273d0c0898bca80ef001475e80030b4a19940a28b45171e022c0af80330a4e01dc0a2c665000614dc783813d028917be1c78b4d0066057a29bc537000604f42f7462780c22cac5f38bc903260a3c1e385ff0d1e187c6f246078b4a022c001815f01d63af40308087076e14445d68b09051e04542ff868f0bda02ec06880cb16c63874554419780221694045800302be03ac0308be718a60f1c0428f330bfe1a3c2f68197017517be0028b4c8a6f169400189e90a6d1796225842a8a6f156c332856309fa1834002800300c216940088537011e0e3c0198305061a36fc5a48b5716aa39bc1b083bb0b660d4c3b8864b0d3617ac05d80cb0daa2a6229bc665000604f429b45c98b4a022c001815f01d60044595898117920a3c743819781a2032c0cb45378ab6158c27e800500062d5c59b8b550a5203a42d984ed011a1dbc063413d8b52169409e4529800a2e2a24bcb091dca2d8a0a2c0051d7a000c5ab81451af9051e2ad856309fa2f8c0a78146878f0184595826b17910e2e0c98b2b163e0d562888b0884d70a3c08a419797023874563414f97ce13b45d6414797ce2eb458485b3051e256a09ec08b1c0a057c01280f3018e036c0728180819338342e94077800a000c2d28b4517a2022c721815e8023064c0cb8b26800b000c00280c901a2034c0088077125a2d9404480b39bee386a03bc011000a034470a4011816601dc00280cb0022169409e8ab3171e1b5450b8c1682832ed45c785a50ac6156c27e8c1509da28b209ec5a500ee09ac059c077000a034c00880d10b4a02cc4c88beb17ee2fd42d988728167000c03b8005019600440688979185202cc0358f07045e2f8a059c00501962a94068897900221e2c00180771ba616942b1855b09da13f43ab8a310b6637c2008c00501a6032403b80030b4a1994008892d17d602241588719018d001603b80b3027a053c09e8005016601dc00185a505ca0ba42a082eb051a15140a081f1028e02e45e1835507161f5c5e2438b80c22bc21aacbf1076a2fd20a0c003036e07c45ee83b517862f8a09ec13d02823052135c2b1103105060a082b100ee169440c413d86aa05040028077027a000c2d485a507660ee41358c1d182e12945cd8d79011e1b546bb838b096e0efc0be8ab312fa05943de426b800a0ee41d980b300ee0ac41e3826b116d0f1e11085a50b4e311c36a824f158608ec457435581662fac0a0835517dd0e061508167816a059a1aac00501660ecc1dc8bf104d62fd20a0c005016601dc0a08f33043e08a41dd86d3187509ce1788166845316945c78c531af20c045c082f11059087e37d8bf6828300140598003036e2f643e58140802306dc5e54005816601dc0028011029f02c400585a50ac6156c43988710a621792008c005016601dc00185a505ca0ba4008814780d60a5418186e91c69004600280b30006051c0088255029e15042a282e505d6020c0308bc3178a064431b414f828e004412a8003000a0536174828d05ca0bac0308de50c321a9c3188273002715142a0401180060014174828d016601840f881b7147a2f641b38536800b051c0598077010601843ec80051e0e044c05d85e90d52181c3138655043e125c0098c1502261f6404185a505621c6c0a7814d002203bc0788161045208dc11d82391cfe0e042944013892e087c3ec808300c2051c05980051e0e044c05d85e90d5219542f386a70bba01dc2d28013171e375460b808f0daa0f1c5594013892e087c3ec808300c2051c05980051e0e044c05d85eb0d36192c2f486a90caa189c3038077000616941588999133a1c6c0a7814d002600440778161045208dc11d82390a52088c29885c906a914a657a8ac7175201643c34497843e))) (q (q (ReplayFast.packedGroup 6 0x2f8c0b282f108c61eda09ec4f90a7d01de00185670ab6159403b80c3030604f45a28b4f14b22cdc043806504c619945c58b571e063c4c1188235076e2ccc54c8237003e011413581c7019a0d3459784890b6604ac1508af916a610a41478417129109ae0018a59072635ec5a44229800607c653a812917f5053e2888f1a829b019478f4145800616945328a55151a1f9c544828f0289050600185a9151a1f9c5448a5d044629a4789817d0f8e293209fc5a5125624941be8920827b020c03b81831ca2384401c860d027a305c5da8b8f182a26cc18584ed162603c409f851117a230a47818b93008a005c2df86a90bd2192405d8e47019a201209fc55b176a38445c78c1509da000c53a856309fa16a40a089a908c6050c60e87c917f60674091817a827b156c03b8e110ac613f40618567027a2efc6258e75045104f603b8e110c1a156c2b184fd007239440418183018616a42b382a1027a06740a6813f04423c0c7898231046a05f411b81d3029e09ac5dd8b0516be2a945c2830b01e2059402280cd002e07c4049426b851e2c6c57e8a9509da03342de414f829e0e34273814f8b4a24a44a681430f3904fe2ad856309fa04fc0a78bbb175a0ac428882d8829b156c2b184fd0b5216945e48b2b187e0a3c2748929129a3c640a18f1302fa1e7209ec5670ab60a8403b8e11034a04f40a681bb02cd08a61508b1f051e24a44aa895b05620b342928bdd126a1d844ab414f851e053c1588b08827f04fc113c2b1132504f62ad856309fa169409e8bc917762f1423184e5129904f62b2855b085e169409e894d1286139c4c08c3e827b118c62984e7027901de03b808d0c5507c638a85e0838f399404b41bf851e2f220a6c4630a5e0a3c5e24077829a19945c5855b0006159403b8a75182e2e3c288814108c630745fd812f1dc101de2ad86650ac613f40a68b8b0ace0a841588077177e2c7c6258e75051e24a203bc14d0cca2e2c51e8076829f0a3c58d8b2b06aa089a0a6c6651716159c2ad82a117a22eb4584828f027d05162d9894e827f158c2ad8bd909fa053c09ec2ad125101de15880770a2226d42d982ae80ef156c2b184fd187e314c2318076816b14444db89b080ef169415882231b2a265a039cc05000b118c6054003800a01dc05a800300e6022c0358e0505ca0ba414a81c6816b04f4039c0770452001600185a5000a023c09f8073000b001403b8003016a0b941748e7705d60a345e185a50116000c0af80eb1c0a05840a2814d1dca06545bf414d95fa062c5934005816a051405580b700ee00140018061166e2cf40a6808d1b8208d411b82e505d2074c6f6414d800a051405580b700ee000c294814d1675051603b8003028a09ac0df81f1001506fe09e800300ee06fc135c145011e000c2d2813f028a01ce05a8005166e2cf412b8072828b01dc0a2800305d20a54172806b04d6022c702813d038f0c0c0e380c6827b000c09e426b80ee0514114c003037f0ba414a80051681051603b85670ab605140df863704233bd45f68eae837f034c0688077000a3b54597414580ee000c2d285670ab6051417282e905d60a34108808b1c0a057c73b829d02c200c407582f5046a06fc24b421180ee000c1728005166e095c4af8b3c828b16940a2808b0006057c0128e0500ee079c37a4145816a01dc0028b3d169e2cdc0a283b517862d520a2c005169e021c03b800300c202ec74f85eb16761a6c30e8e7105d102d660f8077800a000c2d280b5168a022c0af80331d6e001405a8b13168a1694045800302be03ac012803100ee18dc0438145176a3c1c089821f042206540c38b971839084603082110175087e1d98c14842301842f5869b0bfa24dc08a4145816a2c4c0a28195030e2e6c60e414580ee02d45f5800516262d142d2808b0006057c0798ae30c6e3a142e986a70bf2179c12b808701d6018405d8117076a104c2548c1c816b01dc00180b50dd23c1c08981f1097216940478005000617bc2d2808f000604fc002800300c2169459e8af91c4e2d5c06983bb017617ac34d864b13ca0c141868b4906c20d44209841b09522d5209fc15f00660e3a039c0050006018409f89e500660c346df8b49167a2d3459b8b3b00820d8406980730ba61a9c30c875c816b3af429380b51e0e0e2c0a28c330a4e02d478385290b4a022c001815f01e601dc31b894b028a01840438211007202ea108cebd1e0e08442888bd88423179c35385d300c239e457a40b58a4e01dc00185a50c1a14dc70280b5032606240088e8915f902d603b85270c1a14dc31b866f0a4e183403b85370ace156c1508ebd0b9202d410f83b5076e0dfc11440b59d62021c2d2808b0006057c075863700c202ec2f385eb0d4e1a6c2e985fd078e09ac05a8f2700dd02d60438061017617ac34d861d0bce1a9c31885dd046e3af41378de30a4602d42de821106fa001c0ea828f012e2c041228a9484d70184585826b175d17262d2808b0006057c07586070c4d14de0028b570a522cf45a78b37010e0edc29b819315f114de069808d000a3af403080bb0bd61a6c30e8af9051e3744105852303a61c8a0a2c52700ee3af40a28f070a5218dc1c585290b4a022c001815f01e6252c01c80610a6e17245ee8aeb010a00f405d85e70d4e174c0388835094917262d2808b0006057c075894b1d7a) (ReplayFast.packedGroup 6 0x25ca05ac04b00d6050c2a0407f802602a4180813d00fe05041588213016a022409e82b10426038c783806b0aa616942b1855b0b4e15946bd807d06ea13cc26d819703fe093405283bf055907fe0ed8200832f156c2a9859d056214a44d381970a220bc45c040b59e0e0abc78385a7049e0ac403585530ac6156c6bd814309e6136c0ff80b50b4e093c5fb8b8115421cba0ffc1db03fd05061808f0702262f9c7838bcb16c60bc40a08be301aa0edc071818f1c4e01ac2d2855b0aca2f6403380bb0bce1a9c307822f00960d34250842b04e70dd403e422f876e389c0c78bcb16c6035403380bb0bd61a6c325830b05e205045f185a90b4a05f4554838102ca12ac3dc87bb094214c4209835882831694231853680ff004c0548301027a063c78381131c4e01ac2a08545028201fc1588143042716a42d285a7009a012c72f80510ee60ec43d487af06fa1e8a0a1c0e30b4a156c2b2822e80ff2f2c5b1807f17b2035403381428283038c1808f0700d60abc04481a5018d04f678380030b4a29a45368a5d04260ac425c82f112e225a42a08a7d06fa258c1e083a712c20d7c53c40a980263c1c03580030aa6158c2ad85a70cca02a453a8c1717a22e3c2888c1509e60864272801f03b635ec5c984dd1826135452040a98cca004c783806b0006154c2b1855b0b4e02a45408bdd18960ac461984f30432139400f81db1af62e7c26e8c2509aa2692054c6650152004c03585a50ac6156c2b2814101c204f42798219003e08be03e837507960ab209ec0e1027a0a02116c42b09ca08a620c886482833c1c2eb8003151a29a428882b10f121aa4324868914aa29f41db830b02821514272853882831c844da80030b4a26c4295835306b20d6c20c8d7f096e2a12054c0131e0e389c2d287590152305c5e88b6d183a0ed42318665171e175c288875b182a375432a86a90bd202ec06687088153004c78380a9188e199462581a50c8d02a63ac80131e0e389c332894b0282038409e827d046e09cc11780a90452314c5f185110562053c116828d0c5214b45934273876a0edc629422f9e0e252c3ac8e270452314c5f1851105621c8432b822c845301ac23181a50a663c1c035822e827b01ac2b1855b05fe0a8c279821c8027004c09e80779682000c0948a58802704f459b8065169e021c03b8b4506f62cf475e8301165e062417880d500262e2c5ab808d076e02ec2f386a70c62378c79582370a4608cc0e985bc802703545a282f1166e019475e801306fe09cc14689328027021c00980d5031201940a1c0bb0bce1a9c3188f2a827b050c114813c828b000c0948a74827b050c03b8c1706022db409e8b8f17d6158c2ad85a70a9a13d42a382f313c104f65f58b6d01aa2ed412b8065000629d40a280e3027a06dc5c981d50a82151416980c30a86138c10686190d4e18c413782370472230a0dbc069036d0b4e06a8185000629d42d284a5095212ac2098b1301e2045c2fc86a70c1e18c40d7826f02c2059411b8e63156504f62d2855b0aca04f41ba82ad885612820dbc04f00f905165b68185010630741da8145034a06da0a2cbeb01aa019412b80bb0bd61a6c30e8bd11bfe39320a1c5a5028635e40a2413f827e0b3449f414f8562053a118c23105aa0bb44d5423192ae14c44ae4145828605140018496828b05140a180030a4e0e345444223800629a43f382231511089e2918a30828b01dc17e8e110286159c2ad82a1025205120a1ce1100ee0dec0c780830ace156c18081430186089c5df8bf118962ddc03282f101aa0a8458f8ebb051e247c49c82b10a6a14945ee89df1c61089e0a180c300ee0c0470885670ab60a841138231055a2d7c57e828f110e13f2156c2370ace156c150816706f6063c04182d305e2035475d837f0a7e0bbc58280631c62149415689748a7f2f24177c0651bc50b4e2b3855b05422ebc79182ef09f9089e2b3855b05420c041bd853f05a62d7c5b18b8115fa0a3c11342d382ce063c04182f101aa3aec1bf835500c602ec2f6868f0c820b4c2888bad051e13f2169c18f17922f9c14782d28a7f065c7848f1a8a5316944b4897108c60b662888c52828701dc1808e1106f6063c04185a505b22efc5f88c4b16ee019417880d50286311c2948091094a0d3430a868f0bda3a8405d452997e22ddc06a80830b52169455e817d02ca1eec3dc84a50a6a12ac703414396ee312c0c780830b4a3ccc2d980bb13b225d42f381430d4e183c0d642d980ee169429489e905b113f6156891e869b12ac0d942d980ee0c04708834d05b2149c5e2434d8602159c2ad834d16fd0b6618082d90602149c17885630ab613f461d84ed055a25ba16cc5670ab6314c23182d88a6f16cc4ec45298602169429389e917e9149e2b3855b069912e60018a8d14d2297428882b11245125e24b8a808427169c127800314d2084c53644978252301209ec5630ab60f2c09e43c78b4a25a44ba85a9188e124424689671d7e25aa1c7cbdd17e2169c2e6438d8252302a1c5c12905f9084e0018a5d042629321c0c18f010616945e58aa916c6059406782f103621ee43db861506fe3b2a1a6c46307010b661508272855f16a42d3824f02fa0abc15882d9069a118c5bf821315850d362d28969115e0bc411d8a9c85b316945b28aab17ea059423187a8855f16945e58aa916c6)) (q (ReplayFast.packedGroup 6 0x51e04380391e0e044c0098e29028e0ecc58d40e1810e000c5368e7d14aa2974031819305e2038452880ed02b6068454483b50176179c2f586a70d36183c2fe81b3022a045c146848b02cd056e0018a5500c6021c2d28e0502c206b430986150d361a3c2fe85ed022e02ec20983b509522a22070c00314d229b42d38dd9149a093c11d82ab114d01fe009800300fe2c4c53a8197024604bc070414f882e2eda070c5530b5215942058c1b15c62ed40018a750ac6156c6bd8c13182a13e421583f709d21064503407f8026159c2ad82a100720c0400185a90aa6159403f8a81177e2fc45bb8b1f032e048c14782f115d604bc2058c4312620fdc6bd8c2480ff004c01c85670ab60a8418080e1025e154c03f414795fa2c2c0c480d505e202ec2f386a70c1e06cc0d68b23095a058459381a11c0903860b38ebd06fe021c1bd8e510116000c2d28a6514da39f452a8a5d051e064c17880bb0bce17ac353869b0c1e17f40398a5101e63a3c0ae407381da045201cc0131de601cc0098039182e2fec0018a7500d63c1c5e88b6d162604bc60d866501522e3c60e8511143900e60398f0700d6004c2b3855b0b4e00e417f829b02b63af46e4821704a2038400f8dd901b601f40a1c375026900e6039806b0ac6156c01c821d0cca13ca070c0731e0e050a01cc0731e0e01ac009808b051a051c0708123029e3a945ee8b1f15d6097c03180ed022a17fc2fe868f0d361a3431f86650152312c6238039186638cc2728206829f01cc0a380e10026065c03582a30502048c097807d1e0e154c2b1855b0b4e15943328d7b01520f2c26d842909e6053c10281f10426314c61d8ba5189a30b4272841909aa288a109c5630ab613cc1098a1d082e2dd45c084e5144d084e6288c370b66106c51541f183e2084c5b185111701084e2a985a70ac6136c10985111752314461884ad082e135450d42138aa616a42b2840b17ce2b745f08bd50b6612b41fb8a0e840b154c2d4856508162cac1aa8acb16462c9c58b85b307ee284a0f8c2d917c5071e0198344828f0a340398f0700d6004c0018a8114ba295453480870312018c12f8665151a0edc28880e901522a242d982a302b60a0411b85450a761a2c349869b0c8617f43178ed88153022c0d0862080e7004c04585a500e606640af8031046a02a20a2c033003a0dcc1a140a9802601cc2b3855b0542000c0f885a5011606640af801d0062381470e8ebd0b52154c2b1855b0b4e05140df81c3016a19946bc8d7b09b60ec427a8147040202a47748b9f18962af473a823d114904fe09f8166816b02d458741bf800629c20a2c1290287000c540814194d214443328a8c80e7004c0398c17000629d404585a90b4a05047898235006205740c0812317f5050675e8bd10a2219945c740778282059a039c0130ace156c1508073032e03840348ebd011616a42d2807d00ee3c4c11a803102ba0604764812302ce0a041e0814280ef004c2b3855b05421994306807705fe01cc0708069032e01f475e8281078205120cbc04d037d05160548c0480ef01cc07085530ace158c2ad8123025e065c0f681bf0b3a0aa4175814504ee01da0dfc08b0b521694767407780d23af404585a50ac6156c2b2807d1af60f2c18a842b094200dc00880eb028e06fc5df8b1f051e01da0dfc14706aa14440df8076828f051c5ec414580e60bac2b18567032e07b407080691ca23af40458565038e012c6bd8315006e03ac0a28bbf163e0a3c10241459ca20d540a282058326158c2ad84f5022a17fc2fe868f0d36187c31f82db040a2f246f28be6840b149411841c78b4e094413f419780e6048c2a985630b4e013c6bd84db029d02a60b3835506fa0514054414f811616a42d28201040a00c41238ecc828b0a3c5d685111791050e602814186fa2c3c05a80a8827f0df405440b5851e2eca054c13f125d01fe2ce82a880ef394408a85fd0d3618fc16b82250f9d01ce75e808b000616945328a8114ba29540328263010e06241478665151a0edc2888a691d623c0c7898235046e29845268031019a01140e38dbf06fa06844a785b31511004e0098073169e2d341d9807f00ee3c1c7138b45165e06245a680671676097c59e80d5017617ac34d85fd05e20c0403585670ab602d40ed80a90536085a05acb3d1e0e2cec2d38b33049a08e43e940a9969a019c0018a5900d6076c10b8123051a3ab203fc07300263c1c3328b8a80e701cc5fd8073028a01fa039c07f015202d409485670ab60a6c0b387db00e502d603f80a9016a0e2a054c0a9056201fc0018a7d0b4a156c2b287db14aa1f9c544842f05b902d603f80130ace156c33280a9028604a414d8c0f016a053c60240b5802601fc3328f07028602d42d3814104a2039404481bb1c650506072814104f9050e78380030b4a2a346bc8222816b04a405a414185f6039403585670ab60a6c0dd8217005a38ca09ec035068902d603585670ab60a6c6e440a9802601fc0018f0714d204a45e7407f80263c1c71380a900fe305c5e880b5171e14445c78beb0ac6156c2d3854d09e630542a38a44816b2fac5b680d5030a000c53a8f070226087c60a8067061602ec2f5869b0c96150c271835306be370c609407f81520c040098f070006169c03f8a8117e22ddc5ee838f05e20ac44ba8971078e02d462585250a9a) (ReplayFast.packedGroup 6 0x31a2a9c1af012a39cc308454f871e17822a3ce91035d14a6745838f1c7a14a4038453f822e38042f94537804e07ea29ac28d1d0d092e12585b08a670ea42d841ad81e206142f085e31c7a0bbc08a81ad051a0bac170452f812613842f0452d81ba0e9c0524529820210d408b452782ea16c2292c47d03a10c46188830f0add0ebe02a824b075e0292291c72509fb37bc16744e19d161c9226fc381095d0a7e07383d281ff0ad407f42998532158414f44dd9ca60d4a103c3bd040d136e0c88dcc897301942de449780b6361a238c0670b9511be0428ef6870b021c1c240b3833602ca236c0671d3111ae1da8e468823020477e4073830e01ca207c18713a91036040898a8817000c3f3414980b207ea03ac06100e901c603080708107020c0a4420b80ca082a04bc081012d08ae042822a8297020c0a5435380ce0d4a049c08101250d66033835886af019c1ab420f80ca083a106c0650419046e031811a822f018c08b411980c6046208ac06302290e0e0438382812b020404a44098d4619a21e3c6ab0cb1005e34d8016871f1a6c2fb438d8d4e18d216bc6a705ad0e2e353868687131a9c32943818cfa19ea1bfc6950cb50b6e35782da86f7190c34943558c861a0a1a8c6430ce50d36338869085e719c434042ef8d1e185216cc6a905b10bb6354864485bb1aa430b42db8d2e153a00bc5c3002d0b662df801685af16ec00b406f81a2018403742d380ca1d7a167c0f100c63882165c4831b5502d60c280b4814b022405242af8ae6137210bc06b042d0ab60478388843701ac10d421980d6086210ec06b043908ce0468232855715d420542818b4a11b213ec5a508dd09ce2d2846a8147022405140a181120282135c57309b509a62b984e084b315cc26f423d8aea104211cc575081908d62ba8408846315d4207407d80d201f2117c5710b3d089e2b885a082b3022c0ac41578116055a0aec08b02b908962d28470800b0de40024223811a08d210fc58b1b3d084e0278d828423000c546420580062a220f8c003150906ce0018a80832f000c53e4167800629e20afc00314d9056e0018a68829f000c5324147800629820a1c00314b905060018a54827f000c528411380062932070c00314b102ee0018a7480df3c0403740b5810603bc0b181488163034c74240998a3616c203fc18f00ca0a3c77c40458976362201cc4a5094e0fac23740139dc6182a002c0110ace156c1088ebd0022004c17180391b8209dc2a082cb01621694022801100260ba40d18ec5000900e675e801300223b1401c40138ace156c009829c800b00145a0404584d21494113403980fe2f3a009c28d1d7a004c00882f505ca068c06182f91cf6394404382c70b5200e47818f131b8208d40be8237003e01140ad81231d461dcc2fc85fd0d4e1a6c2ee860901322cbc70b8804813308dc04380b5153209ac04c40b5810e03c40a585c506fa02660668098808b000c52c8a5d0fce298452680f1008a059406680930296177403bc6a70c0900e600882f505ca0be401c81a300ee01fe28886651b9d01de2d485a516762d8c5f18463025e048c2618be102f6279c25687c48073000c0a0401380220bd417281a30b4a2be429780390026274c15989988073004417a82e503462be429782f915fa16a42d28f1302fa2a540b287b705661ea2009c66506a9004603f8c05002201fc5fd4011802601fc03b81990ace156c14d80110b4a022c0af8025029d004600985670ab601fc14d8ebd00720bf40b3837f00ee03842d2808b0332057c0758e051c3a021c2d485530b4e159472880b506f604fc1d88d7902560dcc00885a10852071458781150bfe1a3c2f680bb0226033c557411397ea2fcc20b893b128d01de01c807f037e159c2ad829b1d7a0bf40a18bfb00ee051c7838112828f004c01c807f037e050c0cb80690ace156c14d8ebd05fa022c2d485a50b4e059c1bf80771e0e06cc6df815d0182068410b81db049a02940c08125028e08145b441b380d2053e01882168287004c0cb806900fe053c060807d02b637640a1415b8b52169c6bd83b0829f004c0cb806900fe022c2d485a51c0a057c0798181026a035c139407f8072004c001807f02522a0453a80e1810e0664702816d02c2387400185a514da295474a8a4d14a2096403181930086038404985df0d5217a405d83b51af22a22070c003046e08ec7588a6880ff00e4009800300fe3c1c08980e1162629d460b8b6d17d6018c0c38123010e035457180ed025e306c0ad81a1183a087c0a7415b8026000c0ad8a7481c300e41808013000616a42ad856501c22a045f88b77163e048c06a82f1025e310c0d981a1188e130c2148417095a27420d9cc43163e2bac076806316ee3a947028161035a184c34d85fd022e104c20b8edf188d038601c807f1e0e044c0358301002603840cb8123025e051c0318193036603040d0807d06b6087c1028ad316f62dfc076841703e108162ad8565085216a42618193042603541788204843f0ed4167420580c6021c04585a5040a05740b08e0884272fcc5fa8417095a27444c682cd14410816031808700d600c4075821704320a3427181150bfe1a3c2f6864d017603547248bf483e3045c2ff868f0c9a35ec5b88b7506120d420d9c01300720c04783811301c2004c0adc5a91c0a060406b808b1c65))))) (q (q (q (ReplayFast.packedGroup 6 0x86216bc06503aa0b5a1abc4ed06ad18be04383b50719171606780d518ad168e0cf81568b1f039429dc19b018d14ae072819d018d13fe356869c89af131426b44eb89d61cc4190873e89d70c8c18e873886f70dec31744c7819600ec2dd84bb07a605842e244b18a2214ea22bc063176d020e0c680831e3a045a1fec05d006d0e662c9856e86f30eec2728352868f12bc33b865f06be0ffa16dc485013e0602142c7ff1002141c3fc42758b1e0b6c1a382b305720ad415b845706f20a141cc879704ea2272142c2b505720acc2c7858d0b1615dc2af88ed11ca1e4446388e908fe0b54142845b038a130c155848911c636bc1ed88ef0d62131c34c43798b1e0b6c1a382b305720ad415b84570b1a162c2a8855b07fa23b44728791118e225c24782d51d6a1ad41c0865309060de447143fd856e0ad415c82a709620ff43c044b185720ad413a877488af23d445182750f350e66153845b039e04d21a3c347054e0b6c2c787e905860b041cc878307fb070c17f82e90182067c0bd81790262121402580a487331fa4161834705b6163c13a8776868f162c16d83990b1e16342a8855b09620d1c15e82bf057622543c788d3118a0b4422b88d5091e3ad435a838107fa16c4241837911a1115e16d834705760afc3c782bd112a162c1cc85510ab611fc2d883fd8a32147446d84ff11ad0d1e16d84b111960ff41a3896a87fb0b0445382c30f3e16344b3858b073215dc2a8855b091e13ac2da86b507020ff42d885190a3a115c4b944eb8a6225c21fec48312ca0de621984ae868f0b6c46582c1114e0b0c3cf858b073215442ad847f0b62146427542db8b1a15dc07d83470caa0de425882db07fa0b0c15d879f12ce25cc085852b12ca195c2d1896a8caf192c247865d127a16d22d1c3470caa0de416d83fd057613ae4b982c1114e0b0c3cf85510ab611fc2d8851d08af13fc4b643fd85b619541bc84b1068e03ec2c7858d0aee15442ad88d3118a236c46582d10a560af415f85b7112a1e3c358810b0cbe234432583db11aa0ff423f85b10a3e1474467832311ad0b6e32a8379096203ec2c7858d0aa2156c16d88d3118a232c16882bd057e22543c78519021616c4468847f08ae235216dc65506f212c41a380fb0b1e16342bb85510ab60b0c16082bb0f3e229c48f89670216146414189650b620f6c23c847f12d225ac245864b0866197449e866705b616d4275841c896325d415d88dc86f3195407d858f0b1a0a9c32b81c302160bfc18182e90182068c1bc85a308ba0f5c13b86590cb6198425888dd058222d2330c8d5058222c232dc8ad0582234a32cc8d1058222aa32bc2a70caa03ec2c6865705861e9c3d886590f5612c432d87a48cb30a9c32c4657854e195407d858d11ba234c32b88d10962196446a4657854e196a32ac3470caa0a9c32b865b88aa168a32bc3470caa0a9c15a82b901f6163c2c686570f361e543c6879305aa115c3cb865988b6168a32bc3470caa0a9c07d858f03860bfc17481a306f20ad4163858d0fe61fdc3f884571005195615b82b505720acc07d858f0b1a15442ad8897118e1e4447a88e505aa042c471845711d211fc329c5b10a32147447884ff11d519363d282bf12c912c622b8433091e192c163865f05fe19dc0d384b08c970f6c21983fa88af0f6c22b43478b1e16342c58347056a0ae415980fb11da2474486879911920a9c0e1810b05aa0bfc48183db05d2068c1bc891508af10cc75a83fb0cc21aca1bcc45b08fe130a1a3c58b11b20b0c15d87ad12de0a9c1a3858b0b1a263c4d780fb0aee070c08582ff130a0b1c1ed83fb0cc619741bf893d06f216e21a3c58b0e3a1c7c218864b11b2267c16182bb0f5a25bc0e1847f054e0d1a1ccc58f11b20b0c16082bb0f5a22cc4b7827583860a9c17f830304ea0ba40cf8179026a04c404e845d00f90de62c6898f135e15442ad855f091212442478997133e11cc14082730b6205b41bc84c308ae0e644bb897f063a0e52325c64d135a110421d8985131e369c325464d886216344c78433130a1934085864a8c9b157c15584830c97236416187ac846b11ec11a46478b1e08ba322c55b0b61190e2b4826a8c830f9411a434789860c0c2cf82fe867b0cf401083468c7f0374052463980ae0e8431bc30d067d18d623a83e5055518c632f83f88c5715cc2d846278b2a10ba187c569055e09ac02e830f067d18861f182aa8c3f0cdc12c461d8b2a0a6a30cc4cb04d5185e2ca8447085118562668036813315cc04c460f82aa00da306c4cd099600da0e4c3e504e506e60e481b9018d182e13b83008c13049c0bd400d80ca193c72a86cf1cb200341064607810e0edc1c640d9811203640634605803a07ea2ffc47704f917f602b80a28bf3016410045bb81ce16ea2fbc30b06ce032606483528be7067471a411b80c6106c2358d93023517c60218063019a17bc0398e010bb917be0b580928bdb15cc10045eb8082034c1b680708bd311fc0c040c9819201c22f3c04b0145179628f83b08bbf064c147811482db03cc0cc816d02ad175e25e85b08b9b15d42d845cb811205fa105c4830b6101fe147807f1be6082a2e4c1d515b2376c10545c5872202522e1c54b0b6116fe07283d307aa152c25f45bd897e0f4a2ddc4bb03a1169e158818f0105168628c82508b3f068c310459d8346) (q (ReplayFast.packedGroup 6 0x9c10185ed1b0117060b680990846166c1ad83a509d636022cdc0c50aca156c77044fb80d20c7c0af423f847608fc64d44eb805200642ba85730685112601480190746101c19f442380d2336c1b18cde813305b42118069013212dc0938cc8880b17040ad431f80d601a401489e5000b00140d942e789d61cf418f8744813305b4211809906c212dc173409982da108c25b8098868f00a400c83430a360cfa173c1271abd02661ad84bd08a202640938d5a8133000c01480190686026419f416d868e087c3b384fb02da0b9c1a384230892087c0348405024e16361af8cc0880b1d9c1ad84050b1a117a224c21f06b600a400c81270cba101422f859b068505b622482e7068e087c3b380690e86110c0b686470d570d7c6684647868e087c3b38743088601a40b68cdf05ce0d6c0148019067e0e44034839719ba01ac0348cad08ce13a43b2458d8a0a1aaa173c347043e1d9c211835b00d211243a1844305ce049c22f81210c8e330a173c21f0ece0b9c27dc5050ec911261a3842302161b1c161870288470d1c211806918e633f4062836f19f612dc10f87670a0a142c3b287630b36129a211c367084613ec10f858d0892367a27dc42300d201ac6368c79068e13ec3b384e90d57142c3b2859b0ec513ee03484bb089604ca211c06918f231a46378347084631ac0968c77083212ec3a6442380d231e40d38133096e01a463c80c5094d0d1e1ad80c5017e01a4255816d043e13ec1a38c7918ee0f4c1c8842308be128c24083e504620e5c19b86af18e9108e0348c7700d631b463c8c7306b600a400c844708460d7c2748c71068619e435546af80d201ac6368c7308ce1a0627486810ed90d1e27d84ab02da01a41a38cc3024e336227dc4ab043e11143794347843e13ec1a346ad86be33521a3c6ad02da0d6c10f80bf00d601a40938cdf195a0f4c1af84e9072233441cb8cdd08ce1db41a38681066e1d1a356c35b00d205b4663806b194a087c014801906be13a4660840508be0d0c2cd86ab868e1d1a353c4c9055d1a06282850b0ed119de01280190902121408846758ad21574215454f8c0e174a27dc445087e1d24085870705861b32173c0c51ae6129c2c882e682db13ec0b6835b0a9e02fc1b3836f06da049c61a8d6f07a60d3c35544fb86ce13ea233c30b0766031427184a7094a104c230846706b113ee1ad854f017e2b9c1e9834f06da1aac67b44f789f6157427b462189021882325c029003215d42b9834315c905b60b6836719e505b6325812106b6153c05f816d180e35741b083d3069e1aac6ac416d86b6153c06280bf06ca0dac6af8d5707a60e5c1d1816d007119ae1b783671ab9192e03481390c960d6c10f845f080a19761b683671aad192e1ad83670c8f104c2a780bf1a1a34ac1e980d10c8e347c078840f1b221764392803b008233ac1d38d568c8f0d3c05f83d317fe03fc5ff8408819305ac06445b98b7234740b48ce48b7305ac0b18ce28b37164433c458b8af216d22c4c0290032145c28a834088cf379c1c140ff818a00946ba8158816b0f741fc865d0cd6119c0b180ff016915de23a85b08a9f031403485a5094a0812192c32518ae05a4641432582d6058c62a40c9812a153c0804007802a001c06442ff8a2a09aa176c32505da1752113c2770605087e17f821f044e367a22ec45d086610fc39a445d8e6e10d43a642a5887210fc37282a50dc5113e727826e85cf0314253844f09490a961f1842a844f03142c684a6843f089c15382ff043e01ac6a08d19044e031415286db051e0b9c6b6421f85fe117468b806b1a1213a410f86ee88bb089c153806b08ba106469f8227018a0a9436d828f05ce35aa22ec227054e0bfc216872b05761c02113c2ff044e10b46b18d5f1a221064372444f87d610aa113c0c5044e129a204c5a5017e0f4c6d1834f817e0f5c28b83d285ff10c422e8455089e0bfc2cd840885ff113c22a845d0862191c34082ff0d4e1c4a17fc6810c8e031422784a708ba10c46af82ff05ce354c2bb858b0b120d3c33a458b8e760b4439445778e5a0b443b742ff818a113c2538d5f08aa1174218822f0aee162c2dc86750d5a0d3c3b28747095e19dc17f865f0386192c36580fd0e091ab622a845d08621ccc39b84af0cee0bfc32f81c30c961afc07e86fe8ceb1d543a6874f095e19d449e84e50b6916e616386ad0d5e0d3c3aa85b90e991abe3b785b90ec91ab639d87370b7315dc2dc84df89be1ad2101c019004e146c28f82028d570e8c2d846a78e161c4438786a70e1919e603586a8881301ac37586e50dc21b8c1ed84af0cee19e432f84091b3a36dc19086ef0dda1aa626484f88d4f0f6c6db84af0cce19d2351c257001911c612b84b8841b11c4106469b83aa1a66132820c8d2f079410b469581ae01f2349c31305591a4603481cf02651a3e2ca856e8d1b066c6ee468b8b5e05f40bd805301491a26264826a8c6f0abc135805d0c6d10962ca84248d0f0ca419a8036838f00740e346838dbe0ad436c46818b1608ba33ec5150b6119ee22684288ce702240458483021605fa338c591085511961be84648cdf17b412845f7876617da334c2510ccb006c01682008cc3023c04583eb04f9103601d80711df61032113c58d044d196e0f182188cb30db426a883e8caf1be46f781148cab015c052465383b6) (ReplayFast.packedGroup 6 0x38f429482ef081e34f40d7841308be087c24585b108121214361426f868e09ba1fbc4bd0d550dae00c80270bda2e621a3c00f0006034401e84e10c250b6e00c853684df12ac00780d1035e03140b080250006003c13785b902b211cc0b5835b05b60e941b68cee85b72adc2cd426f82c60584034819706b6031405f80250032028c23e83a704de056416d8c210d550b6e05f801901460e6c23e8069032e0dac16d8557186a12dc13942db817e0064051847d06b61aaa137c069032e0d6c5a586aa801f01a40cb800306b629ec6618c7f01da003c1a38cd907ee324c0c381171c7a184c13784bd05b6033435842db897a12ac0348c7f030e29ec0cb81af02d61ac2137c06918fe000c661800f07ee324c0c380ed022e180471785fb06b601a464980bf07a60f5c2a282db04de010c0248c61074e3332137c3911ce601a463f80ed00d632a402f845b18c20e9c666839b04de335c65883090a4d09be05f8019014208dc03580691952090c65c825701aa09ba22dc16b08b50b6e1c88e7300d231fc64980ed00d632a407d805f004e058416d849918c20e9c1cd8ccd19ae01241848527046632c2293c08503b20b6224cc04308b7033404a43f780d20d1c0968cd8875f1654150434780d20d6c06280bf005200641d783f5087e0fdc2218ccd067e116c24c834708fa07441538766893301a42188dba88b70d6c1d783f50052006403483f7199a0cfc2428347868e01a453d8588875f01a421880fb018a009424c845b18c20ebc642815902de04ca1d7c06901f6126422d8c6114f6065c05f8019075e028c050851f0a650ebe0348c7f01da063408b85fb0bea116c630843101f605840808049008e333464f8133017e0ebc0348a7b032e149a22dc06918fe03b42e08c85031a14fc22d45c1818a00946de4499886218d43a0842d0912126410f85538e8611143a4445b808605a408044238052006423d8422889305ac2a9400f801e12ac0348c7f14f6065c00180fb06b600a400c84491926061c35984bd08a2116c35f83c5067e17046668c61009205ac06681af0c220ab47398cd70726025235fc6f30a1a1bc235ac0cd01911ace224864380d204ca224c06918fe12ec2608cdb082e3362007c6eb06b60d3c05f83d300d231fc0078cd90826112422f86f30a16141437686ef066e1a22238c54909ed1126034835b14f6087c24584090dcd026624083370c8608c2007c417087210f410f8766800701a4001809908921acc007812718e5003e034835f0d690036274825701aa00341ac800f002a11c2359c449013201a435946b5824e31c2359c58d19851ac663086ab8b6202fc1d585c107a91a8e1ad80bf07aa1454173c35b05cd19de24480c500d200a401285650ab616940a089e51b7e10bc20d840b0e9519ae034854786be31f225fc5470e4911261b68448896b13041a7444986ce02640018d57024e33da04cc00306b602fc014801901320d9619f845107a5026604c8003024e0d6c034813f06c90d761ad8449097a01a40cb835c88930d6c0348197017e0f4c1b2c3a306b90d860df85b081330d6c04c8069037e0d761d2820389d616c204cc35b000600a400c840307460cfa001c35b017e00a400c80990006080c1ae83a3067e11ec1e9435d80d20d74661836b1aad0d761b2835d1981080e001809906b601a467a8cc71aba11241b08d58800702641ad8029004a0064001847d08fe11ec19f8203022212d2256c57d0b31080e0128019022201a41018c7306d633da101c36506ba31c2001c09900061224216835b017e01a41e983a30902121425684b5040604cc1538d84896b01a463b8cfb06c233e2256c09906b602fc33b83d284070d6c22e86ab0e810266101836704060264235c36f1a2902661018003013212b425f8489085a11ac25a8cfa897f0d9c1b7835b017e0f4c035805f1a92345469e816d01a6065412b8397074e35c4678862f0076174c39244ad8406000c244842d095a3574687841b0dc912b60018489085a0d94686846b882e1b92101c0690406330c1b18cc6840712b404c8003091210b425f846b023e0d8c034820288d70d6c05f83d300d601a402f8cbd19b2320465683b9032a0d7c2748cd1072e0e9c66e8c6508d6033c351464b9506191e0f885b0897f000c25f84ac8b3701a42c4c1970b6112fe24484b5823e130a256c35b00d204fc25a409986b601a418f8099095a12d66398a4f18ee0d742c48c70895b026418f835b095a0d841b2864b0b1233e2256c36f19f5080e63f8c93082e12b43a64099863e0d6c05f8069013219ac6618cc714de0d742e18cc107ae0e9425f813881330264001416d86da0dbc6b7409986b60264275864706ce30d41b58c2081330c7c244835b0b62047c261834e8007080c1b3816d0132080c2cd800306b612d43588c3506da16246b746b186de080a2c4c5b1074b02fc1d2858907a91aae21e84350e91166e1b78d72884711f419f420382da0264211859b06b602fc034820307aa1aac1b1836914f633342c48d808d5702fc1ad83d50b3612d435546af8b260aa2355c069150633641ad85b10b121aaa2e0c0190c7e14642d8420382da026421185c10406191e0348a8314f60d7453b420380d2080c11fc6ab19b1080e10183c50b360d8c6c08069017e009c28f83ab04fe08cc6308cb9047e1b42101c59b0032))) (q (q (ReplayFast.packedGroup 6 0x6b4209841b1bbe319c1c184b704071184251415986b603241d184eb0203170c08040b980520ab4006802913ca0e741cf8158802f17847398e3d035a045c05c8349002d05661ad8203001903fe2348158801b028404b8045025a000c076800f06b602fc035806900be03fc124800d054a061c13783d307220e6c1af8ca7196e317c12b80d502d6126473981ac84df04b412482a50052279407684ab096e114416b8307009209bc17385730d46175a137c18700d20e441cd826f015e0ee42248c6684df01ac034805f04de328c00b8c5a84df061c076806b00d203542248c5904de319a16bc18700d601a46538cb719a6095c06a841b0772115a152c06906be3242006c00f012e028412480ff008a04b400180ed00d601a402f8027001a32546558ccf1976061c183804901aa095c0d68e7305b2149c0ea8cb3194208cc11b82450bde318a13fc18701aa115a104c1fb04b10036007830b0766011413680970142092407f812d00060d6c05f8209001a0a941e9400d84da04b403484bd096e11440068187032a325a006c27f0b620c2c1d9800d054b0e441af806b00d2017c6538c91002e317a006c06b00d21a8c6538c91196e334c20d800c84ff01a42d5857314ee0ec41734209876603b41ad806b00d2082425b83f7150e296c5318a6b04df065420d80d504ae115a104c35b017e0f4c1a783a900d208242d8426d818a3a9c008424980d200a4043824913ca06ca124c249010e01a413683a907360eac53f85b084db0d6c05f806907a61adc22883f70d720c7453b4249810201a41af8c5e835b17ec786834b022d03fe0508097008a003c001831f025a0d6c05f806b00d20824080854b0a9213dc35681ad097a10241e980ff090a0ea419284e50d9506b6034820902020c7c2e1410186b602fc1ea83d7035a12f428f810084130d7c53b41ad817e09fa080c31f0b61032605f802900320d9205ac4eb020101de22d80c907660c2c2f085dd071e38f403b8389012602d41c1418b8dc61aec07e86d6812f003c1b38003012e003c20c80fb031606b425d8691038a10b439582bf0d8106b61ad80bf07a606b422e874d0e821204155855f054906b621686210912087c2a9843f08861d9a0c5c0fb0c85025e00180fb00d204cc0348a8300d632b40f88045001e000c1ad80bf012e0f4c1a7818b05ee332c2d8828f0546070c240870d0d7a03f437e418b80d2003c05f8003012e0d6c1e9818b069e192a04bc0ed018a02fc0348025003212ac25d842d19be06541dc841b0126180c0e283510d8212542308159190e05a42318c6519ba0e6c0514045801e01a402280a10b1901160018069014231ec076806b194a29bc0df800f06b6040462e804304da0e441cb8cc5061606b404b85fb008a0654664846709d21bba04bc08100d601a4652805f004e39cc16c852703aa32bc64e8233046e090404b80cf19690116050806900be000c0358ca518f60d6c0df8a6f020231741368391001e0e5c66283b30616005c64681ad01da045c209841b19921024022401780860204076818708b603342f085dd1c7a005c1c68209022906b60d6800301f601a4124426d800603ec1ad80bf00d20f4c0d68249898204da080c3a5017e0e9c1e984230b6102861b3800e8127065420d8116801f003c049865d06ba0282058c4030b610286001809300d203ec09b40938126003c05082d701620dbc6a440b185ae0d6c13784eb0126000c00780b100d2065c1ad80bf020209b42de40b188d603ec1ad831906360dbc06980c5017e01ac02f8d3d049235c412b80b105ee174c2ea8e73098e0b6c6b9431b805200641cb8d770c6a0cfa18cc36f19e10b6e0ca862e85af04b4049426f8126003c096816c8493034c0358d151a7a35a412b83c2814309bc050824884df0d6c25a826d86b60e940b6424980d2065c1ad85bf05f6166c0c5c0c5017e12142924101874e05b2050c35b09d6103a049c00f0006062c0508d2901260404124826d017e00640518b7300d2065c1ad85b108fe0f4a136c10104922dcc03481970a65040605f801905ae0292049cd0501da01ac692803d06b6017c014801919ca0204065826d04de17840498095046e0e4416d8d2315b207542ea82d90bea0c640808d2f07ea0cfa137cce5019600f4270426d818a00940b0826c8143000c0c5800f018a00941378161014209b60ab85b88143000c007818b04de05840358d250162176c717825701a602fc00c80a1046e0afc13642d786da0e9c697426f9a0a03b40358d250162174c2ea85f51ce6034c01e835b00be04041fa826f1a5e0c7418d80950a4e33946938f0f1a460b5c04386b7073634c2137c02900320cfc1c883a7012a33920d6c00301f601a4098418b835a061c0c58d17001e000c03480fb04de12dc099426f81a200f41ad80bf07a60e441b68d130e4a0e9c2ea8ce11ce6116a0d6c00f0006034401e835b018a02fc012826f07a60d3c1c8834708fa0c842cd848508ee0e8c0ac85b906da03146778d131a42116c07681ad0bc2359c71e85de864303ec1ad85730b5a13ac58c8c21156e0604076816b01920c84364447d817e0d6c1a783d3074e0ea42cd840f86da30821a3c0bf06b60f4c007800300d60d1c67383a706da34ea1a3c06b1a0e03b45dc80bf07a60e441a780d1007a01a40cb816b08b603242f085e307ea) (ReplayFast.packedGroup 6 0x278c28289c085e335446a382f11a59178e50284911415177e4b282d51261177615a8906863b261c4cd898313420c744bd45db93ae12344ed43ab875623d22e8c2cd0e2d03d607a80f70add172e24182ab0b8f04b40c041c1838201f21d2c1c1074917160cd82e48b8305f4090817e8b7b12142f245bb88f209ca2dcc2b50db9166e18e89c48b1b270c4eb89cb063a26fa2c5c8e911be239c47088e3091a0c722c4c0c50b0f0b9414c45858af628a22c1c2b5101d160623f85b08aa700640148069068a0dda2a5c0030ded151e28585071089017e267805e80ef164403b436f8af20dba289c50110ed12fe24684be898b1314289445791f60aec4de442d885a115a224c44911c514fe45c82c111c114de25284288a6b09ac02e81fa8a6725142cc431d863a10fc6d68ef08a5f1a1c135452980ba371419f4527825a182224ac1db09f1120628a86a687f3145413443dd87ba0df421f831d07f20e541bfc37f0cc510e63508598886b007c01a833e873315cc2648398852312542404283850615fc148438f871e27221a3c34711fa245c21f8904868f10d41a3844511ed10d647c844312010e3e22289b8869f149c1a74359886a0d641c78438886b14bc29484348a5f2814506843d13dd14a621b844313e5149e15d83b8886b27ec21a8a1e8873282421c89f08a4b15e42bf857b12b511f61be847c8597120c08582cb0caa05fa245c5251226122c4874525891e1234484451f8ffe14343f645098116172a131c2630b910ec66c683b089ff15cc33e44fb866e138618682ac89bf120c21884b689af123c21d84df0b15131e241810b08a608f225fc48f139d12f6248858a865f146c19744bb9b1e07ea216c2bb085912de085823c8903120447944b58a1620a2257c5150d11118622982aa88b7164c03b42098a2a082222bc461113d0c4e22d831308ad116e15d82c308b5125615d8494894701741a144998a6216042da4495858222fa240c2bd114111f647382bd113511de23b82bb0582230223bc8a3057a23d2237c3c51bad11b6179864e88d713dc268821688d309a415783390c29119e24784ae88c30af4477445d8b2a19ea208c41111e9116e160878488af1e0415e879088ab10dc2208a1a841300d4010820886270afc1894449858222ea216c2c111790c4e162889684130c4c18682088847015405144118a6223b2207c5210a9910262c884f287ef10dc3e143f58a0a21f21ebc2c31e210f560838036864b0c9415d82b512c10f0e001873a8773000c39443ab856a25d21d4c58505a216da1d2c1b5018d0e7e1898d8c83d707ac0ee82ae873b0fbc01b432f865e1a221cdc48d091e280a1c7c43b088a27b21c2c3ef0add0e0e02e820086df13fc2cc436595de2b842d98af2869f000c37f4341869e0d021aec0f302210d6621f8441086627da1abc19903a10d461a882c3056a1eaa1a8c8d505721e5a1a7c2bb05860ad43cf434186820d2e15f82b30f1d0d261548c06868f10fc22088fc86831e4415c88ca864b237c15988cc8643034425f431f8b5619ba08dc195023501fe131807e841b0394106406580ca149a0b6c36702d90c6e1dd8356810703c40414043808617ba18cc25f08dd0b9e1db83848167039c05942db84c211b216bc03b082103fe0d080fe854b06742dd407380c601ca06dc0db0fc505762d2815d0066380c6c6819f002109fe0138223004a03146df8e2700d2050407080f1032e00a42d28d8d03660ecc27d806b029e095c33b82050952104c0c680111cee39f429a82e884df012c34a400789da001a136c10b0461073e0e784c284931134216421f80620074100420d85f60742101c1db043506b62b584f882b3034c003c0070419040602c811081ab193415982b90f69032619184d6817f11ec15540b98b0e15f42c18a46812b142404a40b58b26132427940a1908e140c4204097907e02562868882808b00ec022409181ae179a03bc56f0622017e2688036808b032c2974017802e1d0c21d8740802f110421b874c801f13b434c4003801e000c00b836700d20d8c6404017801e0d9c022835b017e0f4c0018069008a003c1ad834f002e0e8c2a3401780d2294c00b4045801e0d9c03480030282003c52985d706b60e943354017828216c2006c5d10b69000e04b8003008a003c050800d01720d6c136812d00ee00a400c834308a21154223801701220d041c880ed018a01a402f80b518c6315c04383b3061605640c38c5b01aa095c13f81ad0836377c6338203070502460358069016a316200bc01906b600a41a0839106860fd4076806b00d2010c00b86b51911005e048801906b600a41a08391018a02fc034805f002e32541eb83b3012a032464585c504de06542538c96819301ac2a484f70d01025612b82651916152464c4077849209b41ad84eb062e04b4064839107460cdc0808043086203b40358069012a322465580cd00ed0256021809106b601a402f8017191632542e2825707660c2c1378195031a064c64b8c83191e12dc10f845f0826025432484e906b102560128e73012a05842d1426f80be005c0218091010203b403480250b8e06b41478e73191e02540b085a30649005e021808101da061c066801708b50926136812d01da0d6c062806b00d2017c05a80c918c6315c62c8391010e0ecc185818702b2316c06a825704fe)) (q (ReplayFast.packedGroup 6 0x12bc35384c9029e0ce40a181fb03b605d46e184f70a42080c22f84f90d5e033a101c3170b2216d20bac14f072e12ba059c17501360af405941478b4a051a0bcc09b08ed051e32a81788177057c00880bb028d079e0be811f02fd077e33788a683b30aec44a41c1855a132c31b41b385760acc15e88948293052404381d8816719f40594149813637f40438573029200442e141b18a0a22320bcc3eb0d1d059e2d88eed02f9056e04d8346829f14540a740878906121404385150c86053e25785290d4d053602881c0810f11fc242808682831454157409b801614542b9809b08fe072c2c0817d030205040f3860a8137002c28a809b029a09dc032824f03ee088a0a6c5150906070c0a0414984123632053cdc1014e08ec0ad41418ae616c42b180e10292096204dc00b0a2a15cc04d81410b62053413b8e12829b070c0a4c17d0302152c0a44141838605020a1c56b03be14d20a0c14304ee0c04113848505460504174414b833e36f20a1c485013614540a1810903f600d4266833f04d5050e23c84850136002c0bc813f1b7a050606083d2827f00c430240e98af236cc34e893d081e16da04dc00b0a2a15cc04d85b10ac609640e180e184fe05f40c0808b0a9603cc0f3805b0022036e1868036809328540248a3e8137026c28a86a70a85026e24285150a9a021e07483d280cb09dc1294049949227f450083dd1471002e005826f0a2a15cc02484830b62158c2d2806504b2187c02b8dd70022026c0e580db0396051c24182f502be02ec043854b1b51026e00585730a2a012424185b10b4a158c032861f1bae0044137809b05ee06fa04dc00b0ae6145424185b10022158c12c80570c3e026c06dc22701b6029204dc00b0ae6145424185b104de00442b1861f028e0bd40af865d0175019600585730a2a012424185b104de026c0e5806501c2002c2b98515090616c42b1855b05ea21fc28a84f90c85038602a8227060607ec0ed86d50009026e00585730a2a012424185b104de06fc03282f71b5201542b2848302e2152c11881fb066e1972032c5730a2a120c2d886d50021012600585150092019424283f900ae1882043c27704460932032c51505d609bc04481610ae616c42b1827f037e051c12c863900220bd417b815f028639f4032817b01c206140a080f1010e12ac0d886111c32052c20580bb0136167205dcdc10809021e2ad8565024e07c4215835880cb18e40088df90a96366404f82330809012613785150ae6012423f858100ca158c135404980aa09bc0248065090a0cfc01a865d03f50196043852c80933c3c005826f0a2a15cc257804902ee05c42d881bf02b616942ad856501c205841518127040607c40a0814f06b2053429b8429034602ea024c00b04de0124242865d09b50126787805505d614542a285730b6216940b381bf02b604fc024858b03f608dc04f82771bae057c00881b304aa21fc17b8309029e05ec73e8df904e203ac03286328b1718b42a5c035006237e4293c9e50021136e02a863e875717d41d5426d87ce09b216dc5650b61092e2a582bd0771082e23f8581037e07c410582a8848b16942c042118432179a0ecc5a509fd065e15082a8816725bc28289608017136c02a800b016614540fd84cd04d5002e05984af04de14542b98237013e092c32485810ac6169412c8387048a091c2a181b30022056c0af821105c6002c12a8511051a053c0cb81d905b6186c11544db81660fe20aac47907e60554156827c849702cc28a86188417156c2938df90ca60a82102c58b056a25944b0896b12d225c41ee896282eb19dc3ea413b82ee05d409d40b380ae09bc04485150ae6082c353869108fe14b404d81f70496021c13f832d006e031c0dc81070c4d021e31c808902c215cc04f809b048a091c1258d9904fe06cc008815b1bf2057c043859d0166038473e8255032e050410281430766136a2dac5791b661a7449e85b7058e0a842da85de8d23192429646818b2619542b7465d81360f4a2c6c2b30b19166e00685f5139a27644e0859b13b9177e2bc8599001a1a7c34e84890cbe24f432e85b70bbe3bc441645b58af21664006869d091224f432e85b48cfb0ad43f542c9901a209c164883885ab0b5442188068b770f942dd467b81820b9233bc6770fc90e162ca83848417082c29646778a0a1f82337c2b5112d195614386548b1301ac2c4452d80ae14b2335c5950855198e00885b08cbb0fac2dd462f89420f943174655851200da326c2b513290b5616882d5101d192e00186e08417145410582470c85192604d809f07a5190e2a1854c8a6715e4299462f894211e413e8153094d00362bc800c8bc700142d8439b8736178a313c15102f5188619f84cb055d082e02b809f0415104620888ee8bef054c0da817a841714542b982af0ac6132c105833e819f33b46a38d611a72357466380cf09d200ec2fb461582a2040c0da81788bdf16541f782890add16d62db85ef0b69184e24183e7006e041c15545838b060acc15d87e88b07160c3f5458d8b1a276a304c5050fd917962f285f58576200a1c7c18102fe06d46de4347871e0aec1a345ef87520b34493848d124906960da81a48bcf165414e45dd8bba26222edccc7008a33b221fc62708bd0e3e1c789bf139610fc4ed438f871e110c22089ba8b1b176c2c645e593d6) (ReplayFast.packedGroup 6 0x10c42b88575018e096400b8752803716b42b985750b56006c0178089017a19841a183b107a509fe2b985710aea25044ac89530882141c4a883cb12ad09b62b9857104da0954434886308861104283883d10c20f2c43342718fda03f43bc426d886209662a88557085509562ba88508497106420b8c38848b164c150406780c2018c0338c7e847f076c2fc423d87c619aa11dc5750b4a15da04dc04b013508d6293830d002108ce1f1861684170f7c23242098a3609a2103c483046108166a684e91a6d001e1dd800684070104184839305da032c038416382c62cb40b58a9682c705a40b18a9a83ef013c25d41eb807e01c20f4c21d04320a5c0f241e7872e13820f1c1891a01077e01d807083b3013c10081fb0a3a09aa0e7c1e3042d072e51d8a110882290a0dcc4e70d36188c1aa850e82ff1464126417981a6113c03841759b36173c256416d89f208540fd4167899e13e20afc5690d2609f20adc3ef08550566219839506fe366a0abc25702b1053e0cc81568013018400440e381c601a42ce414d86621474344414b81da0f8420f400f87760754007410b8906042c230414986620bfa0a0c51904ee153208ec593001615ac15041138a2a03861988688819b0aec1a54043819a010a024c51d0091035e23a8640819f099c103400f89da137400740bf88a202fa062c451039d02ee0b6823e817335cc1b38cde816714dc0a880f8814b157c2b080f88137035c052408f89960cb4135408b8c4209a2016c4f10add008e0e585e88017164c27c4003805a002c001808b066e026c1e480b3036e06fc19b80b303ee07e42de808f0a2a120c2b982ff0b8615a4265824f0462008c1ea409b8906042c0c0812d0479022e04d834f005a002c04580b303ee000c33981f9090609b2045c003090600b400585150ae60cb404585810b4a038476083870021022e00184830136002c04580b9004a03142c481e7021636f41f285ca817300b400186730a2a002c241832d00920cec01b8107053e0602045c09b000619cc154864b0a2a00b40058483065a012419d8037020e06040a681bf090613fa024c4cd03ee0aba022c1eb0445000e016800b0a2a000c35381f70176000c257804506561214016809b001615cc02484850b86038476080108093145435382130ae6023c1b085150d4e07dc0fc82a90b2619e401b86151b8d011600184c90a2a18dc257802d0d4e07e419f8029005e0c3c6cc81f70136002c2b98049008a088c127821306c2050404583590291012600184c90a2a12bc01686a703f20cfc014802f061e36640fb809b001615cc2d4847908fe02ec109808b08e2372c05a8521074a04e4218843f0912166c024858d0639022e154859308b60a4c27c4003805a08dc00585150006121405c80cf03f207dc089824f011a04742de83c508be0d6404582ff09960e7c011860e823b000c1e285150006370c05c84850ae60472089c003090a14542b98113005a002c00180cf0172121428a85730296071407085808297084c242811d88be0d6432340cf890a14542b98253016609e419c807d00ee00c42d885a501c206fc08f838e8173000c067802d03ee002c28a80b90175044e13585630b8502e6005809b0006033c2b985150ca6084c2428361017215b40a040cf890a00b404d800b0a2a15cc12882530166196c13c833900fa01dc0f480b906c1022e0b0817f02fa079c08e85da8007002c28a85730116000c022c1c50b0217a40be85a50206052c6eb80108007002c016808b0226000c0fb85150ae6117c1ac8045049e084c32340459e0602ea001c08b001614542b98003038a112c261849d02cd000e005809b005a022c08981f703f208dc28a8161029e09ac2b5855d0996088c12782130ca602e414e82e3008a033c3308155006e0f0c1dc80030ba1033e2f280cf040902e615480b903cd053e005802d0116145408981f70ae6136431b8223049e084c32985e282830aa42ca842b024e171a045c47f005a002c28a814103ee02ec045802c828300b400581138a2a01dc2668140819f0aec15982d1118901166748045197d02ee111824e81733bd41d740b38a2a094412c84cd0445022e13c83d2810f02e42c2407784460942016c09b0522022c0168431010e002c28a85730166160403b8565046902ce016809b03660c9422184488117026c043802d011610c41a38337096d022e04580b3005a10c408586348167056c016408b813600b404584df068d022e04d802d010e002c1a382cb06760cb404584310496184c0188dbd0332042c0c040778aca0384155814d023e06fa016c51501661a9c257805d0ae601dc043800b03f6009c016858103720382059c077078a15cc28a8077048a02ca053c15f014e044a059cdd70ae6145403b8087013616040598567002204fc105867b036d02ce28a85730b02158c12c81750176160203bc179019e026c28a8573016612bc3538317066e0cec09f814303f6009c01684fb029e16941f285bb00ee18ba0a7c291029e0af46d9869d127a076416682b51b722274246889a829f36cc34f814f03bd02ce04d80b3052105d66fe8662829f053c216853f058211f20a7c3c7029e0f1c15a839511c1053e1ca8962819f033c04d82908177370c05d40db811e036a067c09b019e11da0a4c01103e237e42e040cf8292026c00585150166)))) (q (q (q (ReplayFast.packedGroup 6 0x77400a803b0a922b141de83bb15820dac2f9403b83ba00540578277004e024c0038241004208dc20682d7072205841568549054a00ec62483bd188900ee1db8393185d00560038093048200842b98665004e16b42ab8279002a152401d8abb055a36341e080410332067414040418aaa154471984f3016d00ee2a48ac50482155455385510a2200ec55b84f309ca1dac018403b958a16b42ab81990336067454b828115622b042d984631469005611b80cb081a001c049824100420e4400a8ab50a92010456282ad15760c2403885d31c1a0de455b40158722001c04982410042009c012827904ee08dc2a282ad015a0e4c5e98549185e1444130803b0102018403882d70ba60584312838907160e34152822b05d630ac00a849305cd02b601d808100c215d45ed85491892098403882d70ba605841c6810103062ba40e883cb0055024e003802700c209e413b8519046e094454f8081019600ec0ee807105ae174c0b08549054a2e9c5d183bd15fe06541c6826704ca2e445c1819b00d6377202bc053022100ae2ba82708053015c2b985750125001e014824704862e1c04480270a92001c0ee8ba704c22e641dd802a8053091c044802704f202b405781dd005200ae5ca8549174e15542a88545173213cc183837909ca00ac327806b069a17cc29e8ba30b660be45c84029811215cc2ba8057074e028c1a280290749009e13b802701a2032c5ac8edb153502f602d811081270c3405e40278a9215542a884f303ba1524030802700d6194c10c865b174e00d40e98b8701262e642728840812715245d38261010a08dc1e082ad00622e740c18511076e3a4a013c00703ba152401580b70126009c00c85ec816f0cf442040938a920774003802b048209dc76d802107820ab401881830ae2024c6178ac51892080c1c9803d0a02213a049c03d00c2139c5518bab177a077c130854e807b1fec15a881e805715cc2ba8ba717062e54273887d1082215c1e083231099001e0ee85490ae615542a8802b09e600f410c8383174e2e645c18265000d00f62b98575003e04f2018c57304f214646e38ddd011219a2015c1dd0a3208dc1c883c1074e0c74120840d153d00962b9857104f209dc00e80eb043e051401e80f3004a0aa408f8103051a00ac57f8b3116b2063416780d11b2217640ee81df0cae2a7c5ca83a7014500ae019801d0ae615d40158145007e09dc2b8802505520a3401e8103023e03cc2b9821f003a09e401880b7012500c606880cb1536028c1e08030816f15c40a285730aea02dc06783cb09aa2154441844110e9033e2b98658816f09dc2b8802505520a3401e812701e605145a881dd164213f40f54093968e148c58a40318ae62d6432c8b6e804b0d2401e80f3167e15cc10f8b8d006201fc0d18025181100ae0e383c1068500960a28025005600c401e8573043e2e340798b3f00fe163c5b380d1161a03ac05b85d31c02024c5ff407f961a15442ac829b17f2085c5d881d500fd00f60a2806d0ae6087c07585590ae2155c13b8349030603e40cc813105520a340678ad515fe2d6401e811506ab03441a7cd910bb20d2e0ee8070819f00c41a485590aae03e40cf855104ee15c40a2806d033204c415482a10432138c14681a101d600fc2a481dd019e174c03a40cf830618f4700838b022a2ca458880cf16490d26012802b1b8d02de0ee81ea81570a3405b80ab0326172460c829517810d1e2b88348865b09b412cc571065a096421b8878865b15c42ba84330876216a18fcb8d17fa30345ff8bb1060e003a0a2c279028a0c7a125c419082a2c92114c12301f1072e58c8c35049609b20a2c01d00fa15cc01885550aa215d42ab8549028a0f2c1e0837509e6086421581cb162a3084613833d0451072e2a88557085615542798573043e15c42ba832d15fe2e845cc833d0832072c12a832313fd0cb62aa855109e61354196833d867a139c2748c3c867b2f1c2728bb8865b15cc43e431f84ee09e42b9821f01d600c452f8325051a294c2a481dd15160c7c52d8187022a1804367832d0432298c273869a865b15542a884f2863f0c942b9821f14be00740198575063e0d0c53b84d508ad0c7e012802b0aa215642c783a50536047c18f43258ae20aa4537431f8ab2155c17d819901f10bee1e581d085ef15442ac82a084e309c441d41dd84ee077417b835b0aaa15442ac85190a9213cc17d8c2106c60d9c6138a77025e09bc181829c85f715542a8854909e609dc0ee82f706b615cc2ba851909d60cf46e183a7078a0c0c18e808d06b615442ac85710aea155c150859f087e0bea18ec5730aea094401084a28607196c329825085f70d6c2a885710aea155c2158359186a0d9c541401b8ab215c42ba855708be10fc00d859f0c390bde2b882a917fe2ff41b38dc314dd07761b6857104ee0d7c0ee82a917fd07761b4835f06b615542a885590a3229ec61a8549025e077413784f3053a196c1284021806a008418f42ed9e0e0942175c26109610b2e15f82b30f410a7e2a080b4852f0f6c21b83fa8523022404685a0835b15840d642138a3611a20cbc51d0c5503962d6820d01ca14242a885590ae2163c17d8e33032d083e0ea820e83bb15cc027820103ba07f42d5826f0426093a12cc57510a503764f780fd0f7d02f61d08344805f03741d385fc802f) (ReplayFast.packedGroup 6 0x299c0b881d7004e295a00cc51905d9004e00485550aa214640098549003213cc18140198246370c5728aed0ae215cc2a88557048e09bc56a83cb04b21354215825508aa2892009c1230ae209dc00482a9052a08dc00b8b210026306403180ed00e6090c123826f0bf62f7c5d08e6b010a075c12f822b008e0b64182854907820ab462785111881005e2aa85510a321524279830304de0f2c19640158ae607fa004c0070012298c00a8bc1160609b420c8bb8802b04bc5d84009846e002400a8017003204bc58685f1024a04bc56f4019825e2ab200bc015001209dc11b80170aa215641a3801302460a7200bc1dd002a15242a880690ab200c406180170542038c0e5824b04d9005e2a8855509f202dc19e827e802b002400385510ab209dc11b832514a629ec525829d030e17c452781271506106408c86030ca215240ee831b1515004e55f8b210be22bb2004c5490aaa07742ac8247048607b400382770012370c009831e801300242a8855509f215c42a28a5f14a6299c5458a7b03aa061c04283bb09da02dc0dc8833111612e41e581ab0a25004e04480250b5a15542ab827900d2012c13781231b8600dc1e083150062028c2fb8dd6801309741328be4800f005c068801304ee15c41548009052a0a3400a8243000e00940ee81eb0ba638047058019041e0b4c2748bd6803315d45818073059e2b5c59a817100ad005e00982770ae20aa4004829500420a3400a8243000e00fc5b08b5d05a6382c2e980188013008413b857100260aa41468007007e005c093800916d62b4457d819301da04546c885d90031002601580130ae209dc01d8b1104be0624068800703ae02142ac855105520a840358015007e08dc0ee81eb0ba61754004862505ba0c640fa803115ee13540d08b15164a00a41da8b1c80770344003802b03ae004c00b8127007e08dc01d8ae104be07740f585d30baa189416e8eef056a07ca01dc0d1000e09dc2b8801305520a3401f834f00e500ae13b857100260aa400b812700420a3400a8243000e00fc5838adb16c20d540394017804209dc2b8801305520a3400a8243000e00fc03680250aea04cc02b8171002e0054036857104ee004c0108007055204cc2ba802500ae05c4146823703ae00ec068802a80772dac57d8027165900ae00a806d0ae209dc0098021000e0aa40998575004a015c0b8828d007e00ac5888523168500ae00381d7002a01b42b88277002600840998575004a015c0b882a9051a08dc0158b2116a2009e01382ce8057001c0eb801500da00840998575004a015c0b8803f046e00ac57b83190c523a2c1a5402b831200540368021026615d4012805702c2001c01f83210312001c13b857100260aa4146803f095609641a78118804309dc2b88013055200541218089000e00942a8855904f208dc08f8021037a0714015803b1c660a8201dc5750316163a015cadb159200ac0a78acc8057075c14682cf0bf6180473586cf063200ea010c0130ae209dc096811f05520a3400a8243000e09e411b802115da2b6c564825903ae00ac0b0816f159a0b3c041860105621b3c01dcae1052a0b4c56b402b841a0d5c0c1819b159a046457080278bf639ac18c4021802615c413b812d05520a3400a8243000e00fc0308279046e0cb45ef8b21010a075c07680ab022a17ec73582d9004208341ab819b16a20c6460c4021860a15cc2ba809d013e0d1461383071869004e2ba8025002a008401382430112001c13c8277046e2f340eb8adf005605840b781b5167e03bc01d8bf90632004c2d3403b8aa215641708e33053900ae2ba8025002a00840138adf000e01b413c8277026e13040ee81d106ae00ac0cd8b3f078201fc00f80a2804f05cc02b402196ce0344003801504862f340eb803f04f208dc39285d505ba07d40f980270042058401d8171167e061415d806e80770a2c56f402789aa0e9c5fe40218bfa13545fe401983ba01d200bcb39160e2d840688522802b077428c800703de0944012857504f209dc11b8015002e0084088801900b6009c06582d703be174c01d85a3011a05940408b6e811b02045a3403b819601842a4803b010315cc26a80719062010615d87f8807702046088c2f16de06241338165071a2d1c1de80a91855009e2b98ab509aa20c415f877a804300fc2d6857102c205f416b8a9b01a201c42e985d91c020bbc77a8ab1031206bc55684ab0552049c1468abf1526096408c4017811a048408f80210336009c0b081c505ae2afc12c8016804f15d408880190d1900862a885590536073c5868aad17f22ec4065828f04c500560ee8061004a09e413b8237002a2a3c2a4808101960b5c0ef8af302c2174c0108ad1054a2bbc1de8027159a06441c6826705f22b82013c2a50b460d5c1b283cb109100860b0808102ca2b342d18ae10312099c1c68607077a2ba407f8aee802b077428c800703de09442b8827904ee08dc00a82a9004216b40c080270a9215542a8851909e60c0c17b819f02c60cf43be40278a32001c0f782510aea09e40c58ddc804309dc2b882a90a9215542a88519025a00842798303016e15cc2ba83cb0782154c072402183363c1c17b4015955a0b5c0b0816b02d200ac5b38b3f03320bea003c0070126090401085730aea146400a831d00ba0f041a240158ae6024c3328007004e)) (q (ReplayFast.packedGroup 6 0x6840ce80c10302020c10a8223068211e400b85c300aa012a07ec4a70952031c22c81cd02e103460688244815b05bc0b980150d060f3c09e811c80630f3c0634015868205bc0b983cb0062010c07e8593051a1a0c1e083cf018e060c1d58ef5058e14cc00a852108f2057c279403182de05cc1e583c10d060f3c063828d008603f401881150316166434f86a50cbe0e04084886b1072217443d8297096606a405682b50f3504260b78173008603f41e583c10d060f3c063828d006204540c1818b019a04b4084848f06a104b626b8350819b0334415411582a60692018c183075600560c585990d3a199c34f866d0cbe0454018812d0872005442c884b0416282a096c0970922123c3264031806205e442f41158316166434e893d031e003425e84d70c9a025a084c5990d3a199c34f865f01aa005614b83db1b36052c20e841f022a364c00a40fd879603be07788510876214a05ecef50449010e341844d025a0924021867507de0fac00584a5042a067407e807902660ddc08480bc831f21ac4158533059a205a0c6c5330755062e2bc857d10d506262688569099e02741554055849a01541274187907a10dc41d417381860acc0b9417f82fe21220b9c2bb02e506166fa81be83031a0c2d5854d1522001c6fd417f8a1622120bec50b088621520bcc57902d505d62d7854c80b301641184173919a142c46b416f82de165c142850700a504b63418249093a04b20b8c4730986126c096416f8b2e207415a8284809705f4025863e82d7123421c4125824a2042007c30b001d046615a881081bb23e44fc80dd1b4903de08c80f68153046405440ff823203fa07ec11901f9016608c8058813b046404e40b7823202da057c119015d01ce08c8072812704640494075823201d2026c1190099008608c802080bf046402f416982321a020b3c1190c19059608c8e3482c704641d240db8232036a0a3c119028d058608c865482af0464109414f82321a1a0a2c1190a5504fe08c8dc681b3046406c413d82321672097c11904f5031e08c80c6825b04641e64037823200da095c11907cd04a608c83e882430b2c3d982c311bd047e090811e824b0ad43f64121856e0ad444c411f91520b04466411b8a02210208cc5b90dad01960518064821f0ecc0ab410d886e05d2080c56b0ac2159c2b6869709f1026628d809881c713340ed82ae812f122c0718910812b02542a38097110102564498095108d027e2be809e81e3370c0ed80f1043103fe04e823881ef16942b783f301ed03f602183ed073903de1f8803681e3076c027820109920762054c569015103be21b844110c103b607b810081cf0eb42fe405580aa0802069c0d3031a061c0c98d1a81a7034c0c2818f1a05034e0f18cfe8003095c069800102f10396069844f0bd5038e48c84911215037e1f58428816f147405b80490d0d03462b0856b09e9033e06f81b6819718243fd40c5855204d205bc0b704d5030e25a8830816f18340fc8268815f012429740ad91ba1ec407e89888157366405e40a981f2017a053c3710ce9027e2bf857912910276082810d006d01ae23a806a8127039c29d40438b22010a037c45300dd004e11b8012811b384c053408984ee05fa043c447047902162c881668103165c04040838ac6156c27940778a3201da040c579010d01fe28583f480b301646d84075833e377200ac35f002901ce087810700bd019628c827700ae0192037c10d00db0ccc11c406b81ae079c0e4406988f60312033cdc30265018e09f8100804f009c14e406185c6354202bc1fd0402146478a4053856a208a026c56b05120a1c34382fe809705f4029817a808f146411d4043889a10aa00bc519002d00fe02c804f026d0086149821510fe08d41c28020807709dc17e402b80d600aa018c98d056a242a016c48305560dc4103402b83b60082014c43b0882271a00cc5110031009e0f28218804b13bc016402186220ff200dc35308da143a00cc26104560dec29c40178a2e1a2a009c009056e0af4465400985760b0415a88a6800f001c004801314b6005c0968a8314a609b420c8a7a802f001c5378013801215c413b801305522d9c00b812b068d005e13b857100260aa40048b67161a01a4136841718120674018401380d200242a88559002604a40978b7915f6005c136841705422df40d18030802701a40048b670aa2156414d819b00610026003827700120a341928013024a0d1c2b882a9161a15542a885570a9230345ff84f30459004e13b800700120a341928571055208dc56f8013155a010c2f08e550a92370c0ee8c0d17fa2ffc00ac30706f1004e13b8009051a001c192826f07960cb41ba8346801307742a48013001201ac00385550aa215642ab82790a3213cc32983030cb6086410e8089003e074c00c829b0b3e005421783cb00fa2a2c5298a7b150e139420d89f4803304bc0938a5314f6019c52f8a67149e011c04280ed00e617ec16c8307061629dc0148a7e802b01ac14a801b06ea29ba009c00900d6069c01285550aa215642ba82790a32004c00c8549026a013403e8111002a0f0414884f30606086410e8171006a0a6c156859f161a2cfc6068bff1806302407884e5023500660d38138802700240d38007004a15cc2b8827705520a540098a53026629cc11f8a5f003215d411b824300ae) (ReplayFast.packedGroup 6 0x9c0058017005200843418085016e014404085990d4a0e0418b808710a2214c23385dc810f166434f865f1b36033203dc02f049d01462ca844d02b5009e01086830016021405b8033002e00a41e0804d0a2a15cc13585690ac6157402882ad004e01ec04380f903d20a840cf8e031b6a02f2043c12702460dda03dc00b0a2a09ac2b4845d091201ea013c5790af6009c15d891c80f710e41a8407588ba1a0c07c8037034201ec04880f1054204fc03a824e810b005c189407f86520cd43418573089a01dc03184d9028e0dcc1248d79026501de28a80a7055d00de22e844d054a04ca00bc2a30016008401480370d06005c14c404387362172014c021001614543448593090202a4341807f0052058c021814f01c61aa2021c103026500a60058021010a044c02180770052021c04640a981e21aa2046c00b02260352043c441057e021a014c02913a210dc4e440778016008428a86890d0601342c9857309920cd4046804901ee044c02180af010a01fc2408329015202b41ec80770a4202d2056c16902ba08a40f840a9853a03c40f880f5026d02360058021010a0c4a043c3f70f81021628a8689066a1204341804d05460f3c01d803103f60b7c071824480ff0084005851506e21a2203bc31700ee009c15d8907021a243a03bcdb3001a1a7c318839a804f1eec16188f480430084013859700ee002a03ec2c30ef900fe211824e80570b1c17a80e8804f00ac01085970016000c013803e80cf023c341826b0ad2133407f403f854600ec28a8573007e014417f82af0126050c2038645015101462b58066807f1454151803b015a09a404580ab00a204da013c00b0a2a0084151803b007e165c013845e80f31a0c13482af0676059a013c2a30a2a15cc01381430152156c2ae80b105fd009e2b98269055e10042b1856b004d00fe151804b0ad600fa01bc515006d019e2ae80a8807f050c157402b807e370c2cb800b000600840158515011a00fc19c807d00ce02e4341832b02c2117c099865300f2157c150819b010901e603e82a30b2e002c001802100561454046803f0672019c05c845f02660d6403c8db30d4a0e0434f865f034e0e5c1d182a504e612cc03f8086817303b405c406780fa1a0c005803f06560ce40b0859700561454046845f0042000c15781570ad202e407c80670d06066404240b980f2020407d812306ba165c1ac8db30d3e197c18b845f072e17fc25083ff073602e421c808680fb1a0c005803f06560ce40b080210056165c28a808d08be000c06380bb0a2a1a0c0b080c70126145404680630092033c09c807d01e203042c340cf8432171414c40c78ae60abc2b48563004f157401340bb8b2e002c001803b00561454046845f015b018c049c137019e04d201dc2270d06024c01d40a9806e0a7201fc0210056002c28a826b0aba15ac2b185690b2e02341ac845f000615cc01f80a9079201f2054c0270546026605d8120807f00ac00585150412165c046845f000607e41898209054600fa046c683011e0cdc04c826b099a0272043c0dd13dd00ae010800b0b2e00ac03bc0030242141403b877c810b0f24063407f8a0a21da03cc1b1109100ae015833906560a8c28a868302c2012e2f3803781c60862015c2a30a2a082413581e10ad60842010c5970016000c28a84af09020084015805d0992164c3418079011e13e40b08215009600dc095809d02ba03e203cc05d0b260cfc187845f06b21aa407881f10732125c14981368057002c25780210b26132427c84810b2e0cdc1ac845f00f100862c9800b099212bc240805d0a2a15cc3418021011e0f8c2238233028e058429b81a300fd00862cb800b0056164c26484af0902017400185150ae61a0c21a833f061e021470780f1004219c421f80ab03f604c40ce80d9028a093a015c6830ae612bc24084c900ba0cac0b0807f072e370c1d3802b011a0614002402b8992164c2b986830bde00ac354407f8b26187401082a080f303c40f883a309fd01ae15d87fa801701ac005807180e2140401e4077857e20ca039c44110a901be28085130882215a036c06d110901ae0b7868300de005c035406f8016017a036c5011119017e03f811b00fe20fa005c00b00da0b7c0b782a30d06017a036c00b00d70a8c0b7803b0059017e0978da1018d00c634180c6805b00b415a82c10fa100b63f482b70f99005e16f8030802b1dfc1618802801705cc0b7802d00161a0c00b400b82de05cc00a802d00de114c34183c1012601ac6eb800b042a13bc14a8077027204d40958dc3062a0272005c02d0d0605bc0b980150062067c2298077001606b402f810500d901be172819b08a6164c34184f7052a04e409a8079020a017c279402d82e600540b780870d0600b408e821508a60f2c01884a103420f9423a827d01ae18d4037810501b500b60b9801502de00b42298683078201ac6eb8011023a08542778077025601cc025407788a601e41998376805b05bc0b9801501520304068821508a6164c34184f30ad2133c0c4802d00de03fc0ba80e7040201da054c683006101ce193831480db15a403680a8805b15a4039802c809715d40958168802f068c0184015802a12240b781730086005c290804a80ef01dc6fd404b83160f2c077800d087221ea00bc16f02e6010c00a83cb09420f0434180ad01fa))) (q (q (ReplayFast.packedGroup 6 0x4c2cb82a907820f3c271854506b6351411b802904a6073c0488001800234da003c039002a00b400180050d06001c05b8049001e05040e181030c16150c174819f042e0294354400f802a001c0078003000a165c1548053005a13fc2a480490d0602dc1e7851900620544111824f02ee004417f8dc306e204ea008c5690ad603e2007c02d000e01240028003002a1a0c05b8033055a0f2c2cb82a90022086c00d813f003a003c76d8614801f0d6c1fc83711aba35846b28d39001e34d200ec0050b2e1a0c01380ee8023014c024857307960d6c00284e3099212bc2408dc306e20404094856f0b2200442a4802501de35746b08cc71a8e043c69c4011800a0162003c003079600540168519000a001c0a0803b0386182c2a182e9003a02240f78f3b002200ac020885d104e15fc2cc869f0cfe0ad43fe891b019223fa00ec02d002a001401d81c30c16050429085190442073c008802b0082209c2bf85990d3e1a1415a87fd098a246a003c00700e1006e01685190a99001e0028003079600b400a801d000e152404185c308f200bc0778059003500be2c8803e8037375c2718597000a0aa4001854506b6004c1718061008a353c6998371076e35346a5830b09aa006a00ec003005a007429083cb0a3200bc02280ef0b22011c2688494808f088c02a404580260632017c003005a0f2c28c8005049a073c0088597000a0aa40168519049a073c00184e3046e15141ad801305c601846a28d3706ea00060008cbe803b0f2c28c8005003a018c077401d8a8a14640028597055200bc00e823700260b8c0308d45197e35541b8825b01ca352a017c005049a073c27b401d81e213da00ac003079e0d04001802d003a0f2c077804d0029007600183cb000a000c01680470d0602dc00e800d005e165c154844d0092086c07584d3082615141ad82e3008a04fc0e880c506ba034c0288d0b022e180410282f30a1d014600282e305aa20e402d82f0808b0014001802d005e011c28c8683016e0074171844d008a00cc29383c10146093c2b98051090e170a006c049042e0032023c02d000600142cb802f0552019c292806d0796017c00280470b321a7449e863b00d2140402e880a80d301ac02f4061800a004c0304067889a00c433883ef0252092400f819d02221082031c40909ee13440e78054805f14640a083cb0782150c2268031005e19c4243855705b5009e0818163089a031200bc5150d06120c0a48331004e15a400b816680bf20c4280883280bb0b441d4853109ce0a0c3fe405b90f6110442e40538ac606fc6e182fe808f01bc039804680a30fac24f8426808f144c43a4041800a203201fc54908d613ca01cc3c1000500be2c8849f089a037a009c0050592001416a4011886203bc2c8867509f100362c886a8800700440068003002500a601f824c802700a400880128053004400680290007165c001801100bd00a600880cb0022141403e401387ae032a008c12500221434029851e8023004c341802d0a3200bc23d80110092023c0138028802300b40178041002611ec28c85750d06011c2d883d108de004409e8068805f00b401c802f00261204257800505c608d42cb82a90a32023c0248683013a065c2018092805f00e4017802c8083142c0204039805a004c023850b00a221d40bf886d0afe11140b540138026147c08c850d00a5004e01c80130b2e000c1a040599b9613da01cc02d002600be25785970006145413b802f008a093a009c17f002605f409240138026165c04a8039009a010602080c280a30014405404d8a321a0c01d827700560c040dd81648073142c0924013823e142c3ef82c10ff1002e00580388013002400981b3112d002e15d800a807b1fc415a881480731fec28187fe801720dc2818832800b001400580218042140c01e402180a61ffa006c00d0b2e0284422400d8a1a1414444400b80160a7c002c00d0796003400585150d06001423d808f004e008402480298256027405f4027803a0cec01480788043165c00580030042009c3bc82c50fa900a604785730d0609ac2b485630aba0162010c593095e1204264805d02d9001601685970016000c01485150c8600341e8802d0b2e002c00183c5005200e428a804904320c3c2b9804d036e070400285bf1b02175c2128021013202ac09940218042061a026c00d0d0600b409f800b078a14542b98269055e022c6e1856300b606f42eb813280730a8c01d40298016145402484af044601ec00585490169009e28287e1058a1df2010c505087a219200bc107040d003601380210016003419884c6801b00e400b80270052002c01083c10d0600b405b803302aa0eac077800d056a206c00680810099003604085990d3a24f43fe8097001a0dbc24c8411059a2362026c2b50b321a7449e82bb1dce12fc24c896e809720bc15d87f68073009c005802107821a0c0268595089a00b405b803302aa0fbc08180b2804f00840058515004e00de198845300cd009e01380ef004e10c4014800b00421a0c02685730b2a014401b8335065213640a3807f016e194c1f78425075e068c29b4037801600841e08029002e009c21880510a2a1a0c026804b0b2a15cc13585690ac6132c6c582ad006e02dc0f48075075e03cc2a181a3007204fc0ba40378b2a018c0fb803680a3145403b8268804f) (ReplayFast.packedGroup 3 0x197c6cd82bb10550046000816e801f116423f81c509860efc011817b034204cc76f81970135001e00382c3056a1dda003c77505721fa2000c001005a003c0008003000e004400b8070802300040168341001f150c0a04001800600b400380010906003c2b2810a801f14642e6400180060f3c1e08007005a1464070800104ee011c00f80648003000c1e0802d09c608dc2a280050b2e0aa400982e3000215246aa84f7039e085c6a1803503a60ab46a783b700310006002802d05c6001c28c800301c2004c2cb82a907820f3c271835b001e108c6a28519046e15140148057039e013c000400f800a00b417185190006)) (q (ReplayFast.packedGroup 2 0xca40aa8317029a002c01e400f8206003a005c013056a208440d8813102e002c40c40138fe61ff43fb87ef0fea002e1be8158801300440008003000a1a0c2cb80090a3a00dc003800b09920cbc0068689015e0ca40aa8103002611640e280c48027002c3448317000a012c077809f0b3210e434f8043012e) (ReplayFast.packedGroup 1 0x5830006001415a800110490016000880080070a9c13a822e80030004010800500060044004802d001a1a0c28e84c9015e001c007832f0d12))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29116 : (runProg 6 (evenMask 217) (s29116,get4 s29116 0) p29116).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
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
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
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
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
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
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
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
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  intro h20 h28 h30 h52 h64 h75 h76 h84 h87 h90 h93 h99 h103 h104 h116 h117 h127 h128
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u94 := (R u30 Z1500 30)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have good : Claims4 f s29116 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z5086 u20 20) u84 84) u90 90),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5752 u127 127),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z2164,(R (R Z6544 u28 28) u99 99),Z2164,Z2164⟩,Z3428⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5180 u20 20) u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1233 u84 84) u87 87),Z6008,(R (R Z1233 u84 84) u87 87),(R (R Z1233 u84 84) u87 87)⟩,⟨(R u126 Z2391 126),(R Z6760 u75 75),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3799⟩,⟨⟨(R Z462 u12 12),(R Z5375 u90 90),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z6180 u75 75),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u52 Z2668 52),(R Z7179 u75 75),(R u52 Z2668 52),(R u52 Z2668 52)⟩,(R Z4278 u90 90)⟩,⟨⟨(R Z704 u94 94),(R (R Z5538 u93 93) u117 117),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1888,Z6348,Z1888,Z1888⟩,(R u57 Z3029 57),(R Z4921 u90 90)⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R (R (R Z5111 u20 20) u84 84) u93 93) u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1023,(R Z5801 u127 127),Z1023,Z1023⟩,⟨Z2216,(R Z6602 u99 99),Z2216,Z2216⟩,Z3505⟩,⟨⟨Z294,(R Z5206 u90 90),Z294,Z294⟩,⟨(R Z1393 u75 75),Z6048,(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨(R (R Z2448 u103 103) u127 127),Z6800,(R (R Z2448 u103 103) u127 127),(R (R Z2448 u103 103) u127 127)⟩,Z3860⟩,⟨⟨(R u76 Z585 76),(R Z5420 u93 93),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1726,(R Z6218 u75 75),Z1726,Z1726⟩,⟨Z2825,(R Z7370 u99 99),Z2825,Z2825⟩,(R (R Z4405 u93 93) u117 117)⟩,⟨⟨(R u71 Z746 71),(R Z5570 u93 93),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1957,Z6386,Z1957,Z1957⟩,(R Z3120 u128 128),(R Z4967 u93 93)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5133 u20 20) u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1103,(R Z5853 u117 117),Z1103,Z1103⟩,⟨Z2254,Z6658,Z2254,Z2254⟩,Z3610⟩,⟨⟨(R u71 Z320 71),(R Z5246 u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u62 (R u30 Z1518 30) 62),Z6090,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R u104 Z2498 104),(R Z6840 u28 28),(R u104 Z2498 104),(R u104 Z2498 104)⟩,Z4086⟩,⟨⟨Z606,Z5468,Z606,Z606⟩,⟨Z1761,(R Z6256 u28 28),Z1761,Z1761⟩,⟨(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127),Z7627,(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127),(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127)⟩,Z4554⟩,⟨⟨(R u76 Z795 76),(R Z5597 u127 127),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u104 Z2068 104),Z6434,(R u104 Z2068 104),(R u104 Z2068 104)⟩,Z3320,Z5014⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5158 u20 20) u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1145 7),Z5976,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2295,(R Z6724 u99 99),Z2295,Z2295⟩,Z3710⟩,⟨⟨(R u71 Z366 71),(R Z5341 u90 90),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1600 u87 87) u93 93),Z6134,(R (R Z1600 u87 87) u93 93),(R (R Z1600 u87 87) u93 93)⟩,⟨(R Z2612 u116 116),(R (R Z6910 u75 75) u99 99),(R Z2612 u116 116),(R Z2612 u116 116)⟩,(R (R Z4142 u20 20) u84 84)⟩,⟨⟨Z652,(R Z5509 u93 93),Z652,Z652⟩,⟨Z1822,Z6302,Z1822,Z1822⟩,⟨(R u121 Z2957 121),(R Z7755 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4648 u127 127)⟩,⟨⟨(R u65 Z847 65),Z5644,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u57 Z2099 57),Z6480,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3375,(R (R Z5068 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5094 u20 20) u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z928,Z5759,Z928,Z928⟩,⟨Z2183,(R Z6558 u28 28),Z2183,Z2183⟩,Z3445⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5184 u20 20) u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u121 Z1277 121),Z6020,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2401,Z6780,Z2401,Z2401⟩,Z3820⟩,⟨⟨(R u76 Z477 76),(R Z5382 u90 90),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u1 Z1666 1),(R Z6188 u75 75),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u52 Z2678 52),(R Z7224 u75 75),(R u52 Z2678 52),(R u52 Z2678 52)⟩,Z4319⟩,⟨⟨(R u7 Z713 7),(R (R Z5550 u93 93) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1920 u103 103) u117 117),Z6356,(R (R Z1920 u103 103) u117 117),(R (R Z1920 u103 103) u117 117)⟩,(R u57 Z3033 57),Z4929⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z5115 u20 20) u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1044,(R Z5810 u127 127),Z1044,Z1044⟩,⟨(R Z2238 u75 75),Z6616,(R Z2238 u75 75),(R Z2238 u75 75)⟩,Z3521⟩,⟨⟨(R u7 Z303 7),(R Z5223 u93 93),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R (R Z1442 u84 84) u90 90),Z6056,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R (R Z2453 u103 103) u127 127),(R Z6811 u99 99),(R (R Z2453 u103 103) u127 127),(R (R Z2453 u103 103) u127 127)⟩,Z3868⟩,⟨⟨(R u76 Z589 76),(R Z5426 u93 93),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1741,(R Z6230 u75 75),Z1741,Z1741⟩,⟨Z2829,(R Z7437 u99 99),Z2829,Z2829⟩,Z4422⟩,⟨⟨Z774,(R (R Z5577 u93 93) u117 117),Z774,Z774⟩,⟨(R u104 Z1965 104),Z6400,(R u104 Z1965 104),(R u104 Z1965 104)⟩,(R u126 Z3198 126),(R Z4971 u93 93)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z5137 u20 20) u84 84) u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1118,(R (R Z5871 u117 117) u127 127),Z1118,Z1118⟩,⟨Z2274,Z6670,Z2274,Z2274⟩,Z3644⟩,⟨⟨Z334,(R Z5322 u90 90),Z334,Z334⟩,⟨Z1554,(R Z6102 u75 75),Z1554,Z1554⟩,⟨(R u121 Z2535 121),(R Z6845 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z4098⟩,⟨⟨Z620,(R Z5480 u127 127),Z620,Z620⟩,⟨Z1767,Z6264,Z1767,Z1767⟩,⟨(R u104 Z2914 104),(R Z7714 u99 99),(R u104 Z2914 104),(R u104 Z2914 104)⟩,Z4582⟩,⟨⟨Z799,Z5610,Z799,Z799⟩,⟨(R u104 Z2072 104),Z6448,(R u104 Z2072 104),(R u104 Z2072 104)⟩,Z3325,(R Z5047 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5163 u20 20) u84 84),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1182,Z5984,Z1182,Z1182⟩,⟨Z2336,(R Z6731 u75 75),Z2336,Z2336⟩,Z3719⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z5345 u90 90),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R (R (R Z1605 u87 87) u93 93) u127 127),Z6146,(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R (R Z1605 u87 87) u93 93) u127 127)⟩,⟨(R u52 Z2623 52),(R Z6992 u28 28),(R u52 Z2623 52),(R u52 Z2623 52)⟩,(R (R Z4160 u20 20) u84 84)⟩,⟨⟨Z657,(R Z5513 u93 93),Z657,Z657⟩,⟨(R u52 Z1832 52),(R Z6312 u28 28),(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R u121 Z2961 121),(R Z7778 u99 99),(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4674⟩,⟨⟨(R u65 Z854 65),(R Z5651 u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u121 Z2119 121),(R Z6496 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3384,(R (R (R (R Z5074 u20 20) u84 84) u90 90) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z5103 u20 20) u84 84) u93 93),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z942 u20 20),Z5774,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z2188,Z6570,Z2188,Z2188⟩,Z3470⟩,⟨⟨Z247,(R (R (R (R Z5189 u20 20) u84 84) u117 117) u127 127),Z247,Z247⟩,⟨(R Z1363 u28 28),Z6032,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2413,Z6785,Z2413,Z2413⟩,Z3824⟩,⟨⟨(R Z491 u90 90),(R Z5390 u90 90),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u65 Z1695 65),(R Z6198 u75 75),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2735,(R (R Z7254 u28 28) u75 75),Z2735,Z2735⟩,Z4342⟩,⟨⟨(R u7 Z720 7),(R (R Z5555 u93 93) u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1924,Z6366,Z1924,Z1924⟩,(R u121 Z3058 121),(R Z4939 u90 90)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5121 u20 20) u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R (R Z1073 u87 87) u93 93) u117 117),(R Z5831 u127 127),(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,⟨Z2242,Z6628,Z2242,Z2242⟩,Z3545⟩,⟨⟨(R u7 Z308 7),(R Z5228 u93 93),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1461,Z6066,Z1461,Z1461⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6822 u99 99),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3882⟩,⟨⟨(R u76 (R Z593 u75 75) 76),Z5433,(R u76 (R Z593 u75 75) 76),(R u76 (R Z593 u75 75) 76)⟩,⟨Z1752,Z6238,Z1752,Z1752⟩,⟨Z2836,(R Z7468 u99 99),Z2836,Z2836⟩,Z4470⟩,⟨⟨Z782,(R (R Z5581 u93 93) u117 117),Z782,Z782⟩,⟨Z1975,(R Z6410 u28 28),Z1975,Z1975⟩,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R Z4978 u93 93) u127 127)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5148 u20 20) u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1127 u94 94),Z5960,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u76 Z2281 76),Z6700,(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3651⟩,⟨⟨(R u7 Z339 7),(R (R Z5330 u90 90) u93 93),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1560,Z6110,Z1560,Z1560⟩,⟨(R u121 Z2548 121),Z6859,(R u121 Z2548 121),(R u121 Z2548 121)⟩,(R (R Z4122 u20 20) u84 84)⟩,⟨⟨Z626,Z5489,Z626,Z626⟩,⟨Z1787,Z6278,Z1787,Z1787⟩,⟨(R u121 Z2949 121),(R Z7737 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4603⟩,⟨⟨Z808,Z5618,Z808,Z808⟩,⟨(R u104 Z2076 104),Z6460,(R u104 Z2076 104),(R u104 Z2076 104)⟩,Z3341,(R (R (R Z5059 u20 20) u84 84) u93 93)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R (R Z5168 u20 20) u84 84) u117 117),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1206,(R Z5992 u28 28),Z1206,Z1206⟩,⟨Z2347,Z6740,Z2347,Z2347⟩,Z3756⟩,⟨⟨(R u1 Z398 1),(R Z5349 u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1614,Z6160,Z1614,Z1614⟩,⟨Z2657,(R Z7018 u99 99),Z2657,Z2657⟩,(R (R Z4178 u20 20) u84 84)⟩,⟨⟨Z683,(R (R Z5517 u93 93) u117 117),Z683,Z683⟩,⟨(R u104 Z1855 104),Z6320,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7819 u99 99),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4707 u127 127)⟩,⟨⟨Z882,Z5670,Z882,Z882⟩,⟨(R u121 Z2126 121),Z6512,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3390,(R (R (R Z5078 u20 20) u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z5107 u20 20) u84 84) u93 93),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z966 u84 84) u87 87),(R Z5795 u127 127),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨Z2198,Z6586,Z2198,Z2198⟩,Z3498⟩,⟨⟨Z271,(R Z5196 u90 90),Z271,Z271⟩,⟨(R Z1388 u75 75),Z6040,(R Z1388 u75 75),(R Z1388 u75 75)⟩,⟨Z2428,Z6792,Z2428,Z2428⟩,Z3835⟩,⟨⟨(R Z518 u12 12),(R (R Z5402 u90 90) u127 127),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1713,(R (R Z6206 u75 75) u99 99),Z1713,Z1713⟩,⟨(R u126 Z2813 126),(R Z7287 u75 75),(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R Z4390 u93 93)⟩,⟨⟨(R u71 Z733 71),(R (R Z5562 u93 93) u117 117),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u104 Z1953 104),(R Z6374 u99 99),(R u104 Z1953 104),(R u104 Z1953 104)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z4947 u90 90)⟩⟩,⟨⟨⟨Z35,(R (R (R Z5126 u20 20) u84 84) u127 127),Z35,Z35⟩,⟨Z1077,(R Z5837 u127 127),Z1077,Z1077⟩,⟨Z2247,(R Z6642 u99 99),Z2247,Z2247⟩,Z3550⟩,⟨⟨(R u7 Z316 7),Z5236,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u62 (R u30 Z1510 30) 62),(R Z6076 u99 99),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨Z2487,(R Z6832 u99 99),Z2487,Z2487⟩,Z3935⟩,⟨⟨(R u76 (R Z597 u75 75) 76),(R Z5442 u127 127),(R u76 (R Z597 u75 75) 76),(R u76 (R Z597 u75 75) 76)⟩,⟨Z1757,Z6246,Z1757,Z1757⟩,⟨Z2848,(R Z7593 u28 28),Z2848,Z2848⟩,Z4490⟩,⟨⟨Z788,Z5588,Z788,Z788⟩,⟨(R u7 Z1995 7),(R Z6422 u99 99),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R (R Z3234 u61 61) u64 64),(R Z4987 u117 117)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z5153 u20 20) u84 84) u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1137 7),Z5968,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u76 Z2286 76),Z6718,(R u76 Z2286 76),(R u76 Z2286 76)⟩,Z3672⟩,⟨⟨(R u71 Z362 71),(R (R Z5335 u90 90) u93 93),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1577,Z6120,Z1577,Z1577⟩,⟨Z2596,(R Z6865 u99 99),Z2596,Z2596⟩,(R (R (R Z4128 u20 20) u84 84) u90 90)⟩,⟨⟨Z647,Z5501,Z647,Z647⟩,⟨Z1791,Z6294,Z1791,Z1791⟩,⟨(R u121 Z2953 121),(R Z7744 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4632⟩,⟨⟨(R u1 Z823 1),(R Z5631 u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z2083,(R Z6468 u99 99),Z2083,Z2083⟩,Z3355,(R (R Z5064 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u76 Z182 76),(R (R Z5176 u20 20) u84 84),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1224,Z6000,Z1224,Z1224⟩,⟨(R u126 Z2384 126),Z6745,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3760⟩,⟨⟨(R Z436 u75 75),(R Z5356 u90 90),(R Z436 u75 75),(R Z436 u75 75)⟩,⟨Z1640,(R Z6172 u75 75),Z1640,Z1640⟩,⟨(R (R Z2663 u99 99) u116 116),Z7148,(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩,Z4221⟩,⟨⟨(R Z699 u94 94),(R Z5529 u93 93),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1871,Z6334,Z1871,Z1871⟩,(R u57 Z3019 57),(R (R Z4909 u20 20) u84 84)⟩,⟨⟨Z909,Z5680,Z909,Z909⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z6534 u28 28),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3422,(R (R (R Z5082 u20 20) u84 84) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R (R Z5087 u20 20) u84 84) u90 90) u127 127),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z915 u90 90),Z5753,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z2173,(R Z6546 u28 28),Z2173,Z2173⟩,Z3430⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5181 u20 20) u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u57 Z1239 57),Z6014,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u126 Z2393 126),Z6764,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3800⟩,⟨⟨(R u76 Z467 76),(R Z5377 u90 90),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z6182 u75 75),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u52 Z2671 52),(R Z7193 u75 75),(R u52 Z2671 52),(R u52 Z2671 52)⟩,(R Z4286 u90 90)⟩,⟨⟨Z705,(R Z5540 u93 93),Z705,Z705⟩,⟨Z1893,Z6350,Z1893,Z1893⟩,(R u57 Z3030 57),(R Z4923 u93 93)⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R (R Z5112 u20 20) u84 84) u93 93),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1027,Z5802,Z1027,Z1027⟩,⟨Z2221,(R Z6604 u99 99),Z2221,Z2221⟩,Z3506⟩,⟨⟨Z295,(R (R Z5207 u90 90) u127 127),Z295,Z295⟩,⟨(R u76 Z1426 76),Z6050,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R Z2449 u103 103),Z6807,(R Z2449 u103 103),(R Z2449 u103 103)⟩,Z3861⟩,⟨⟨(R u76 Z586 76),(R Z5422 u93 93),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1729,(R Z6220 u75 75),Z1729,Z1729⟩,⟨Z2826,(R Z7404 u99 99),Z2826,Z2826⟩,(R (R Z4406 u93 93) u117 117)⟩,⟨⟨(R u71 Z751 71),(R (R Z5571 u93 93) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u104 Z1961 104),Z6390,(R u104 Z1961 104),(R u104 Z1961 104)⟩,(R (R Z3123 u116 116) u128 128),(R Z4968 u93 93)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z5134 u20 20) u84 84) u117 117),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1105,Z5855,Z1105,Z1105⟩,⟨Z2256,Z6660,Z2256,Z2256⟩,Z3613⟩,⟨⟨(R u71 Z324 71),(R Z5288 u117 117),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u62 (R u30 Z1519 30) 62),Z6092,(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R Z2503 u128 128),(R (R Z6841 u28 28) u99 99),(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z4090⟩,⟨⟨Z609,Z5473,Z609,Z609⟩,⟨Z1762,Z6258,Z1762,Z1762⟩,⟨(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127),(R Z7643 u28 28),(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127),(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127)⟩,Z4562⟩,⟨⟨(R u76 Z796 76),Z5606,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u104 Z2069 104),Z6436,(R u104 Z2069 104),(R u104 Z2069 104)⟩,Z3321,Z5022⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5159 u20 20) u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1146 7),Z5978,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2310,Z6725,Z2310,Z2310⟩,Z3712⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z5342 u90 90),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R (R (R Z1601 u87 87) u93 93) u127 127),Z6136,(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127)⟩,⟨Z2613,(R Z6925 u99 99),Z2613,Z2613⟩,(R (R Z4150 u20 20) u84 84)⟩,⟨⟨Z653,(R Z5510 u93 93),Z653,Z653⟩,⟨(R u52 Z1826 52),Z6304,(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨(R u121 Z2958 121),(R Z7763 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩,Z4650⟩,⟨⟨(R u65 Z849 65),(R Z5646 u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u121 Z2112 121),Z6484,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3376,(R (R (R Z5069 u20 20) u84 84) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z5096 u20 20) u84 84),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z938 u20 20),Z5761,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2185,(R Z6560 u28 28),Z2185,Z2185⟩,Z3446⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5185 u20 20) u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u30 Z1305 30),Z6026,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2402,Z6782,Z2402,Z2402⟩,Z3821⟩,⟨⟨(R u76 Z479 76),(R Z5383 u90 90),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u1 Z1672 1),(R Z6192 u75 75),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u52 Z2680 52),(R (R Z7248 u28 28) u75 75),(R u52 Z2680 52),(R u52 Z2680 52)⟩,Z4322⟩,⟨⟨(R u7 Z714 7),(R Z5551 u93 93),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1921 u103 103) u117 117),Z6360,(R (R Z1921 u103 103) u117 117),(R (R Z1921 u103 103) u117 117)⟩,(R u121 Z3046 121),Z4934⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z5118 u20 20) u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1046,(R (R Z5813 u117 117) u127 127),Z1046,Z1046⟩,⟨(R (R Z2239 u75 75) u99 99),Z6618,(R (R Z2239 u75 75) u99 99),(R (R Z2239 u75 75) u99 99)⟩,Z3522⟩,⟨⟨(R u7 Z304 7),(R Z5225 u93 93),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u30 Z1449 30),Z6060,(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨Z2454,Z6812,Z2454,Z2454⟩,Z3875⟩,⟨⟨(R u76 Z590 76),(R (R Z5427 u93 93) u117 117),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1744,(R Z6232 u75 75),Z1744,Z1744⟩,⟨Z2830,(R (R Z7446 u28 28) u99 99),Z2830,Z2830⟩,Z4434⟩,⟨⟨Z778,(R Z5578 u93 93),Z778,Z778⟩,⟨(R u104 Z1966 104),Z6402,(R u104 Z1966 104),(R u104 Z1966 104)⟩,(R u126 Z3204 126),(R Z4972 u93 93)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5138 u20 20) u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1121,Z5954,Z1121,Z1121⟩,⟨(R u76 Z2275 76),Z6672,(R u76 Z2275 76),(R u76 Z2275 76)⟩,Z3645⟩,⟨⟨(R u7 Z335 7),(R (R Z5327 u90 90) u93 93),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1555,(R Z6104 u75 75),Z1555,Z1555⟩,⟨(R u121 Z2541 121),Z6852,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z4102⟩,⟨⟨Z621,Z5481,Z621,Z621⟩,⟨Z1770,(R Z6266 u99 99),Z1770,Z1770⟩,⟨(R u104 Z2920 104),(R Z7733 u28 28),(R u104 Z2920 104),(R u104 Z2920 104)⟩,Z4590⟩,⟨⟨Z800,Z5615,Z800,Z800⟩,⟨(R u104 Z2073 104),Z6452,(R u104 Z2073 104),(R u104 Z2073 104)⟩,Z3326,(R (R Z5053 u117 117) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z5164 u20 20) u84 84) u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1197,Z5986,Z1197,Z1197⟩,⟨Z2342,Z6733,Z2342,Z2342⟩,Z3733⟩,⟨⟨Z387,(R Z5346 u90 90),Z387,Z387⟩,⟨Z1606,Z6148,Z1606,Z1606⟩,⟨Z2625,(R (R Z6994 u28 28) u99 99),Z2625,Z2625⟩,(R (R Z4162 u20 20) u84 84)⟩,⟨⟨Z663,(R Z5514 u93 93),Z663,Z663⟩,⟨Z1833,Z6314,Z1833,Z1833⟩,⟨(R u121 Z2962 121),(R Z7779 u99 99),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4694 u117 117)⟩,⟨⟨(R u65 Z856 65),(R Z5652 u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u121 Z2121 121),Z6500,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3385,(R (R (R Z5075 u20 20) u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z5104 u20 20) u84 84) u93 93),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z943,(R (R Z5785 u117 117) u127 127),Z943,Z943⟩,⟨Z2189,Z6572,Z2189,Z2189⟩,Z3471⟩,⟨⟨Z268,(R (R Z5190 u20 20) u84 84),Z268,Z268⟩,⟨Z1369,(R Z6034 u75 75),Z1369,Z1369⟩,⟨Z2417,(R Z6786 u99 99),Z2417,Z2417⟩,Z3825⟩,⟨⟨Z509,(R (R Z5396 u90 90) u127 127),Z509,Z509⟩,⟨(R u65 Z1704 65),(R Z6200 u75 75),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2741 u54 54) u61 61),(R (R Z7265 u75 75) u99 99),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z4350⟩,⟨⟨(R u7 Z722 7),(R (R Z5558 u93 93) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1931,Z6368,Z1931,Z1931⟩,(R u121 Z3059 121),(R Z4942 u90 90)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5122 u20 20) u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5832 u117 117),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2243,(R Z6632 u99 99),Z2243,Z2243⟩,Z3546⟩,⟨⟨(R u7 Z309 7),(R Z5230 u93 93),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u62 (R u30 Z1504 30) 62),Z6068,(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),Z6823,(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,Z3883⟩,⟨⟨(R u76 (R Z594 u75 75) 76),Z5435,(R u76 (R Z594 u75 75) 76),(R u76 (R Z594 u75 75) 76)⟩,⟨Z1753,Z6240,Z1753,Z1753⟩,⟨Z2837,(R Z7522 u28 28),Z2837,Z2837⟩,Z4474⟩,⟨⟨(R Z783 u12 12),(R (R Z5582 u93 93) u117 117),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u7 Z1990 7),(R Z6412 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3231,Z4979⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5150 u20 20) u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1128 u94 94),(R Z5962 u75 75),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u76 Z2283 76),Z6708,(R u76 Z2283 76),(R u76 Z2283 76)⟩,Z3661⟩,⟨⟨(R u7 Z340 7),(R (R Z5331 u90 90) u93 93),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1564,Z6112,Z1564,Z1564⟩,⟨Z2560,Z6860,Z2560,Z2560⟩,(R (R Z4123 u20 20) u84 84)⟩,⟨⟨Z629,Z5494,Z629,Z629⟩,⟨Z1788,Z6280,Z1788,Z1788⟩,⟨(R u121 Z2950 121),(R Z7738 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩,Z4614⟩,⟨⟨Z811,(R Z5628 u117 117),Z811,Z811⟩,⟨(R u104 (R Z2078 u103 103) 104),Z6462,(R u104 (R Z2078 u103 103) 104),(R u104 (R Z2078 u103 103) 104)⟩,Z3351,(R (R Z5060 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R (R Z5171 u20 20) u84 84) u127 127),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z1207 u20 20),Z5994,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u126 Z2377 126),(R Z6741 u99 99),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3757⟩,⟨⟨(R u65 Z418 65),(R Z5350 u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u30 Z1620 30),Z6166,(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨(R (R Z2660 u99 99) u116 116),(R (R Z7130 u28 28) u99 99),(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩,(R (R Z4182 u20 20) u84 84)⟩,⟨⟨Z689,(R Z5518 u93 93),Z689,Z689⟩,⟨(R u104 Z1857 104),(R Z6322 u99 99),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7827 u99 99),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R (R Z4904 u20 20) u84 84)⟩,⟨⟨(R Z885 u20 20),Z5673,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u121 Z2128 121),Z6520,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3412,(R (R (R Z5079 u20 20) u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z5108 u20 20) u84 84) u93 93),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z967 u84 84),Z5796,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2207,Z6588,Z2207,Z2207⟩,Z3500⟩,⟨⟨Z287,(R Z5200 u90 90),Z287,Z287⟩,⟨(R Z1390 u75 75),Z6042,(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨Z2431,Z6794,Z2431,Z2431⟩,Z3854⟩,⟨⟨Z519,(R (R Z5407 u90 90) u127 127),Z519,Z519⟩,⟨Z1714,(R (R Z6208 u75 75) u99 99),Z1714,Z1714⟩,⟨(R u126 Z2815 126),Z7298,(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R Z4392 u93 93)⟩,⟨⟨(R u71 Z739 71),(R Z5564 u93 93),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u104 Z1954 104),(R Z6376 u99 99),(R u104 Z1954 104),(R u104 Z1954 104)⟩,Z3107,(R (R Z4951 u90 90) u127 127)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5128 u20 20) u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1079,Z5838,Z1079,Z1079⟩,⟨Z2248,(R Z6644 u99 99),Z2248,Z2248⟩,Z3572⟩,⟨⟨(R u7 Z317 7),Z5237,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u62 (R u30 Z1513 30) 62),Z6078,(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R u104 Z2489 104),Z6833,(R u104 Z2489 104),(R u104 Z2489 104)⟩,(R (R Z4050 u20 20) u84 84)⟩,⟨⟨(R u76 Z598 76),Z5445,(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1758,Z6248,Z1758,Z1758⟩,⟨Z2849,(R Z7605 u99 99),Z2849,Z2849⟩,(R Z4510 u127 127)⟩,⟨⟨(R u76 Z790 76),Z5591,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u7 Z1996 7),(R Z6424 u99 99),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3317,(R Z4990 u127 127)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5155 u20 20) u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1139 7),Z5970,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u76 Z2287 76),Z6720,(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3675⟩,⟨⟨(R u71 Z363 71),(R (R Z5337 u90 90) u93 93),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1578,Z6122,Z1578,Z1578⟩,⟨(R Z2607 u116 116),(R Z6866 u99 99),(R Z2607 u116 116),(R Z2607 u116 116)⟩,(R (R Z4130 u20 20) u84 84)⟩,⟨⟨(R Z649 u93 93),(R Z5502 u127 127),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1818,Z6296,Z1818,Z1818⟩,⟨(R u121 Z2954 121),(R Z7745 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4633 u117 117)⟩,⟨⟨(R u65 Z840 65),Z5636,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u57 Z2086 57),Z6470,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3357,(R (R Z5065 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u76 Z185 76),(R (R (R Z5177 u20 20) u84 84) u127 127),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1228,(R Z6002 u99 99),Z1228,Z1228⟩,⟨(R u126 Z2386 126),(R (R Z6754 u28 28) u75 75),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3762⟩,⟨⟨Z440,(R Z5357 u90 90),Z440,Z440⟩,⟨Z1649,(R Z6174 u75 75),Z1649,Z1649⟩,⟨(R (R Z2664 u99 99) u116 116),(R Z7154 u99 99),(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩,(R Z4240 u117 117)⟩,⟨⟨(R Z701 u94 94),(R Z5530 u93 93),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1876,Z6336,Z1876,Z1876⟩,(R u57 Z3020 57),(R (R Z4915 u20 20) u84 84)⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5691,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z6536 u28 28),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3424,(R (R (R Z5083 u20 20) u84 84) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z5088 u20 20) u84 84) u93 93),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z916 u84 84) u90 90),Z5754,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z2177,(R Z6548 u28 28),Z2177,Z2177⟩,Z3441⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z5182 u20 20) u84 84) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u57 Z1248 57),Z6016,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u126 Z2394 126),(R Z6772 u99 99),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3803⟩,⟨⟨(R u76 Z470 76),(R Z5380 u90 90),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1659,(R Z6184 u75 75),Z1659,Z1659⟩,⟨(R u52 Z2674 52),(R (R Z7195 u75 75) u99 99),(R u52 Z2674 52),(R u52 Z2674 52)⟩,(R Z4294 u90 90)⟩,⟨⟨(R u7 Z707 7),(R Z5546 u93 93),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1897,Z6352,Z1897,Z1897⟩,(R u57 Z3031 57),Z4924⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R Z5113 u20 20) u84 84) u93 93),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1032,Z5805,Z1032,Z1032⟩,⟨(R Z2236 u99 99),Z6608,(R Z2236 u99 99),(R Z2236 u99 99)⟩,Z3517⟩,⟨⟨Z296,Z5217,Z296,Z296⟩,⟨(R u76 Z1430 76),Z6052,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R (R Z2451 u103 103) u127 127),(R Z6808 u28 28),(R (R Z2451 u103 103) u127 127),(R (R Z2451 u103 103) u127 127)⟩,Z3863⟩,⟨⟨(R u76 Z587 76),(R Z5423 u93 93),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1735,(R Z6222 u75 75),Z1735,Z1735⟩,⟨Z2827,(R Z7416 u99 99),Z2827,Z2827⟩,(R (R Z4418 u93 93) u127 127)⟩,⟨⟨(R Z754 u75 75),(R Z5572 u93 93),(R Z754 u75 75),(R Z754 u75 75)⟩,⟨(R u104 Z1962 104),Z6392,(R u104 Z1962 104),(R u104 Z1962 104)⟩,(R u126 (R u121 Z3156 121) 126),(R Z4969 u93 93)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5135 u20 20) u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1108,(R Z5863 u117 117),Z1108,Z1108⟩,⟨Z2259,Z6662,Z2259,Z2259⟩,Z3633⟩,⟨⟨(R u71 Z327 71),(R (R Z5313 u90 90) u93 93),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u62 (R u30 Z1520 30) 62),Z6098,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R u57 Z2512 57),(R Z6842 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z4092⟩,⟨⟨Z615,Z5474,Z615,Z615⟩,⟨Z1763,Z6260,Z1763,Z1763⟩,⟨Z2878,(R Z7688 u28 28),Z2878,Z2878⟩,Z4566⟩,⟨⟨(R u76 Z797 76),(R Z5607 u127 127),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u104 Z2070 104),Z6440,(R u104 Z2070 104),(R u104 Z2070 104)⟩,Z3322,Z5029⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5160 u20 20) u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1148 7),Z5980,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6727,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3713⟩,⟨⟨(R u71 Z368 71),(R Z5343 u90 90),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R (R Z1603 u87 87) u93 93) u127 127),Z6138,(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R (R Z1603 u87 87) u93 93) u127 127)⟩,⟨(R u52 Z2619 52),(R Z6939 u99 99),(R u52 Z2619 52),(R u52 Z2619 52)⟩,(R (R Z4154 u20 20) u84 84)⟩,⟨⟨Z654,(R Z5511 u93 93),Z654,Z654⟩,⟨Z1827,Z6308,Z1827,Z1827⟩,⟨(R u121 Z2959 121),(R Z7765 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩,Z4654⟩,⟨⟨(R u65 Z851 65),(R Z5647 u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u121 Z2115 121),Z6490,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3378,(R (R Z5071 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z5101 u20 20) u84 84) u127 127),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z940 u20 20),Z5772,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2186,(R Z6566 u28 28),Z2186,Z2186⟩,Z3447⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z5186 u20 20) u84 84) u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1341,Z6028,Z1341,Z1341⟩,⟨Z2404,(R Z6783 u28 28),Z2404,Z2404⟩,Z3822⟩,⟨⟨(R u76 Z481 76),(R Z5385 u90 90),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u65 Z1692 65),(R (R Z6194 u28 28) u75 75),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u52 Z2683 52),(R (R (R Z7250 u28 28) u75 75) u99 99),(R u52 Z2683 52),(R u52 Z2683 52)⟩,Z4330⟩,⟨⟨(R u7 Z716 7),(R Z5552 u93 93),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1922 u117 117),(R Z6362 u28 28),(R Z1922 u117 117),(R Z1922 u117 117)⟩,(R u121 Z3047 121),(R Z4937 u90 90)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z5119 u20 20) u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1047,(R Z5828 u117 117),Z1047,Z1047⟩,⟨(R (R Z2240 u75 75) u99 99),Z6620,(R (R Z2240 u75 75) u99 99),(R (R Z2240 u75 75) u99 99)⟩,Z3524⟩,⟨⟨(R u7 Z305 7),(R Z5226 u93 93),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u30 Z1450 30),(R Z6062 u28 28),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2461,Z6814,Z2461,Z2461⟩,Z3880⟩,⟨⟨(R u76 Z591 76),(R (R Z5430 u93 93) u127 127),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1746,Z6234,Z1746,Z1746⟩,⟨Z2831,(R Z7449 u28 28),Z2831,Z2831⟩,Z4450⟩,⟨⟨(R Z779 u12 12),(R Z5579 u93 93),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1968,Z6404,Z1968,Z1968⟩,(R u126 Z3205 126),(R Z4974 u93 93)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5143 u20 20) u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1124 u94 94),Z5956,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u76 Z2277 76),Z6692,(R u76 Z2277 76),(R u76 Z2277 76)⟩,Z3647⟩,⟨⟨(R u7 Z336 7),(R (R Z5328 u90 90) u93 93),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1557,Z6106,Z1557,Z1557⟩,⟨(R u121 Z2542 121),(R Z6856 u99 99),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z4114⟩,⟨⟨Z623,Z5483,Z623,Z623⟩,⟨Z1771,(R Z6268 u99 99),Z1771,Z1771⟩,⟨(R (R Z2926 u116 116) u128 128),(R (R Z7734 u28 28) u99 99),(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩,Z4594⟩,⟨⟨(R u76 Z802 76),(R Z5616 u127 127),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u104 Z2074 104),(R Z6454 u28 28),(R u104 Z2074 104),(R u104 Z2074 104)⟩,Z3328,(R (R (R Z5057 u20 20) u84 84) u90 90)⟩⟩,⟨⟨⟨Z141,(R (R Z5166 u20 20) u84 84),Z141,Z141⟩,⟨(R Z1203 u20 20),Z5988,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2344,Z6735,Z2344,Z2344⟩,Z3735⟩,⟨⟨(R u1 Z389 1),(R Z5347 u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u30 Z1608 30),Z6154,(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨Z2632,(R Z6997 u28 28),Z2632,Z2632⟩,(R (R Z4166 u20 20) u84 84)⟩,⟨⟨Z679,(R Z5515 u93 93),Z679,Z679⟩,⟨(R u52 Z1834 52),Z6316,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u121 Z2963 121),Z7791,(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4702⟩,⟨⟨Z859,Z5663,Z859,Z859⟩,⟨(R u121 Z2123 121),Z6504,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3386,(R (R (R Z5076 u20 20) u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z5105 u20 20) u84 84) u93 93),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z958,(R Z5788 u127 127),Z958,Z958⟩,⟨Z2194,(R Z6576 u99 99),Z2194,Z2194⟩,Z3472⟩,⟨⟨Z269,(R (R Z5194 u90 90) u93 93),Z269,Z269⟩,⟨Z1372,(R Z6036 u75 75),Z1372,Z1372⟩,⟨Z2423,Z6787,Z2423,Z2423⟩,Z3830⟩,⟨⟨(R Z514 u12 12),(R Z5398 u90 90),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R Z1706 u99 99),(R Z6202 u75 75),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R u126 Z2809 126),(R (R Z7274 u75 75) u99 99),(R u126 Z2809 126),(R u126 Z2809 126)⟩,(R Z4371 u93 93)⟩,⟨⟨(R u7 Z723 7),(R Z5559 u93 93),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),Z6370,(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,(R u121 Z3060 121),(R Z4943 u90 90)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z5123 u20 20) u84 84) u117 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R Z5834 u117 117) u127 127),(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,⟨Z2244,(R Z6638 u99 99),Z2244,Z2244⟩,Z3547⟩,⟨⟨(R u7 Z310 7),(R (R Z5234 u93 93) u127 127),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u62 (R u30 Z1507 30) 62),Z6070,(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R u104 Z2482 104),(R Z6829 u28 28),(R u104 Z2482 104),(R u104 Z2482 104)⟩,Z3885⟩,⟨⟨(R u76 (R Z595 u75 75) 76),Z5438,(R u76 (R Z595 u75 75) 76),(R u76 (R Z595 u75 75) 76)⟩,⟨Z1754,Z6242,Z1754,Z1754⟩,⟨Z2839,(R Z7527 u28 28),Z2839,Z2839⟩,Z4478⟩,⟨⟨(R u76 Z785 76),(R (R (R Z5583 u93 93) u117 117) u127 127),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u7 Z1992 7),Z6416,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R (R Z3232 u61 61) u64 64),Z4981⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5151 u20 20) u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1132 7),(R Z5964 u75 75),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u76 Z2284 76),Z6715,(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3663⟩,⟨⟨(R u7 Z342 7),(R (R Z5333 u90 90) u93 93),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1566,Z6114,Z1566,Z1566⟩,⟨(R u52 Z2576 52),Z6862,(R u52 Z2576 52),(R u52 Z2576 52)⟩,(R (R Z4124 u20 20) u84 84)⟩,⟨⟨Z632,(R Z5499 u117 117),Z632,Z632⟩,⟨Z1789,Z6284,Z1789,Z1789⟩,⟨(R u121 Z2951 121),(R Z7740 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4618 u127 127)⟩,⟨⟨(R u1 Z814 1),Z5629,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u104 (R Z2079 u103 103) 104),Z6464,(R u104 (R Z2079 u103 103) 104),(R u104 (R Z2079 u103 103) 104)⟩,Z3352,(R (R Z5061 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R (R Z5172 u20 20) u84 84),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z1222,Z5996,Z1222,Z1222⟩,⟨(R u126 Z2380 126),Z6742,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3758⟩,⟨⟨(R u65 Z421 65),(R (R Z5351 u90 90) u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1637,Z6168,Z1637,Z1637⟩,⟨(R Z2661 u116 116),(R Z7133 u28 28),(R Z2661 u116 116),(R Z2661 u116 116)⟩,(R Z4200 u93 93)⟩,⟨⟨Z693,(R (R Z5520 u93 93) u127 127),Z693,Z693⟩,⟨(R u104 Z1862 104),(R Z6324 u99 99),(R u104 Z1862 104),(R u104 Z1862 104)⟩,(R u126 (R u121 Z2997 121) 126),(R (R (R Z4905 u20 20) u84 84) u90 90)⟩,⟨⟨(R Z887 u20 20),Z5675,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z2136,Z6524,Z2136,Z2136⟩,Z3413,(R (R (R Z5080 u20 20) u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z5109 u20 20) u84 84) u93 93),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z968 u84 84) u87 87),(R Z5798 u117 117),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨Z2210,Z6592,Z2210,Z2210⟩,Z3501⟩,⟨⟨Z290,(R Z5201 u90 90),Z290,Z290⟩,⟨(R Z1391 u75 75),Z6044,(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨Z2434,(R Z6796 u28 28),Z2434,Z2434⟩,Z3858⟩,⟨⟨(R u76 Z583 76),(R (R Z5411 u90 90) u127 127),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1723,(R Z6210 u75 75),Z1723,Z1723⟩,⟨(R u126 Z2816 126),(R Z7300 u99 99),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z4402 u93 93)⟩,⟨⟨(R u71 Z740 71),(R (R Z5565 u93 93) u127 127),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1955,Z6378,Z1955,Z1955⟩,(R (R Z3118 u116 116) u128 128),Z4961⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5129 u20 20) u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1082,(R Z5847 u117 117),Z1082,Z1082⟩,⟨Z2250,(R Z6650 u99 99),Z2250,Z2250⟩,Z3606⟩,⟨⟨(R u71 Z318 71),(R Z5243 u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u62 (R u30 Z1515 30) 62),Z6080,(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R u104 Z2491 104),Z6835,(R u104 Z2491 104),(R u104 Z2491 104)⟩,Z4062⟩,⟨⟨Z599,Z5447,Z599,Z599⟩,⟨Z1759,Z6252,Z1759,Z1759⟩,⟨Z2850,(R Z7614 u99 99),Z2850,Z2850⟩,Z4514⟩,⟨⟨(R u76 Z791 76),Z5592,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u7 Z1997 7),Z6426,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3318,Z4994⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z5156 u20 20) u84 84) u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1141 7),Z5972,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u76 Z2288 76),(R Z6721 u28 28),(R u76 Z2288 76),(R u76 Z2288 76)⟩,Z3707⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R (R (R Z5339 u90 90) u93 93) u127 127),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1579,Z6124,Z1579,Z1579⟩,⟨(R Z2608 u116 116),Z6870,(R Z2608 u116 116),(R Z2608 u116 116)⟩,(R (R (R Z4134 u20 20) u84 84) u93 93)⟩,⟨⟨(R Z650 u93 93),(R Z5503 u117 117),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1820,Z6298,Z1820,Z1820⟩,⟨(R u121 Z2955 121),(R (R Z7750 u28 28) u99 99),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4636 u117 117)⟩,⟨⟨(R u65 Z843 65),(R Z5637 u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u57 Z2089 57),Z6472,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3372,(R (R Z5066 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z5178 u20 20) u84 84),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R (R Z1229 u84 84) u87 87),(R Z6004 u99 99),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨(R u126 Z2388 126),(R Z6756 u75 75),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3763⟩,⟨⟨Z459,(R Z5361 u90 90),Z459,Z459⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z6176 u75 75),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R Z2665 u99 99),(R Z7155 u99 99),(R Z2665 u99 99),(R Z2665 u99 99)⟩,(R Z4254 u90 90)⟩,⟨⟨(R Z702 u94 94),(R (R Z5531 u93 93) u127 127),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1879,Z6338,Z1879,Z1879⟩,(R u57 Z3021 57),(R (R Z4916 u20 20) u84 84)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5707 u127 127),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6538 u28 28),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3425,(R (R (R (R Z5084 u20 20) u84 84) u90 90) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5089 u20 20) u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z917,Z5756,Z917,Z917⟩,⟨Z2180,(R Z6554 u28 28),Z2180,Z2180⟩,Z3443⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z5183 u20 20) u84 84) u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u121 Z1276 121),Z6018,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2396,Z6775,Z2396,Z2396⟩,Z3818⟩,⟨⟨Z473,(R (R Z5381 u90 90) u127 127),Z473,Z473⟩,⟨(R u1 Z1663 1),(R Z6186 u75 75),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u52 Z2677 52),(R (R Z7220 u75 75) u99 99),(R u52 Z2677 52),(R u52 Z2677 52)⟩,(R Z4306 u90 90)⟩,⟨⟨(R u7 Z710 7),(R Z5549 u93 93),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1919 u103 103),Z6354,(R Z1919 u103 103),(R Z1919 u103 103)⟩,(R u57 Z3032 57),Z4925⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R (R Z5114 u20 20) u84 84) u93 93) u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1038,(R Z5807 u117 117),Z1038,Z1038⟩,⟨(R (R Z2237 u75 75) u99 99),Z6614,(R (R Z2237 u75 75) u99 99),(R (R Z2237 u75 75) u99 99)⟩,Z3519⟩,⟨⟨Z297,(R Z5222 u93 93),Z297,Z297⟩,⟨(R u76 Z1439 76),Z6054,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R (R Z2452 u103 103) u127 127),Z6810,(R (R Z2452 u103 103) u127 127),(R (R Z2452 u103 103) u127 127)⟩,Z3866⟩,⟨⟨(R u76 Z588 76),(R Z5424 u93 93),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1740,(R Z6224 u75 75),Z1740,Z1740⟩,⟨Z2828,(R Z7427 u99 99),Z2828,Z2828⟩,(R (R Z4420 u93 93) u127 127)⟩,⟨⟨Z758,(R (R Z5573 u93 93) u117 117),Z758,Z758⟩,⟨(R u104 Z1963 104),Z6398,(R u104 Z1963 104),(R u104 Z1963 104)⟩,(R u126 Z3197 126),(R Z4970 u93 93)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5136 u20 20) u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1114,(R Z5868 u127 127),Z1114,Z1114⟩,⟨(R u76 Z2272 76),Z6664,(R u76 Z2272 76),(R u76 Z2272 76)⟩,Z3642⟩,⟨⟨(R (R (R u71 Z333 71) u87 87) u103 103),(R Z5314 u90 90),(R (R (R u71 Z333 71) u87 87) u103 103),(R (R (R u71 Z333 71) u87 87) u103 103)⟩,⟨Z1553,Z6100,Z1553,Z1553⟩,⟨(R u57 Z2518 57),(R Z6844 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z4094⟩,⟨⟨Z618,Z5479,Z618,Z618⟩,⟨Z1764,Z6262,Z1764,Z1764⟩,⟨(R u52 Z2885 52),(R Z7693 u28 28),(R u52 Z2885 52),(R u52 Z2885 52)⟩,Z4570⟩,⟨⟨Z798,Z5608,Z798,Z798⟩,⟨(R u104 Z2071 104),Z6446,(R u104 Z2071 104),(R u104 Z2071 104)⟩,Z3324,(R Z5035 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5162 u20 20) u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1149 7),Z5982,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6728,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3716⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R Z5344 u90 90),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R (R Z1604 u87 87) u127 127),(R Z6142 u99 99),(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨(R u52 Z2620 52),(R Z6964 u99 99),(R u52 Z2620 52),(R u52 Z2620 52)⟩,(R (R Z4158 u20 20) u84 84)⟩,⟨⟨(R u30 Z655 30),(R Z5512 u93 93),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R u52 Z1828 52),(R Z6310 u28 28),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u121 Z2960 121),(R Z7769 u99 99),(R u121 Z2960 121),(R u121 Z2960 121)⟩,Z4666⟩,⟨⟨(R u65 Z853 65),(R (R Z5649 u117 117) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u121 Z2117 121),Z6492,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3382,(R (R (R Z5072 u20 20) u84 84) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z5102 u20 20) u84 84) u93 93),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z941 u20 20),(R Z5773 u127 127),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2187,(R Z6568 u28 28),Z2187,Z2187⟩,Z3469⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z5187 u20 20) u84 84) u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1358,Z6030,Z1358,Z1358⟩,⟨Z2407,Z6784,Z2407,Z2407⟩,Z3823⟩,⟨⟨Z484,(R (R Z5389 u90 90) u127 127),Z484,Z484⟩,⟨(R u65 Z1694 65),(R (R Z6196 u28 28) u75 75),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u52 (R Z2689 u20 20) 52),(R (R Z7253 u28 28) u75 75),(R u52 (R Z2689 u20 20) 52),(R u52 (R Z2689 u20 20) 52)⟩,Z4334⟩,⟨⟨(R u7 Z719 7),(R Z5554 u93 93),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1923 u103 103) u117 117),(R Z6364 u28 28),(R (R Z1923 u103 103) u117 117),(R (R Z1923 u103 103) u117 117)⟩,(R u121 Z3048 121),(R (R Z4938 u90 90) u93 93)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z5120 u20 20) u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1049,Z5829,Z1049,Z1049⟩,⟨(R (R Z2241 u75 75) u99 99),Z6626,(R (R Z2241 u75 75) u99 99),(R (R Z2241 u75 75) u99 99)⟩,Z3525⟩,⟨⟨(R u7 Z306 7),(R Z5227 u93 93),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u30 Z1455 30),(R Z6064 u28 28),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),(R Z6819 u28 28),(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,Z3881⟩,⟨⟨(R u76 Z592 76),Z5432,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1750,Z6236,Z1750,Z1750⟩,⟨Z2833,(R Z7461 u99 99),Z2833,Z2833⟩,(R Z4467 u127 127)⟩,⟨⟨(R Z780 u12 12),(R (R Z5580 u93 93) u127 127),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1969,Z6408,Z1969,Z1969⟩,(R u126 Z3207 126),(R (R Z4975 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5146 u20 20) u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1126 u94 94),Z5958,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u76 Z2278 76),Z6698,(R u76 Z2278 76),(R u76 Z2278 76)⟩,Z3649⟩,⟨⟨(R u7 Z337 7),(R (R Z5329 u90 90) u93 93),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1558,Z6108,Z1558,Z1558⟩,⟨(R u121 Z2547 121),Z6857,(R u121 Z2547 121),(R u121 Z2547 121)⟩,(R (R Z4121 u20 20) u84 84)⟩,⟨⟨Z625,(R Z5487 u127 127),Z625,Z625⟩,⟨Z1773,Z6272,Z1773,Z1773⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7735 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,Z4602⟩,⟨⟨(R u76 Z803 76),Z5617,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u104 Z2075 104),(R Z6456 u28 28),(R u104 Z2075 104),(R u104 Z2075 104)⟩,Z3337,(R (R Z5058 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R (R Z5167 u20 20) u84 84),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R Z1205 u20 20),(R Z5990 u28 28),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2346,(R Z6738 u28 28),Z2346,Z2346⟩,Z3754⟩,⟨⟨(R u1 Z392 1),(R (R Z5348 u90 90) u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u30 Z1609 30),Z6158,(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨Z2652,(R Z7009 u99 99),Z2652,Z2652⟩,(R (R Z4170 u20 20) u84 84)⟩,⟨⟨Z680,(R Z5516 u93 93),Z680,Z680⟩,⟨(R u52 Z1838 52),Z6318,(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R u121 Z2964 121),(R Z7799 u99 99),(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R Z4706 u127 127)⟩,⟨⟨Z864,Z5665,Z864,Z864⟩,⟨(R u121 Z2125 121),(R Z6508 u99 99),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3388,(R (R (R Z5077 u20 20) u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z5106 u20 20) u84 84) u93 93),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z964 u84 84) u87 87),(R Z5792 u117 117),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨Z2196,Z6580,Z2196,Z2196⟩,Z3489⟩,⟨⟨Z270,(R Z5195 u90 90),Z270,Z270⟩,⟨Z1376,Z6038,Z1376,Z1376⟩,⟨Z2427,Z6790,Z2427,Z2427⟩,Z3833⟩,⟨⟨(R Z515 u12 12),(R Z5401 u90 90),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1712,(R Z6204 u75 75),Z1712,Z1712⟩,⟨(R u126 Z2812 126),(R (R Z7275 u75 75) u99 99),(R u126 Z2812 126),(R u126 Z2812 126)⟩,(R Z4374 u93 93)⟩,⟨⟨(R u7 Z725 7),(R Z5561 u93 93),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u104 Z1951 104),Z6372,(R u104 Z1951 104),(R u104 Z1951 104)⟩,Z3071,(R Z4945 u90 90)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5124 u20 20) u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1076,(R Z5836 u127 127),Z1076,Z1076⟩,⟨Z2245,(R Z6640 u99 99),Z2245,Z2245⟩,Z3548⟩,⟨⟨(R u7 Z314 7),Z5235,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z6074 u99 99),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R u104 Z2485 104),Z6831,(R u104 Z2485 104),(R u104 Z2485 104)⟩,Z3931⟩,⟨⟨(R u76 (R Z596 u75 75) 76),(R Z5439 u117 117),(R u76 (R Z596 u75 75) 76),(R u76 (R Z596 u75 75) 76)⟩,⟨Z1755,Z6244,Z1755,Z1755⟩,⟨Z2840,(R Z7588 u28 28),Z2840,Z2840⟩,Z4486⟩,⟨⟨Z787,(R (R Z5585 u93 93) u127 127),Z787,Z787⟩,⟨(R u7 Z1993 7),Z6420,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R (R Z3233 u61 61) u64 64),Z4983⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5152 u20 20) u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1135 7),Z5966,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2285,Z6716,Z2285,Z2285⟩,Z3666⟩,⟨⟨(R u71 Z361 71),(R (R Z5334 u90 90) u93 93),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1574,Z6118,Z1574,Z1574⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6863 u99 99),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,(R (R (R Z4126 u20 20) u84 84) u90 90)⟩,⟨⟨(R Z646 u93 93),Z5500,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1790,Z6292,Z1790,Z1790⟩,⟨(R u121 Z2952 121),(R (R Z7741 u28 28) u99 99),(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4630⟩,⟨⟨(R u1 Z817 1),Z5630,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u104 (R Z2081 u103 103) 104),(R Z6466 u99 99),(R u104 (R Z2081 u103 103) 104),(R u104 (R Z2081 u103 103) 104)⟩,Z3353,(R (R Z5063 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R (R Z5173 u20 20) u84 84),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z1223,Z5998,Z1223,Z1223⟩,⟨(R u126 Z2382 126),Z6744,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3759⟩,⟨⟨(R u65 Z422 65),(R Z5353 u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1638,(R Z6170 u75 75),Z1638,Z1638⟩,⟨(R (R Z2662 u99 99) u116 116),(R Z7145 u99 99),(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩,Z4206⟩,⟨⟨Z696,(R Z5527 u93 93),Z696,Z696⟩,⟨(R (R Z1868 u99 99) u116 116),Z6328,(R (R Z1868 u99 99) u116 116),(R (R Z1868 u99 99) u116 116)⟩,Z3018,(R (R (R Z4907 u20 20) u84 84) u93 93)⟩,⟨⟨Z897,Z5678,Z897,Z897⟩,⟨Z2151,Z6532,Z2151,Z2151⟩,Z3415,(R (R (R Z5081 u20 20) u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z5110 u20 20) u84 84) u93 93),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z969 u87 87),Z5800,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z2212,Z6600,Z2212,Z2212⟩,Z3503⟩,⟨⟨Z293,(R (R Z5204 u90 90) u117 117),Z293,Z293⟩,⟨(R Z1392 u75 75),Z6046,(R Z1392 u75 75),(R Z1392 u75 75)⟩,⟨Z2440,(R Z6799 u99 99),Z2440,Z2440⟩,Z3859⟩,⟨⟨(R u76 Z584 76),(R Z5418 u93 93),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1724,(R Z6212 u75 75),Z1724,Z1724⟩,⟨(R u126 Z2818 126),(R (R Z7355 u28 28) u99 99),(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R Z4404 u93 93)⟩,⟨⟨(R u71 Z745 71),(R Z5567 u93 93),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1956,Z6380,Z1956,Z1956⟩,(R (R Z3119 u116 116) u128 128),(R Z4966 u93 93)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5132 u20 20) u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1088,(R Z5852 u127 127),Z1088,Z1088⟩,⟨Z2253,(R Z6652 u99 99),Z2253,Z2253⟩,Z3609⟩,⟨⟨(R u71 Z319 71),Z5245,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u62 (R u30 Z1516 30) 62),Z6086,(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R u104 Z2495 104),(R Z6839 u28 28),(R u104 Z2495 104),(R u104 Z2495 104)⟩,Z4074⟩,⟨⟨Z605,(R Z5463 u127 127),Z605,Z605⟩,⟨Z1760,(R Z6254 u28 28),Z1760,Z1760⟩,⟨(R (R (R Z2872 u103 103) u117 117) u127 127),(R Z7615 u99 99),(R (R (R Z2872 u103 103) u117 117) u127 127),(R (R (R Z2872 u103 103) u117 117) u127 127)⟩,Z4530⟩,⟨⟨Z794,Z5596,Z794,Z794⟩,⟨(R u104 Z2067 104),Z6428,(R u104 Z2067 104),(R u104 Z2067 104)⟩,Z3319,Z4995⟩⟩,⟨⟨⟨Z88,(R (R Z5157 u20 20) u84 84),Z88,Z88⟩,⟨(R u7 Z1143 7),Z5974,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2289,Z6723,Z2289,Z2289⟩,Z3708⟩,⟨⟨(R u71 Z365 71),(R Z5340 u90 90),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1585,(R Z6130 u28 28),Z1585,Z1585⟩,⟨Z2611,Z6878,Z2611,Z2611⟩,(R (R (R Z4136 u20 20) u84 84) u93 93)⟩,⟨⟨(R Z651 u93 93),(R (R Z5505 u117 117) u127 127),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u52 Z1821 52),Z6300,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u121 Z2956 121),(R (R Z7751 u28 28) u99 99),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4646 u127 127)⟩,⟨⟨(R u65 Z845 65),(R Z5643 u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u57 Z2095 57),Z6478,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3373,(R (R Z5067 u20 20) u84 84)⟩⟩,⟨⟨⟨Z194,(R (R (R Z5179 u20 20) u84 84) u117 117),Z194,Z194⟩,⟨(R (R Z1231 u84 84) u87 87),Z6006,(R (R Z1231 u84 84) u87 87),(R (R Z1231 u84 84) u87 87)⟩,⟨(R u126 Z2390 126),(R (R Z6757 u75 75) u99 99),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3776⟩,⟨⟨(R Z461 u12 12),(R (R Z5372 u90 90) u127 127),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z6178 u75 75),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u52 Z2667 52),(R Z7173 u75 75),(R u52 Z2667 52),(R u52 Z2667 52)⟩,(R Z4266 u90 90)⟩,⟨⟨(R Z703 u94 94),(R Z5537 u93 93),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1885,Z6340,Z1885,Z1885⟩,(R u57 Z3022 57),(R (R (R Z4920 u20 20) u84 84) u127 127)⟩,⟨⟨(R Z913 u84 84),Z5720,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R (R Z2162 u46 46) u58 58),(R (R Z6542 u28 28) u99 99),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3427,(R (R (R Z5085 u20 20) u84 84) u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29116 ok29116)
