import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s39357 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3342667) (lf 90117) (lf 90117)) (node (lf 12819095703) (lf 7084369465202851627036) (lf 12819095703) (lf 12819095703)) (node (lf 102816283967642) (lf 8412634141893413404744) (lf 102816283967642) (lf 102816283967642)) (node (lf 1826975) (lf 7674512144379207122956) (lf 1826975) (lf 1826975))) (node (node (lf 9731907717) (lf 1116987273641295883) (lf 9731907717) (lf 9731907717)) (node (lf 56628540203047) (lf 8265042159511796252716) (lf 56628540203047) (lf 56628540203047)) (node (lf 117111747289283) (lf 9150666047623862812768) (lf 117111747289283) (lf 117111747289283)) (node (lf 1974501) (lf 7305649325995941199894) (lf 1974501) (lf 1974501))) (node (node (lf 3288473609) (lf 1008922871206674443) (lf 3288473609) (lf 3288473609)) (node (lf 1433647) (lf 8265060178308352278580) (lf 1433647) (lf 1433647)) (node (lf 927853687049044106) (lf 1103512760925143066) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2007267) (lf 1071957877524906022) (lf 2007267) (lf 2007267))) (node (node (lf 10256524826167014998022) (lf 8412535036313332006936) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 3557179428) (lf 9150611981338590085174) (lf 3557179428) (lf 3557179428)) (node (lf 132505178579145) (lf 7674476113383164837896) (lf 132505178579145) (lf 132505178579145)) (node (lf 3195149) (lf 7674728344649111994430) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1138823) (lf 3285391) (lf 1138823) (lf 1138823)) (node (lf 15100747921) (lf 900805694495195164) (lf 15100747921) (lf 15100747921)) (node (lf 105015911309487) (lf 9150611991234194735176) (lf 105015911309487) (lf 105015911309487)) (node (lf 6778806339) (lf 7453250294686092181516) (lf 6778806339) (lf 6778806339))) (node (node (lf 1155085) (lf 837769590141796363) (lf 1155085) (lf 1155085)) (node (lf 1450151) (lf 8412724198492798189612) (lf 1450151) (lf 1450151)) (node (lf 8412670170696942895236) (lf 1103478674856214536) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16175177901) (lf 7674737329858134196246) (lf 16175177901) (lf 16175177901))) (node (node (lf 1812127763) (lf 1117015861950873696) (lf 1812127763) (lf 1812127763)) (node (lf 12819226795) (lf 8486529193584326639668) (lf 12819226795) (lf 12819226795)) (node (lf 130306155323589) (lf 1103492970520854566) (lf 130306155323589) (lf 130306155323589)) (node (lf 7986798647) (lf 1071957877793341482) (lf 7986798647) (lf 7986798647))) (node (node (lf 48380189523988) (lf 9150449835259330035736) (lf 48380189523988) (lf 48380189523988)) (node (lf 105015777091735) (lf 9150485882748046737466) (lf 105015777091735) (lf 105015777091735)) (node (lf 5704933395) (lf 8191029983444245594120) (lf 5704933395) (lf 5704933395)) (node (lf 3326229) (lf 999906875724726340) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1409392645) (lf 954846693215076376) (lf 1409392645) (lf 1409392645)) (node (lf 12013838499) (lf 8486529180390187106332) (lf 12013838499) (lf 12013838499)) (node (lf 17248559295) (lf 9150593979034708475980) (lf 17248559295) (lf 17248559295)) (node (lf 15906676933) (lf 8781505939988143390732) (lf 15906676933) (lf 15906676933))) (node (node (lf 7527046280383705464964) (lf 1116994970222805003) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 58827831894059) (lf 7822239241346715402292) (lf 58827831894059) (lf 58827831894059)) (node (lf 8486430125394151096454) (lf 1103486371706159116) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131957436235950) (lf 7674755346455666966554) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 46731190509573) (lf 131948912394251) (lf 46731190509573) (lf 46731190509573)) (node (lf 132503030849709) (lf 7379562420672666271798) (lf 132503030849709) (lf 132503030849709)) (node (lf 7449731147) (lf 1103512762401538096) (lf 7449731147) (lf 7449731147)) (node (lf 2007277) (lf 8781505959779352690736) (lf 2007277) (lf 2007277))) (node (node (lf 10537361555) (lf 8486457120597125791768) (lf 10537361555) (lf 10537361555)) (node (lf 12416639157) (lf 8855464078357723643962) (lf 12416639157) (lf 12416639157)) (node (lf 14899789974) (lf 882806691161735176) (lf 14899789974) (lf 14899789974)) (lf 3162407))) (node (node (node (lf 7231862348606289805445) (lf 1026906486007955484) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11611185315) (lf 7379517379178834346028) (lf 11611185315) (lf 11611185315)) (node (lf 15235375299) (lf 8855464092651374805076) (lf 15235375299) (lf 15235375299)) (node (lf 131407143526567) (lf 828759098391920660) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1433745) (lf 109960223342664) (lf 1433745) (lf 1433745)) (node (lf 24741897609229) (lf 7822284277342989189172) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027399367) (lf 1103496267847827476) (lf 14027399367) (lf 14027399367)) (node (lf 132507191877809) (lf 8781505953182282924068) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 117108257235077) (lf 8264916047727113371672) (lf 117108257235077) (lf 117108257235077)) (node (lf 3691421747) (lf 8855355989767643299894) (lf 3691421747) (lf 3691421747)) (node (lf 53331750395977) (lf 1103503967650562116) (lf 53331750395977) (lf 53331750395977)) (node (lf 3187075) (lf 936856486981271620) (lf 3187075) (lf 3187075))) (node (node (lf 10537312397) (lf 7822194192156302082076) (lf 10537312397) (lf 10537312397)) (node (lf 136902151184537) (lf 9150503900445091135552) (lf 136902151184537) (lf 136902151184537)) (node (lf 12691900403601361141784) (lf 909801897425715208) (lf 12691900403601361141784) (lf 12691900403601361141784)) (lf 3350935)))) (node (node (node (node (lf 155659) (lf 3293521) (lf 155659) (lf 155659)) (node (lf 12953313437) (lf 9150404801462079504412) (lf 12953313437) (lf 12953313437)) (node (lf 4362592315) (lf 8265096218100487585864) (lf 4362592315) (lf 4362592315)) (node (lf 6510329944) (lf 828744804203675660) (lf 6510329944) (lf 6510329944))) (node (node (lf 13490069641) (lf 900818890580885556) (lf 13490069641) (lf 13490069641)) (node (lf 88859811120685952352403462) (lf 8855337969871575646252) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 125907840344261) (lf 1080989262411546724) (lf 125907840344261) (lf 125907840344261)) (node (lf 16712081609) (lf 747680007421476886) (lf 16712081609) (lf 16712081609))) (node (node (lf 1187981) (lf 116555346771979) (lf 1187981) (lf 1187981)) (node (lf 7449485359) (lf 9150503893848021368884) (lf 7449485359) (lf 7449485359)) (node (lf 42336231399437) (lf 134702523777060) (lf 42336231399437) (lf 42336231399437)) (node (lf 1859763) (lf 7305793449980110340134) (lf 1859763) (lf 1859763))) (node (node (lf 100615582834835) (lf 7084387477402337886232) (lf 100615582834835) (lf 100615582834835)) (node (lf 101716973740181) (lf 1116992771199942710) (lf 101716973740181) (lf 101716973740181)) (node (lf 132505178579089) (lf 6124985639985762959368) (lf 132505178579089) (lf 132505178579089)) (node (lf 3326221) (lf 891817185730150462) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1204363) (lf 3187075) (lf 1204363) (lf 1204363)) (node (lf 1008893188419813520) (lf 918820093004709916) (lf 1008893188419813520) (lf 1008893188419813520)) (node (lf 864796144299327646) (lf 1080973869248757832) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 15369789635) (lf 7674638245168773726220) (lf 15369789635) (lf 15369789635))) (node (node (lf 81000833945388945089052676) (lf 1008906381149601846) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11879620745) (lf 9150593961442522431532) (lf 11879620745) (lf 11879620745)) (node (lf 12027628456416746422278) (lf 1103490769484300296) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1080994217999302828) (lf 936831191771381782) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 10403111059) (lf 1080989262411497483) (lf 10403111059) (lf 10403111059)) (node (lf 16040583343) (lf 1035926877456089140) (lf 16040583343) (lf 16040583343)) (node (lf 1062963875027697860) (lf 1103478677137915946) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 16577781943) (lf 8781505956480817807402) (lf 16577781943) (lf 16577781943))) (node (node (lf 10268893321) (lf 8412616101106624823320) (lf 10268893321) (lf 10268893321)) (node (lf 105015642841239) (lf 9150503897146556252218) (lf 105015642841239) (lf 105015642841239)) (node (lf 48384216547396) (lf 7231871349203642138632) (lf 48384216547396) (lf 48384216547396)) (node (lf 3277079) (lf 999907975236354118) (lf 3277079) (lf 3277079)))) (node (node (node (lf 4630683653) (lf 1116976278524854279) (lf 4630683653) (lf 4630683653)) (node (lf 15235080355) (lf 9150620974244193681436) (lf 15235080355) (lf 15235080355)) (node (lf 1153027620231119024) (lf 9150611993433217990732) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1892455) (lf 8191246158425383026700) (lf 1892455) (lf 1892455))) (node (node (lf 253969) (lf 1035933476472012864) (lf 253969) (lf 253969)) (node (lf 96218878664867) (lf 819754095341912116) (lf 96218878664867) (lf 96218878664867)) (node (lf 40136939708425) (lf 1103496267310956556) (lf 40136939708425) (lf 40136939708425)) (node (lf 131407076245678) (lf 7305676355290286866468) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 83418980840614172431630340) (lf 1117024658043895920) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12953460909) (lf 8486367065097252634678) (lf 12953460909) (lf 12953460909)) (node (lf 14027448523) (lf 134703731900490) (lf 14027448523) (lf 14027448523)) (node (lf 7919747166) (lf 891809489148756016) (lf 7919747166) (lf 7919747166))) (node (node (lf 12550627475) (lf 8412724187497681911832) (lf 12550627475) (lf 12550627475)) (node (lf 106115288719513) (lf 9150666026733141884986) (lf 106115288719513) (lf 106115288719513)) (node (lf 53332287332425) (lf 7231979435594699227144) (lf 53332287332425) (lf 53332287332425)) (lf 3309863))) (node (node (node (lf 319495) (lf 1116978478555529244) (lf 319495) (lf 319495)) (node (lf 125906229436579) (lf 8486322023603420708908) (lf 125906229436579) (lf 125906229436579)) (node (lf 46734412161093) (lf 9150621005030519259220) (lf 46734412161093) (lf 46734412161093)) (node (lf 16175128805) (lf 101165002588180) (lf 16175128805) (lf 16175128805))) (node (node (lf 1695883) (lf 1117002667811340360) (lf 1695883) (lf 1695883)) (node (lf 97318390292645) (lf 864790091615698996) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912455598217) (lf 1103472078725873686) (lf 114912455598217) (lf 114912455598217)) (node (lf 17248952497) (lf 936838888352776228) (lf 17248952497) (lf 17248952497))) (node (node (lf 117110136348821) (lf 7379508360984463310872) (lf 117110136348821) (lf 117110136348821)) (node (lf 3959873587) (lf 8486457137089800208438) (lf 3959873587) (lf 3959873587)) (node (lf 53331750363153) (lf 1103503967784779846) (lf 53331750363153) (lf 53331750363153)) (node (lf 3260675) (lf 936857586492899398) (lf 3260675) (lf 3260675))) (node (node (lf 4228112411) (lf 774704904928591900) (lf 4228112411) (lf 4228112411)) (node (lf 34638576050203) (lf 8855392024062220468288) (lf 34638576050203) (lf 34638576050203)) (node (lf 1818778) (lf 8781650052977196253192) (lf 1818778) (lf 1818778)) (lf 3293509)))) (node (node (node (node (lf 548883) (lf 3227993) (lf 548883) (lf 548883)) (node (lf 15101075615) (lf 837755299711893532) (lf 15101075615) (lf 15101075615)) (node (lf 4362592287) (lf 8855392028460266979400) (lf 4362592287) (lf 4362592287)) (node (lf 141302345490641) (lf 7010456379322219577356) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 106507) (lf 1008905281637974068) (lf 106507) (lf 106507)) (node (lf 15503581351) (lf 8486421102795223040044) (lf 15503581351) (lf 15503581351)) (node (lf 125907571875973) (lf 9150666050922397696102) (lf 125907571875973) (lf 125907571875973)) (node (lf 1117024664420122824) (lf 855785094336987158) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 14026940553) (lf 1117009263874179083) (lf 14026940553) (lf 14026940553)) (node (lf 4228243495) (lf 954862084163272756) (lf 4228243495) (lf 4228243495)) (node (lf 42336164282380) (lf 1103496268921569316) (lf 42336164282380) (lf 42336164282380)) (node (lf 2007253) (lf 891803991590617126) (lf 2007253) (lf 2007253))) (node (node (lf 12282159251) (lf 8855274908481676066840) (lf 12282159251) (lf 12282159251)) (node (lf 1098979476296319124) (lf 8265006138411358617658) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 132506252353681) (lf 666607517547266056) (lf 132506252353681) (lf 132506252353681)) (node (lf 3260687) (lf 8781560010671462629438) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1597587) (lf 109960223064075) (lf 1597587) (lf 1597587)) (node (lf 1008911880117485712) (lf 954848890023739420) (lf 1008911880117485712) (lf 1008911880117485712)) (node (lf 1581121) (lf 8486457149184428113996) (lf 1581121) (lf 1581121)) (node (lf 1035953273856082082) (lf 909828289194442764) (lf 1035953273856082082) (lf 1035953273856082082))) (node (node (lf 112710479126669) (lf 864793387331960843) (lf 112710479126669) (lf 112710479126669)) (node (lf 1351817) (lf 9150611975841031946284) (lf 1351817) (lf 1351817)) (node (lf 12027736546106338197510) (lf 1103503963624030216) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7584211047) (lf 828753601236353050) (lf 7584211047) (lf 7584211047))) (node (node (lf 1220629) (lf 126452897759334) (lf 1220629) (lf 1220629)) (node (lf 62126769446957) (lf 1116991671688314932) (lf 62126769446957) (lf 62126769446957)) (node (lf 1062963875027648652) (lf 134701583630378) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 991350) (lf 891813893100847152) (lf 991350) (lf 991350))) (node (node (lf 12416393365) (lf 9150485864056349065240) (lf 12416393365) (lf 12416393365)) (node (lf 135802505322647) (lf 954865382698156090) (lf 135802505322647) (lf 135802505322647)) (node (lf 16376307908) (lf 7231889363602151653384) (lf 16376307908) (lf 16376307908)) (node (lf 3195163) (lf 999913472794493008) (lf 3195163) (lf 3195163)))) (node (node (node (lf 11074084997) (lf 810733704162213916) (lf 11074084997) (lf 11074084997)) (node (lf 1351717) (lf 7379508371979579588652) (lf 1351717) (lf 1351717)) (node (lf 5570601027) (lf 9150666036628746534988) (lf 5570601027) (lf 5570601027)) (node (lf 16040911075) (lf 828744804740546580) (lf 16040911075) (lf 16040911075))) (node (node (lf 385031) (lf 1116998269764829248) (lf 385031) (lf 385031)) (node (lf 6862972516324592599178) (lf 7379535397975390371892) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 48933703852101) (lf 1103464382010146836) (lf 48933703852101) (lf 48933703852101)) (node (lf 7584202800) (lf 882806693040783396) (lf 7584202800) (lf 7584202800))) (node (node (lf 117108257235091) (lf 7379400274593406222360) (lf 117108257235091) (lf 117108257235091)) (node (lf 132504104607917) (lf 8265042165009354391606) (lf 132504104607917) (lf 132504104607917)) (node (lf 13893198023) (lf 134706147819630) (lf 13893198023) (lf 13893198023)) (node (lf 17249018097) (lf 1071953475720118320) (lf 17249018097) (lf 17249018097))) (node (node (lf 15944663597068) (lf 9150593950447406153752) (lf 15944663597068) (lf 15944663597068)) (node (lf 136901614297241) (lf 8412616123096857378880) (lf 136901614297241) (lf 136901614297241)) (node (lf 48933972287513) (lf 8191210127429340741640) (lf 48933972287513) (lf 48933972287513)) (lf 3244331))) (node (node (node (lf 1368199) (lf 810742494416699403) (lf 1368199) (lf 1368199)) (node (lf 12148056197) (lf 7379535393577343860780) (lf 12148056197) (lf 12148056197)) (node (lf 97926090784102505085681668) (lf 8486529217773582450784) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16712081639) (lf 7674737328758622568468) (lf 16712081639) (lf 16712081639))) (node (node (lf 1433759) (lf 1080976069815566412) (lf 1433759) (lf 1433759)) (node (lf 97318390243469) (lf 7822320306140008218676) (lf 97318390243469) (lf 97318390243469)) (node (lf 1663051) (lf 134700241453078) (lf 1663051) (lf 1663051)) (node (lf 974947) (lf 7305703377987562766374) (lf 974947) (lf 974947))) (node (node (lf 7822230220957885309074) (lf 810731502924365848) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12148170899) (lf 8412724203990356328502) (lf 12148170899) (lf 12148170899)) (node (lf 101553901350691461298454544) (lf 1103512764549021776) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3350935) (lf 936859785516154954) (lf 3350935) (lf 3350935))) (node (node (lf 6375858207) (lf 7527082315773431414812) (lf 6375858207) (lf 6375858207)) (node (lf 32438948806682) (lf 1026926275271098432) (lf 32438948806682) (lf 32438948806682)) (node (lf 1826911) (lf 6124985642184786214924) (lf 1826911) (lf 1826911)) (lf 3227975)))) (node (node (node (node (lf 1138821) (lf 3211615) (lf 1138821) (lf 1138821)) (node (lf 12953297041) (lf 9150449837458353291292) (lf 12953297041) (lf 12953297041)) (node (lf 106115691405487) (lf 9150593976835685220424) (lf 106115691405487) (lf 106115691405487)) (node (lf 140752589668560) (lf 828753600296828940) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 1155211) (lf 1080962874132037643) (lf 1155211) (lf 1155211)) (node (lf 12416508069) (lf 8486457131592242069548) (lf 12416508069) (lf 12416508069)) (node (lf 125908377182341) (lf 1103464381204840456) (lf 125908377182341) (lf 125908377182341)) (node (lf 60480320782378) (lf 101165136805910) (lf 60480320782378) (lf 60480320782378))) (node (node (lf 1204243) (lf 123154362876000) (lf 1204243) (lf 1204243)) (node (lf 11879702695) (lf 8486511179185817124916) (lf 11879702695) (lf 11879702695)) (node (lf 114912724082829) (lf 1103478676869480486) (lf 114912724082829) (lf 114912724082829)) (node (lf 8121147495) (lf 7305703380186586021930) (lf 8121147495) (lf 8121147495))) (node (node (lf 13745439023113) (lf 8265006119719660945432) (lf 13745439023113) (lf 13745439023113)) (node (lf 34638307581975) (lf 8265042167208377647162) (lf 34638307581975) (lf 34638307581975)) (node (lf 8855446076609906966672) (lf 828744803935240200) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 3195157) (lf 7674737355146901635140) (lf 3195157) (lf 3195157)))) (node (node (node (lf 872488965) (lf 810731504870522904) (lf 872488965) (lf 872488965)) (node (lf 3422855203) (lf 8486511165991677591580) (lf 3422855203) (lf 3422855203)) (node (lf 532528) (lf 8412724216084984234060) (lf 532528) (lf 532528)) (node (lf 55531914428452) (lf 7231979437793722482700) (lf 55531914428452) (lf 55531914428452))) (node (node (lf 112711552835717) (lf 102261695397899) (lf 112711552835717) (lf 112711552835717)) (node (lf 1515657) (lf 9150666019036560490540) (lf 1515657) (lf 1515657)) (node (lf 15503794375) (lf 1103472078054785036) (lf 15503794375) (lf 15503794375)) (node (lf 7449960495) (lf 101165405241370) (lf 7449960495) (lf 7449960495))) (node (node (lf 46731190542357) (lf 1117019160485757030) (lf 46731190542357) (lf 46731190542357)) (node (lf 11216124835161333678096) (lf 8264979114614571089974) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 6376005711) (lf 1103492971191943216) (lf 6376005711) (lf 6376005711)) (node (lf 17249018041) (lf 7231979457584931782704) (lf 17249018041) (lf 17249018041))) (node (node (lf 10404098780955983101962) (lf 8855355973274968883224) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 9076626847213796245654) (lf 8486511182484352008250) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14966907031) (lf 7231916385199915925512) (lf 14966907031) (lf 14966907031)) (lf 3178789))) (node (node (node (lf 13221601413) (lf 918820090991050763) (lf 13221601413) (lf 13221601413)) (node (lf 55528894341157) (lf 8486313016404165951532) (lf 55528894341157) (lf 55528894341157)) (node (lf 13624713411) (lf 8855446078252865290324) (lf 13624713411) (lf 13624713411)) (node (lf 16040911047) (lf 6493992585651732906004) (lf 16040911047) (lf 16040911047))) (node (node (lf 81605370723245044590002182) (lf 1008916276754251848) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 837765199679471754) (lf 837768493851426868) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 360328107062231048) (lf 134702523645972) (lf 360328107062231048) (lf 360328107062231048)) (node (lf 132507192107217) (lf 7231979450987862016036) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 86321931657349) (lf 8486204919017992585240) (lf 86321931657349) (lf 86321931657349)) (node (lf 16174686353) (lf 8855337975369133785142) (lf 16174686353) (lf 16174686353)) (node (lf 16040714439) (lf 1103490773510832196) (lf 16040714439) (lf 16040714439)) (node (lf 17248952513) (lf 104465953390654) (lf 17248952513) (lf 17248952513))) (node (node (lf 1946320908) (lf 1116976278525526040) (lf 1946320908) (lf 1946320908)) (node (lf 12416622745) (lf 9150485886046581620800) (lf 12416622745) (lf 12416622745)) (node (lf 66526963769369) (lf 882780299661443080) (lf 66526963769369) (lf 66526963769369)) (lf 3244337))) (node (node (node (lf 79791760533807327459983364) (lf 1035922479140667399) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 125905692565637) (lf 7822284272944942678060) (lf 125905692565637) (lf 125905692565637)) (node (lf 97926681115943860034904068) (lf 1035951066711900256) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 2040039) (lf 909808494495481876) (lf 2040039) (lf 2040039))) (node (node (lf 1187857) (lf 1117004865827602443) (lf 1187857) (lf 1187857)) (node (lf 1062946280693907620) (lf 900818888634728500) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 12175328513094792527882) (lf 1103490770692259866) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 811059) (lf 909828290939273254) (lf 811059) (lf 811059))) (node (node (lf 1237015) (lf 7084369463003828371480) (lf 1237015) (lf 1237015)) (node (lf 12550824099) (lf 9150593966940080570422) (lf 12550824099) (lf 12550824099)) (node (lf 123709085573321) (lf 5534653800828964536328) (lf 123709085573321) (lf 123709085573321)) (node (lf 3260681) (lf 122058139484248) (lf 3260681) (lf 3260681))) (node (node (lf 1826975) (lf 810733701947621404) (lf 1826975) (lf 1826975)) (node (lf 102816351084699) (lf 1116998268758081600) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101321423) (lf 7010429357724455305228) (lf 15101321423) (lf 15101321423)) (lf 3162443))))) (node (node (node (node (node (lf 155653) (lf 3178833) (lf 155653) (lf 155653)) (node (lf 14966579351) (lf 7822239228152575868956) (lf 14966579351) (lf 14966579351)) (node (lf 855786745484361882) (lf 8486421118188385828936) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1843297) (lf 666609716570521612) (lf 1843297) (lf 1843297))) (node (node (lf 10268778629) (lf 1116987274916986924) (lf 10268778629) (lf 10268778629)) (node (lf 10846928735012479320070) (lf 8412616112101741101100) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 125907840311491) (lf 1035953265735155812) (lf 125907840311491) (lf 125907840311491)) (node (lf 16711983305) (lf 738672808166719510) (lf 16711983305) (lf 16711983305))) (node (node (lf 5435957257) (lf 1026937272333533268) (lf 5435957257) (lf 5435957257)) (node (lf 3288719403) (lf 8412634130898297126964) (lf 3288719403) (lf 3288719403)) (node (lf 1679437) (lf 1103473179177041956) (lf 1679437) (lf 1679437)) (node (lf 2007219) (lf 7231979452087373643814) (lf 2007219) (lf 2007219))) (node (node (lf 10256632912558071889926) (lf 8486322012608304431128) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 3557179412) (lf 1035927976967716918) (lf 3557179412) (lf 3557179412)) (node (lf 114912724066449) (lf 630578720528236552) (lf 114912724066449) (lf 114912724066449)) (node (lf 3244301) (lf 882809986475393086) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1204359) (lf 3309935) (lf 1204359) (lf 1204359)) (node (lf 15101075609) (lf 9150485866255372320796) (lf 15101075609) (lf 15101075609)) (node (lf 105015911309471) (lf 1035937872572366920) (lf 105015911309471) (lf 105015911309471)) (node (lf 7181492323) (lf 765688908372852748) (lf 7181492323) (lf 7181492323))) (node (node (lf 42333143932933) (lf 864791193073483830) (lf 42333143932933) (lf 42333143932933)) (node (lf 1515687) (lf 8486511174787770613804) (lf 1515687) (lf 1515687)) (node (lf 8412670172895966150788) (lf 134702523547656) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15906676941) (lf 891795195497594902) (lf 15906676941) (lf 15906676941))) (node (node (lf 10134659219) (lf 1035953265466703883) (lf 10134659219) (lf 10134659219)) (node (lf 16040452267) (lf 1026919678201331764) (lf 16040452267) (lf 16040452267)) (node (lf 114912724033677) (lf 1103496269055787046) (lf 114912724033677) (lf 114912724033677)) (node (lf 2040055) (lf 7231979454286396899370) (lf 2040055) (lf 2040055))) (node (node (lf 10268893333) (lf 7527172385566955733016) (lf 10268893333) (lf 10268893333)) (node (lf 101717107859607) (lf 7822338323837052616762) (lf 101717107859607) (lf 101717107859607)) (node (lf 1744981) (lf 693629115311538184) (lf 1744981) (lf 1744981)) (node (lf 3162391) (lf 936857580050448454) (lf 3162391) (lf 3162391)))) (node (node (node (lf 2483134469) (lf 1035911486239457304) (lf 2483134469) (lf 2483134469)) (node (lf 15235063971) (lf 1026906484061798428) (lf 15235063971) (lf 15235063971)) (node (lf 12953526449) (lf 8486529206778466173004) (lf 12953526449) (lf 12953526449)) (node (lf 15906676901) (lf 7453376395475658784780) (lf 15906676901) (lf 15906676901))) (node (node (lf 7527046286980976582794) (lf 1116994971498381370) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 90067113590792198824411146) (lf 8264961099116549947444) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1646665) (lf 1103489670241091596) (lf 1646665) (lf 1646665)) (node (lf 1080995317645164718) (lf 828753601907441700) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 46732801187861) (lf 136348502524010) (lf 46732801187861) (lf 46732801187861)) (node (lf 12953460911) (lf 7822284278442500816950) (lf 12953460911) (lf 12953460911)) (node (lf 6375989319) (lf 134702926594110) (lf 6375989319) (lf 6375989319)) (node (lf 17181868268) (lf 7674728336952530599984) (lf 17181868268) (lf 17181868268))) (node (node (lf 12550643867) (lf 954846691000483864) (lf 12550643867) (lf 12550643867)) (node (lf 101717107974297) (lf 9150611983537613340730) (lf 101717107974297) (lf 101717107974297)) (node (lf 16510599318) (lf 891813890416492552) (lf 16510599318) (lf 16510599318)) (lf 3211559))) (node (node (node (lf 1105927) (lf 85770967531548) (lf 1105927) (lf 1105927)) (node (lf 12148056227) (lf 7527091331768779194412) (lf 12148056227) (lf 12148056227)) (node (lf 1017924579749298371) (lf 9150611997831264501844) (lf 1017924579749298371) (lf 1017924579749298371)) (node (lf 135805726941351) (lf 882806691967041556) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1695889) (lf 109960491778120) (lf 1695889) (lf 1695889)) (node (lf 26941055082509) (lf 8265006135112823734324) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912455614601) (lf 134700107235348) (lf 114912455614601) (lf 114912455614601)) (node (lf 16175177937) (lf 882795692824231972) (lf 16175177937) (lf 16175177937))) (node (node (lf 117110136316053) (lf 9150359763266782461976) (lf 117110136316053) (lf 117110136316053)) (node (lf 3959857203) (lf 9150503894947532996662) (lf 3959857203) (lf 3959857203)) (node (lf 62127843418185) (lf 1103512763743715396) (lf 62127843418185) (lf 62127843418185)) (node (lf 3195139) (lf 107764488273988) (lf 3195139) (lf 3195139))) (node (node (lf 86321998758028) (lf 8264916049926136627228) (lf 86321998758028) (lf 86321998758028)) (node (lf 16711622809) (lf 8265096213702441074752) (lf 16711622809) (lf 16711622809)) (node (lf 12691900407449987383320) (lf 936823495189987336) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 3178821)))) (node (node (node (node (lf 286731) (lf 3342673) (lf 286731) (lf 286731)) (node (lf 15100797085) (lf 7084387479601361141788) (lf 15100797085) (lf 15100797085)) (node (lf 35738356211743) (lf 8412670170690432434248) (lf 35738356211743) (lf 35738356211743)) (node (lf 6510329936) (lf 7305586270103599759372) (lf 6510329936) (lf 6510329936))) (node (node (lf 13490135177) (lf 918833289358835764) (lf 13490135177) (lf 13490135177)) (node (lf 12282290339) (lf 9150485875051465343020) (lf 12282290339) (lf 12282290339)) (node (lf 112713432342661) (lf 1117018059967381604) (lf 112713432342661) (lf 112713432342661)) (node (lf 2040049) (lf 765694405930991638) (lf 2040049) (lf 2040049))) (node (node (lf 11879456909) (lf 1080980467862077524) (lf 11879456909) (lf 11879456909)) (node (lf 3154468903) (lf 8265096207105371308084) (lf 3154468903) (lf 3154468903)) (node (lf 44535388872717) (lf 1103489671851704356) (lf 44535388872717) (lf 44535388872717)) (node (lf 135256306630834) (lf 7674728331454972461094) (lf 135256306630834) (lf 135256306630834))) (node (node (lf 10268893331) (lf 7379535382582227583000) (lf 10268893331) (lf 10268893331)) (node (lf 99517816152213) (lf 9150666024534118629430) (lf 99517816152213) (lf 99517816152213)) (node (lf 132506252353737) (lf 828743704423596040) (lf 132506252353737) (lf 132506252353737)) (node (lf 3162383) (lf 8191246185913173721150) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1335435) (lf 3219847) (lf 1335435) (lf 1335435)) (node (lf 1008911880251736216) (lf 9150503880653881835548) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 864796144299262110) (lf 1117002666804592712) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 15369789603) (lf 792710506137124876) (lf 15369789603) (lf 15369789603))) (node (node (lf 81000834017446539126980612) (lf 1035927978913873974) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1450149) (lf 8486529189186280128556) (lf 1450149) (lf 1450149)) (node (lf 98531217785703672605851654) (lf 1103492968507588616) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1957999) (lf 999881586957287446) (lf 1957999) (lf 1957999))) (node (node (lf 12013723795) (lf 1117018060974129252) (lf 12013723795) (lf 12013723795)) (node (lf 8781505959783715651750) (lf 8855473082258443518004) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 936861435992506508) (lf 134702523826218) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2023607) (lf 882798991359115306) (lf 2023607) (lf 2023607))) (node (node (lf 12416393367) (lf 8486403077401597247512) (lf 12416393367) (lf 12416393367)) (node (lf 100617327796375) (lf 8265096210403906191418) (lf 100617327796375) (lf 100617327796375)) (node (lf 48384216547348) (lf 7305658325498614562824) (lf 48384216547348) (lf 48384216547348)) (node (lf 3293463) (lf 1071965570348023878) (lf 3293463) (lf 3293463)))) (node (node (node (lf 4630814725) (lf 1116976279532273688) (lf 4630814725) (lf 4630814725)) (node (lf 12013887651) (lf 1116978477548781596) (lf 12013887651) (lf 12013887651)) (node (lf 1597507) (lf 1035940071595622476) (lf 1597507) (lf 1597507)) (node (lf 61029808136231) (lf 8781559983183671934988) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 647185) (lf 105560230330379) (lf 647185) (lf 647185)) (node (lf 102816082665643) (lf 8855256909476329340980) (lf 102816082665643) (lf 102816082665643)) (node (lf 48933703852103) (lf 134699570364428) (lf 48933703852103) (lf 48933703852103)) (node (lf 1974385) (lf 765702102512386084) (lf 1974385) (lf 1974385))) (node (node (lf 83418980840616371454885892) (lf 1117024657037197323) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 11879686289) (lf 9150449851752004452406) (lf 11879686289) (lf 11879686289)) (node (lf 14027448519) (lf 134704134553680) (lf 14027448519) (lf 14027448519)) (node (lf 7919747134) (lf 8191246178216592326704) (lf 7919747134) (lf 7919747134))) (node (node (lf 6862900449933387776138) (lf 8486511163792654336024) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 136902151184567) (lf 7527172407557188288576) (lf 136902151184567) (lf 136902151184567)) (node (lf 66526963769429) (lf 7305766411889671651336) (lf 66526963769429) (lf 66526963769429)) (lf 3326247))) (node (node (node (lf 581639) (lf 1116978477548142603) (lf 581639) (lf 581639)) (node (lf 12148121765) (lf 819749697295401004) (lf 12148121765) (lf 12148121765)) (node (lf 55530505183301) (lf 1080980466318524500) (lf 55530505183301) (lf 55530505183301)) (node (lf 16711999717) (lf 1071957876316946452) (lf 16711999717) (lf 16711999717))) (node (node (lf 1302663) (lf 1117002668079775816) (lf 1302663) (lf 1302663)) (node (lf 97318390292621) (lf 8855301945472603127860) (lf 97318390292621) (lf 97318390292621)) (node (lf 13490495625) (lf 134702523662358) (lf 13490495625) (lf 13490495625)) (node (lf 16174948529) (lf 828755801064947750) (lf 16174948529) (lf 16174948529))) (node (node (lf 117110136283269) (lf 7822230218754297856024) (lf 117110136283269) (lf 117110136283269)) (node (lf 12282405043) (lf 954863183674900534) (lf 12282405043) (lf 12282405043)) (node (lf 101553310987325458780586000) (lf 1103496271471706186) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3293443) (lf 108863999901766) (lf 3293443) (lf 3293443))) (node (node (lf 6375596059) (lf 9150359765465805717532) (lf 6375596059) (lf 6375596059)) (node (lf 34088820293674) (lf 9150539929242110165056) (lf 34088820293674) (lf 34088820293674)) (node (lf 14899822746) (lf 5534689831825006821388) (lf 14899822746) (lf 14899822746)) (lf 3342661)))) (node (node (node (node (lf 548899) (lf 3277145) (lf 548899) (lf 548899)) (node (lf 10537345169) (lf 8855274910680699322396) (lf 10537345169) (lf 10537345169)) (node (lf 4228341815) (lf 9150539933640156676168) (lf 4228341815) (lf 4228341815)) (node (lf 15101321425) (lf 7453178237092054122508) (lf 15101321425) (lf 15101321425))) (node (node (lf 221195) (lf 1026919677798285323) (lf 221195) (lf 221195)) (node (lf 15503646887) (lf 9150503889449974857772) (lf 15503646887) (lf 15503646887)) (node (lf 125908377247941) (lf 1117024657037197418) (lf 125908377247941) (lf 125908377247941)) (node (lf 61030076604459) (lf 882806692101259286) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1450129) (lf 1117009265149542484) (lf 1450129) (lf 1450129)) (node (lf 7449468967) (lf 8855392017465150701620) (lf 7449468967) (lf 7449468967)) (node (lf 43985633050636) (lf 134701180977188) (lf 43985633050636) (lf 43985633050636)) (node (lf 2007221) (lf 8191246172719034187814) (lf 2007221) (lf 2007221))) (node (node (lf 12282224791) (lf 9150422813661565763608) (lf 12282224791) (lf 12282224791)) (node (lf 1098977826827436180) (lf 8412580091001303466042) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 8855446076609906966728) (lf 8191020976244990836744) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 3293455) (lf 936853182003937342) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1597603) (lf 702645113813434392) (lf 1597603) (lf 1597603)) (node (lf 1335331) (lf 8855392004271011168284) (lf 1335331) (lf 1335331)) (node (lf 4362584112) (lf 954875278302806092) (lf 4362584112) (lf 4362584112)) (node (lf 1876069) (lf 936849886958714892) (lf 1876069) (lf 1876069))) (node (node (lf 112711552868493) (lf 900822189115768890) (lf 112711552868493) (lf 112711552868493)) (node (lf 12416589961) (lf 1035922479409578028) (lf 12416589961) (lf 12416589961)) (node (lf 13490512067) (lf 1103512759717183496) (lf 13490512067) (lf 13490512067)) (node (lf 62129856897071) (lf 7674611231267590848538) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 29138736029715) (lf 126450951569419) (lf 29138736029715) (lf 29138736029715)) (node (lf 62126769446929) (lf 9150666023434607001652) (lf 62126769446929) (lf 62126769446929)) (node (lf 1695823) (lf 134702523875376) (lf 1695823) (lf 1695823)) (node (lf 8121139288) (lf 936849889374634032) (lf 8121139288) (lf 8121139288))) (node (node (lf 828746454143238280) (lf 7822338305145354944536) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 7010591510958326464662) (lf 8855392020763685584954) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16376307860) (lf 7674611221371986198536) (lf 16376307860) (lf 16376307860)) (node (lf 3244315) (lf 1071971067906162768) (lf 3244315) (lf 3244315)))) (node (node (node (lf 13221568645) (lf 837755296490422283) (lf 13221568645) (lf 13221568645)) (node (lf 29140078338083) (lf 7527082324569524437036) (lf 29140078338083) (lf 29140078338083)) (node (lf 5033746499) (lf 8412724220483030745172) (lf 5033746499) (lf 5033746499)) (node (lf 15504007367) (lf 7453160227091591118868) (lf 15504007367) (lf 15504007367))) (node (node (lf 385055) (lf 918844284475113544) (lf 385055) (lf 385055)) (node (lf 783720904639398026) (lf 7822257255745224917044) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 44535120437257) (lf 1103472078591655956) (lf 44535120437257) (lf 44535120437257)) (node (lf 62129789599792) (lf 891813892295540772) (lf 62129789599792) (lf 62129789599792))) (node (node (lf 99516339626131) (lf 7822122132363240767512) (lf 99516339626131) (lf 99516339626131)) (node (lf 132503030833297) (lf 8412616117599299239990) (lf 132503030833297) (lf 132503030833297)) (node (lf 14966972619) (lf 1103489673596534846) (lf 14966972619) (lf 14966972619)) (node (lf 17249018081) (lf 882809992917844030) (lf 17249018081) (lf 17249018081))) (node (node (lf 1946370068) (lf 8486529178191163850776) (lf 1946370068) (lf 1946370068)) (node (lf 12953526453) (lf 8486403099391829803072) (lf 12953526453) (lf 12953526453)) (node (lf 66526426865689) (lf 8781505937789120135176) (lf 66526426865689) (lf 66526426865689)) (lf 3309867))) (node (node (node (lf 1630343) (lf 837764092583575563) (lf 1630343) (lf 1630343)) (node (lf 15369412773) (lf 8264979109117012951084) (lf 15369412773) (lf 15369412773)) (node (lf 97926681079912863791333380) (lf 1026943867457142880) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16175128777) (lf 891794095985967124) (lf 16175128777) (lf 16175128777))) (node (node (lf 1695903) (lf 1080976068271767563) (lf 1695903) (lf 1695903)) (node (lf 130304007577741) (lf 8265042163909842763828) (lf 130304007577741) (lf 130304007577741)) (node (lf 12175202411205714526218) (lf 1103473178505953306) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 974931) (lf 855785095410728998) (lf 974931) (lf 974931))) (node (node (lf 7822230218758660702340) (lf 8855247886883911794712) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12550856883) (lf 8486511180285328752694) (lf 12550856883) (lf 12550856883)) (node (lf 114912858317001) (lf 134705073340504) (lf 114912858317001) (lf 114912858317001)) (node (lf 3178761) (lf 111063023157322) (lf 3178761) (lf 3178761))) (node (node (lf 1302683) (lf 7822230220953321111580) (lf 1302683) (lf 1302683)) (node (lf 105015911276715) (lf 8855464081656258527296) (lf 105015911276715) (lf 105015911276715)) (node (lf 6510338079) (lf 6272559594774731063308) (lf 6510338079) (lf 6510338079)) (lf 3260743)))) (node (node (node (node (lf 1204357) (lf 3244383) (lf 1204357) (lf 1204357)) (node (lf 15100780689) (lf 7822320292945868685340) (lf 15100780689) (lf 15100780689)) (node (lf 106115691405471) (lf 8486529204579442917448) (lf 106115691405471) (lf 106115691405471)) (node (lf 1859683) (lf 7305658327697637818380) (lf 1859683) (lf 1859683))) (node (node (lf 1269899) (lf 1116991672695062580) (lf 1269899) (lf 1269899)) (node (lf 1368229) (lf 954857686116761644) (lf 1368229) (lf 1368229)) (node (lf 8412670172896167502018) (lf 1103472077786349576) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 58830449360938) (lf 1071957876451164182) (lf 58830449360938) (lf 58830449360938))) (node (node (lf 1543675923) (lf 123152416636939) (lf 1543675923) (lf 1543675923)) (node (lf 12819243183) (lf 1008905279691817012) (lf 12819243183) (lf 12819243183)) (node (lf 130305886871749) (lf 134702523793446) (lf 130305886871749) (lf 130305886871749)) (node (lf 8121147447) (lf 792726998811541546) (lf 8121147447) (lf 8121147447))) (node (node (lf 48929945346069) (lf 8412580072309605793816) (lf 48929945346069) (lf 48929945346069)) (node (lf 65424633159703) (lf 8412616119798322495546) (lf 65424633159703) (lf 65424633159703)) (node (lf 8855446076609906933904) (lf 7231799291609604079624) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 3227925) (lf 891820484265033796) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1409359877) (lf 810731505138958360) (lf 1409359877) (lf 1409359877)) (node (lf 2886000675) (lf 1008892085552283676) (lf 2886000675) (lf 2886000675)) (node (lf 106115691389105) (lf 8486511192379956658252) (lf 106115691389105) (lf 106115691389105)) (node (lf 6778552356) (lf 7453340366678639755276) (lf 6778552356) (lf 6778552356))) (node (node (lf 112711552966797) (lf 1080966172666970123) (lf 112711552966797) (lf 112711552966797)) (node (lf 828759099600830600) (lf 6863008549512073887796) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 13893165251) (lf 1103473177566429196) (lf 13893165251) (lf 13893165251)) (node (lf 110620845065368920025317422) (lf 7674701303260138422298) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 29138736029701) (lf 1117019159478976523) (lf 29138736029701) (lf 29138736029701)) (node (lf 11216124835161333661712) (lf 8412553067204515938358) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 7449747535) (lf 1103496269726875696) (lf 7449747535) (lf 7449747535)) (node (lf 1153058410315284664) (lf 7305766433879904206896) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10404224882845061103626) (lf 9150503878454858579992) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 9076653869361651826838) (lf 1008908578226700346) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16577716375) (lf 7674638242969750470664) (lf 16577716375) (lf 16577716375)) (lf 3195173))) (node (node (node (lf 11074183301) (lf 954848891969896476) (lf 11074183301) (lf 11074183301)) (node (lf 55528894275589) (lf 810742498040643628) (lf 55528894275589) (lf 55528894275589)) (node (lf 15235326147) (lf 9150593983432754987092) (lf 15235326147) (lf 15235326147)) (node (lf 16040911015) (lf 828753600833699860) (lf 16040911015) (lf 16040911015))) (node (node (lf 1187979) (lf 1026930675263766600) (lf 1187979) (lf 1187979)) (node (lf 1417261) (lf 8855274923874838855732) (lf 1417261) (lf 1417261)) (node (lf 114912455614661) (lf 1103486372243030036) (lf 114912455614661) (lf 114912455614661)) (node (lf 17248952559) (lf 7305766427282834440228) (lf 17248952559) (lf 17248952559))) (node (node (lf 99516339658901) (lf 9150287705672744402968) (lf 99516339658901) (lf 99516339658901)) (node (lf 132504104607889) (lf 9150485880549023481910) (lf 132504104607889) (lf 132504104607889)) (node (lf 16040845519) (lf 1103492972534120516) (lf 16040845519) (lf 16040845519)) (node (lf 17248821441) (lf 1071961177267748926) (lf 17248821441) (lf 17248821441))) (node (node (lf 10537361557) (lf 9150666008041444212760) (lf 10537361557) (lf 10537361557)) (node (lf 16711622837) (lf 7822338327135587500096) (lf 16711622837) (lf 16711622837)) (node (lf 66526426767385) (lf 7674737322161552801800) (lf 66526426767385) (lf 66526426767385)) (lf 3260721))) (node (node (node (lf 9740205138888510980100) (lf 94565113888779) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 125906229436549) (lf 8855301941074556616748) (lf 125906229436549) (lf 125906229436549)) (node (lf 112713432342723) (lf 9150621011627589025888) (lf 112713432342723) (lf 112713432342723)) (node (lf 1892553) (lf 936830092259754004) (lf 1892553) (lf 1892553))) (node (node (lf 1140957193) (lf 1117004867103031372) (lf 1140957193) (lf 1140957193)) (node (lf 1062946280693907596) (lf 8855337974269622157364) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 13893214411) (lf 1103492969715548186) (lf 13893214411) (lf 13893214411)) (node (lf 679987) (lf 936849888703545382) (lf 679987) (lf 679987))) (node (node (lf 30238650343447) (lf 7379517368183718068248) (lf 30238650343447) (lf 30238650343447)) (node (lf 12550824083) (lf 8486529194683838267446) (lf 12550824083) (lf 12550824083)) (node (lf 132505178595529) (lf 6272523563778688778248) (lf 132505178595529) (lf 132505178595529)) (node (lf 3293449) (lf 130854232637528) (lf 3293449) (lf 3293449))) (node (node (lf 10671579287) (lf 8855247889082935050268) (lf 10671579287) (lf 10671579287)) (node (lf 104466155454634) (lf 9150666030031676768320) (lf 104466155454634) (lf 104466155454634)) (node (lf 15101321423) (lf 7231790286609372577804) (lf 15101321423) (lf 15101321423)) (lf 3195211))))) (node (node (node (node (node (lf 286725) (lf 3211601) (lf 286725) (lf 286725)) (node (lf 14966841503) (lf 8264961085922410414108) (lf 14966841503) (lf 14966841503)) (node (lf 1564735) (lf 918844282260521032) (lf 1564735) (lf 1564735)) (node (lf 53332690018385) (lf 8191020978444014092300) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 13490004101) (lf 864790093561856052) (lf 13490004101) (lf 13490004101)) (node (lf 10847144907794593103878) (lf 8486403088396713525292) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 125908377182403) (lf 8855473108646722584676) (lf 125908377182403) (lf 125908377182403)) (node (lf 2040037) (lf 828753600967917590) (lf 2040037) (lf 2040037))) (node (node (lf 5436219409) (lf 1026937269984591883) (lf 5436219409) (lf 5436219409)) (node (lf 3288719399) (lf 8486421107193269551156) (lf 3288719399) (lf 3288719399)) (node (lf 44535388921925) (lf 1103475378200330276) (lf 44535388921925) (lf 44535388921925)) (node (lf 2023651) (lf 855775194571587622) (lf 2023651) (lf 2023651))) (node (node (lf 10256632915856673923078) (lf 8855256894083166552088) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 29140413874196) (lf 9150620988537844842550) (lf 29140413874196) (lf 29140413874196)) (node (lf 132506252353741) (lf 8781280757807751200776) (lf 132506252353741) (lf 132506252353741)) (node (lf 3260685) (lf 8781532989073698357310) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1335431) (lf 3342703) (lf 1335431) (lf 1335431)) (node (lf 15101075601) (lf 8412634117704157593628) (lf 15101075601) (lf 15101075601)) (node (lf 7084410014100092207262) (lf 8855473093253559795784) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 6913024067) (lf 828759097855049740) (lf 6913024067) (lf 6913024067))) (node (node (lf 42334217805837) (lf 864791188308672523) (lf 42334217805837) (lf 42334217805837)) (node (lf 1368201) (lf 1008900881645305900) (lf 1368201) (lf 1368201)) (node (lf 8412670172896167501956) (lf 1103486371437723656) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 15906676909) (lf 8191246163922941165590) (lf 15906676909) (lf 15906676909))) (node (node (lf 10403094675) (lf 125351439925259) (lf 10403094675) (lf 10403094675)) (node (lf 12819226791) (lf 8855464075059188760628) (lf 12819226791) (lf 12819226791)) (node (lf 130306155323533) (lf 134701315194918) (lf 130306155323533) (lf 130306155323533)) (node (lf 16712130743) (lf 7674701312056231444522) (lf 16712130743) (lf 16712130743))) (node (node (lf 84122774184073) (lf 7822320290746845429784) (lf 84122774184073) (lf 84122774184073)) (node (lf 135802102669463) (lf 8265060181606887161914) (lf 135802102669463) (lf 135802102669463)) (node (lf 48933972369429) (lf 738665111585325064) (lf 48933972369429) (lf 48933972369429)) (node (lf 3211543) (lf 8191291226307494019142) (lf 3211543) (lf 3211543)))) (node (node (node (lf 4630618117) (lf 83571944275992) (lf 4630618117) (lf 4630618117)) (node (lf 11476983971) (lf 9150611967044938924060) (lf 11476983971) (lf 11476983971)) (node (lf 17248559289) (lf 1026932872340865100) (lf 17248559289) (lf 17248559289)) (node (lf 15369543845) (lf 7674737324360576057356) (lf 15369543845) (lf 15369543845))) (node (node (lf 7527046286980775231620) (lf 900825487650652224) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 90068884478223274941366282) (lf 8412535051706494795828) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535120453701) (lf 1103490769752735756) (lf 44535120453701) (lf 44535120453701)) (node (lf 131957436039342) (lf 7305658340891777351716) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 83417800140907063963435012) (lf 136347495776267) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 16174686383) (lf 8265006136212335362102) (lf 16174686383) (lf 16174686383)) (node (lf 7449731143) (lf 134703329247300) (lf 7449731143) (lf 7449731143)) (node (lf 7986864191) (lf 882802289893998640) (lf 7986864191) (lf 7986864191))) (node (node (lf 10671579283) (lf 8855392002071987912728) (lf 10671579283) (lf 10671579283)) (node (lf 136901614297269) (lf 9150620990736868098106) (lf 136901614297269) (lf 136901614297269)) (node (lf 16510402710) (lf 936849886690279432) (lf 16510402710) (lf 16510402710)) (lf 3227943))) (node (node (node (lf 73735) (lf 85769020735499) (lf 73735) (lf 73735)) (node (lf 15369281699) (lf 7822239236948668891180) (lf 15369281699) (lf 15369281699)) (node (lf 1613893) (lf 1035944469642133588) (lf 1613893) (lf 1613893)) (node (lf 131407143297191) (lf 891813891221798932) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1302667) (lf 1080973870792310856) (lf 1302667) (lf 1302667)) (node (lf 26391299309580) (lf 8412580087702768582708) (lf 26391299309580) (lf 26391299309580)) (node (lf 13490512009) (lf 1103503964429336596) (lf 13490512009) (lf 13490512009)) (node (lf 132507057660081) (lf 7674737337554715590692) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 99516339626117) (lf 6715425574329711493144) (lf 99516339626117) (lf 99516339626117)) (node (lf 3557187619) (lf 8265096208204882935862) (lf 3557187619) (lf 3557187619)) (node (lf 62128917192781) (lf 1103496271203270726) (lf 62128917192781) (lf 62128917192781)) (node (lf 3227907) (lf 999906881764573252) (lf 3227907) (lf 3227907))) (node (node (lf 1302559) (lf 8412490002516081475612) (lf 1302559) (lf 1302559)) (node (lf 9150449853405433594008) (lf 8412670166292385923136) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 14966939803) (lf 8781587002582412951560) (lf 14966939803) (lf 14966939803)) (lf 3195205)))) (node (node (node (node (lf 548875) (lf 3178841) (lf 548875) (lf 548875)) (node (lf 12953313433) (lf 8264979100320919928860) (lf 12953313433) (lf 12953313433)) (node (lf 4362592311) (lf 8486457146985404858440) (lf 4362592311) (lf 4362592311)) (node (lf 53332622901328) (lf 675616915825278988) (lf 53332622901328) (lf 53332622901328))) (node (node (lf 7379382255801213173892) (lf 954862086109429812) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 15503515811) (lf 7822338316140471222316) (lf 15503515811) (lf 15503515811)) (node (lf 125908377215173) (lf 9150666049822886068324) (lf 125908377215173) (lf 125908377215173)) (node (lf 1974473) (lf 7305703369191469744150) (lf 1974473) (lf 1974473))) (node (node (lf 14026940557) (lf 1117009263874179079) (lf 14026940557) (lf 14026940557)) (node (lf 4228243499) (lf 8412670159695316156468) (lf 4228243499) (lf 4228243499)) (node (lf 43985633099844) (lf 1103490771363348516) (lf 43985633099844) (lf 43985633099844)) (node (lf 2040053) (lf 882796792335859750) (lf 2040053) (lf 2040053))) (node (node (lf 10671562903) (lf 8264979098121896673304) (lf 10671562903) (lf 10671562903)) (node (lf 101716973625493) (lf 7379562422871689527354) (lf 101716973625493) (lf 101716973625493)) (node (lf 123709085524113) (lf 7305577260705321746440) (lf 123709085524113) (lf 123709085524113)) (node (lf 3211535) (lf 8781541996272953114686) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1597579) (lf 83571943604235) (lf 1597579) (lf 1597579)) (node (lf 1008911880251736208) (lf 8412670146501176623132) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 864796144030826654) (lf 9150666034429723279432) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15504007363) (lf 855785093665898508) (lf 15504007363) (lf 15504007363))) (node (node (lf 112709673787525) (lf 1080963973643681803) (lf 112709673787525) (lf 112709673787525)) (node (lf 12416491657) (lf 1026915280154820652) (lf 12416491657) (lf 12416491657)) (node (lf 12027736542807803314182) (lf 1103496267042521096) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 62129856929895) (lf 1071939182068957206) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 12013756563) (lf 1117018059967332363) (lf 12013756563) (lf 12013756563)) (node (lf 1450033) (lf 9150620987438333214772) (lf 1450033) (lf 1450033)) (node (lf 1062963875027697804) (lf 1103489672254357546) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 2039929) (lf 936842186887659562) (lf 2039929) (lf 2039929))) (node (node (lf 101715094462601) (lf 900803495471939608) (lf 101715094462601) (lf 101715094462601)) (node (lf 105015642742935) (lf 8412670162993851039802) (lf 105015642742935) (lf 105015642742935)) (node (lf 46734747664404) (lf 7674593206973476683784) (lf 46734747664404) (lf 46734747664404)) (node (lf 3326231) (lf 936859779073704010) (lf 3326231) (lf 3326231)))) (node (node (node (lf 9463472261) (lf 774704900767711243) (lf 9463472261) (lf 9463472261)) (node (lf 15235113123) (lf 9150666010240467468316) (lf 15235113123) (lf 15235113123)) (node (lf 4765294659) (lf 9150621000632472748108) (lf 4765294659) (lf 4765294659)) (node (lf 531485236082262086) (lf 936825694213242892) (lf 531485236082262086) (lf 531485236082262086))) (node (node (lf 253963) (lf 1080969472745799744) (lf 253963) (lf 253963)) (node (lf 102815948431523) (lf 9150404814656219037748) (lf 102815948431523) (lf 102815948431523)) (node (lf 44535120453641) (lf 1103503963892465676) (lf 44535120453641) (lf 44535120453641)) (node (lf 62129856716849) (lf 7305703376888051138596) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 83418980840616371656237060) (lf 1117024658312331376) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 16174686381) (lf 7527172402059630149686) (lf 16174686381) (lf 16174686381)) (node (lf 14966989007) (lf 16443179096) (lf 14966989007) (lf 14966989007)) (node (lf 7919616062) (lf 936845485422542896) (lf 7919616062) (lf 7919616062))) (node (node (lf 1286173) (lf 1008889886529028120) (lf 1286173) (lf 1286173)) (node (lf 12416639129) (lf 7822320312737077985344) (lf 12416639129) (lf 12416639129)) (node (lf 53332287332377) (lf 7674701293364533772296) (lf 53332287332377) (lf 53332287332377)) (lf 3162411))) (node (node (node (lf 1122439) (lf 810742494416699399) (lf 1122439) (lf 1122439)) (node (lf 11611185285) (lf 8855256905078282829868) (lf 11611185285) (lf 11611185285)) (node (lf 55531042054213) (lf 1117009263874359380) (lf 55531042054213) (lf 55531042054213)) (node (lf 15504023753) (lf 7231979442191768993812) (lf 15504023753) (lf 15504023753))) (node (node (lf 1433735) (lf 1026932871938015243) (lf 1433735) (lf 1433735)) (node (lf 95119232770189) (lf 9150449850652492824628) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027399305) (lf 1103489670912180246) (lf 14027399305) (lf 14027399305)) (node (lf 141303419117745) (lf 8781415882289246978086) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 6641530511650192507012) (lf 8264952076524132401176) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12550840499) (lf 8855392018564662329398) (lf 12550840499) (lf 12550840499)) (node (lf 101553901283135817486237712) (lf 134703731114058) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3318163) (lf 999907981276201030) (lf 3318163) (lf 3318163))) (node (node (lf 4228112407) (lf 6715425576528734748700) (lf 4228112407) (lf 4228112407)) (node (lf 34088820293658) (lf 8412724209487914467392) (lf 34088820293658) (lf 34088820293658)) (node (lf 1654938) (lf 5682263784414951669772) (lf 1654938) (lf 1654938)) (lf 3162439)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342681) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12953297049) (lf 9150422815860589019164) (lf 12953297049) (lf 12953297049)) (node (lf 4228309023) (lf 8412724213885960978504) (lf 4228309023) (lf 4228309023)) (node (lf 17248821471) (lf 8781343810401557757964) (lf 17248821471) (lf 17248821471))) (node (node (lf 352267) (lf 1035926879402246196) (lf 352267) (lf 352267)) (node (lf 8486322024707295297670) (lf 8265096202707324796972) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 117111747289221) (lf 1103458883646619656) (lf 117111747289221) (lf 117111747289221)) (node (lf 60480320979018) (lf 891813891356016662) (lf 60480320979018) (lf 60480320979018))) (node (node (lf 1712273) (lf 1026943869403299936) (lf 1712273) (lf 1712273)) (node (lf 7449600047) (lf 9150539922645040398388) (lf 7449600047) (lf 7449600047)) (node (lf 114912724082885) (lf 1103503965503078436) (lf 114912724082885) (lf 114912724082885)) (node (lf 2023543) (lf 936839987864404006) (lf 2023543) (lf 2023543))) (node (node (lf 6715326495144419672198) (lf 7379562404179991855128) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1098979476296204436) (lf 8486367067296275890234) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 8265082710607389065360) (lf 8781316786604770230280) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3326223) (lf 8781587032269226901566) (lf 3326223) (lf 3326223)))) (node (node (node (lf 7158066364012550996100) (lf 702645114081869848) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 2617548835) (lf 9150539909450900865052) (lf 2617548835) (lf 2617548835)) (node (lf 532542) (lf 8855392030659290234956) (lf 532542) (lf 532542)) (node (lf 6778798148) (lf 101164465717260) (lf 6778798148) (lf 6778798148))) (node (node (lf 95118293049477) (lf 1008908580441292858) (lf 95118293049477) (lf 95118293049477)) (node (lf 1515697) (lf 9150620983040286703660) (lf 1515697) (lf 1515697)) (node (lf 127007083520195) (lf 1103463281961631756) (lf 127007083520195) (lf 127007083520195)) (node (lf 7449960551) (lf 7305703371390492999706) (lf 7449960551) (lf 7449960551))) (node (node (lf 29139004465171) (lf 1080990361923141643) (lf 29139004465171) (lf 29139004465171)) (node (lf 11215908654132681342992) (lf 7379535399074901999670) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 5436465227) (lf 1103489672657010736) (lf 5436465227) (lf 5436465227)) (node (lf 991320) (lf 101166881636400) (lf 991320) (lf 991320))) (node (node (lf 1269787) (lf 8265060162915189489688) (lf 1269787) (lf 1269787)) (node (lf 9076653869361651925158) (lf 9150539925943575281722) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 134154714382484) (lf 765686709349597192) (lf 134154714382484) (lf 134154714382484)) (lf 3277083))) (node (node (node (lf 10000375941) (lf 864776894657298443) (lf 10000375941) (lf 10000375941)) (node (lf 55528894275619) (lf 8264952087519248678956) (lf 55528894275619) (lf 55528894275619)) (node (lf 3615931174303144902723) (lf 8486511196778003169364) (lf 3615931174303144902723) (lf 3615931174303144902723)) (node (lf 15504007335) (lf 8781325800401094754324) (lf 15504007335) (lf 15504007335))) (node (node (lf 647199) (lf 954873081225707592) (lf 647199) (lf 647199)) (node (lf 837765199746654346) (lf 8264979113515059462196) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 48933166948361) (lf 1103473178103300116) (lf 48933166948361) (lf 48933166948361)) (node (lf 7583957040) (lf 936849888569327652) (lf 7583957040) (lf 7583957040))) (node (node (lf 117108525670547) (lf 8264843990133075312664) (lf 117108525670547) (lf 117108525670547)) (node (lf 12953460881) (lf 8486403093894271664182) (lf 12953460881) (lf 12953460881)) (node (lf 16040714443) (lf 1103496270666399806) (lf 16040714443) (lf 16040714443)) (node (lf 17249018049) (lf 891817192172601406) (lf 17249018049) (lf 17249018049))) (node (node (lf 1946370060) (lf 9150611964845915668504) (lf 1946370060) (lf 1946370060)) (node (lf 106115288703129) (lf 900825485704495168) (lf 106115288703129) (lf 106115288703129)) (node (lf 66526963769417) (lf 7305793433487435923464) (lf 66526963769417) (lf 66526963769417)) (lf 3178801))) (node (node (node (lf 40133852209157) (lf 900814488306286599) (lf 40133852209157) (lf 40133852209157)) (node (lf 15369281669) (lf 9150422824656682041388) (lf 15369281669) (lf 15369281669)) (node (lf 97926681115941660810297348) (lf 8855464099248444571744) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1974503) (lf 8191246162823429537812) (lf 1974503) (lf 1974503))) (node (node (lf 1695919) (lf 1117004865827602439) (lf 1695919) (lf 1695919)) (node (lf 130303739076749) (lf 8412616116499787612212) (lf 130303739076749) (lf 130303739076749)) (node (lf 99740291179273090748661770) (lf 134702523695130) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 974899) (lf 882806693175001126) (lf 974899) (lf 974899))) (node (node (lf 7822230220957683957892) (lf 9150395792063801491480) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12282388643) (lf 1008906379203444790) (lf 12282388643) (lf 12282388643)) (node (lf 123709085573325) (lf 134706147213400) (lf 123709085573325) (lf 123709085573325)) (node (lf 3211529) (lf 114361558040656) (lf 3211529) (lf 3211529))) (node (node (lf 1302679) (lf 8412526031313100505116) (lf 1302679) (lf 1302679)) (node (lf 105015911276699) (lf 9150611986836148224064) (lf 105015911276699) (lf 105015911276699)) (node (lf 1576312652513787934) (lf 6493920523659648335884) (lf 1576312652513787934) (lf 1576312652513787934)) (lf 3293511)))) (node (node (node (node (lf 1335429) (lf 3318163) (lf 1335429) (lf 1335429)) (node (lf 15101075613) (lf 8265042150715703230492) (lf 15101075613) (lf 15101075613)) (node (lf 106115691372719) (lf 1026930673317609544) (lf 106115691372719) (lf 106115691372719)) (node (lf 6913040483) (lf 828755799320117260) (lf 6913040483) (lf 6913040483))) (node (node (lf 1400971) (lf 1116991671687872523) (lf 1400971) (lf 1400971)) (node (lf 12416589991) (lf 8855392013067104190508) (lf 12416589991) (lf 12416589991)) (node (lf 7822338331541218279556) (lf 1103473177297993736) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16175177957) (lf 7305793441184017317910) (lf 16175177957) (lf 16175177957))) (node (node (lf 1812111379) (lf 1080987064931844192) (lf 1812111379) (lf 1812111379)) (node (lf 16040468655) (lf 8855446060660679245876) (lf 16040468655) (lf 16040468655)) (node (lf 112713566560397) (lf 1103489671985922086) (lf 112713566560397) (lf 112713566560397)) (node (lf 974951) (lf 936849888971980842) (lf 974951) (lf 974951))) (node (node (lf 48929945346057) (lf 8486367048604578218008) (lf 48929945346057) (lf 48929945346057)) (node (lf 101717107957911) (lf 900822187169611834) (lf 101717107957911) (lf 101717107957911)) (node (lf 8855446076609772716176) (lf 7674521149379438624776) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 3277077) (lf 8191246189211708604484) (lf 3277077) (lf 3277077)))) (node (node (node (lf 2483101701) (lf 900803497418096664) (lf 2483101701) (lf 2483101701)) (node (lf 11208532131) (lf 8855446047466539712540) (lf 11208532131) (lf 11208532131)) (node (lf 12953575609) (lf 1008918473831350348) (lf 12953575609) (lf 12953575609)) (node (lf 15369789637) (lf 7674701295563557027852) (lf 15369789637) (lf 15369789637))) (node (node (lf 6346382602072256233604) (lf 1116994970222804999) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1400875) (lf 7084369478396991160372) (lf 1400875) (lf 1400875)) (node (lf 15503777987) (lf 1103478675124649996) (lf 15503777987) (lf 15503777987)) (node (lf 132507192058031) (lf 7305793443383040573466) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 46732801155093) (lf 1117019160754192486) (lf 46732801155093) (lf 46732801155093)) (node (lf 11879702701) (lf 8486340043499488362550) (lf 11879702701) (lf 11879702701)) (node (lf 5302214727) (lf 134701986283568) (lf 5302214727) (lf 5302214727)) (node (lf 2105589) (lf 7674701315354766327856) (lf 2105589) (lf 2105589))) (node (node (lf 10671595675) (lf 8265096191712208519192) (lf 10671595675) (lf 10671595675)) (node (lf 9076653868811560468630) (lf 8855446063959214129210) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16577519767) (lf 792708307113869320) (lf 16577519767) (lf 16577519767)) (lf 3227941))) (node (node (node (lf 13221666949) (lf 954848892238331932) (lf 13221666949) (lf 13221666949)) (node (lf 10773132750418740527108) (lf 9150395803058917769260) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 13624729795) (lf 8486529211176512684116) (lf 13624729795) (lf 13624729795)) (node (lf 16577781959) (lf 6494019607249497178132) (lf 16577781959) (lf 16577781959))) (node (node (lf 1187975) (lf 1026930675532202056) (lf 1187975) (lf 1187975)) (node (lf 26941055131685) (lf 9150422829054728552500) (lf 26941055131685) (lf 26941055131685)) (node (lf 13490512069) (lf 1103489670777962516) (lf 13490512069) (lf 13490512069)) (node (lf 16175194321) (lf 7674701308757696561188) (lf 16175194321) (lf 16175194321))) (node (node (lf 117108525703317) (lf 7379472332187444281368) (lf 117108525703317) (lf 117108525703317)) (node (lf 8855301943827497320592) (lf 7822338321638029361206) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1712209) (lf 1103496271069052996) (lf 1712209) (lf 1712209)) (node (lf 1157561459784024256) (lf 891820490707484740) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 10537361549) (lf 6641602571436743295004) (lf 10537361549) (lf 10537361549)) (node (lf 12953526425) (lf 8412634137495366893632) (lf 12953526425) (lf 12953526425)) (node (lf 12691900407449987481672) (lf 891787498916200456) (lf 12691900407449987481672) (lf 12691900407449987481672)) (lf 3309873))) (node (node (node (lf 9740205143286557491204) (lf 1116987273641295879) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 8412526040113556504708) (lf 9150449846254446313516) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 117111478853827) (lf 1080987063388291168) (lf 117111478853827) (lf 117111478853827)) (node (lf 16712081637) (lf 999880487445659668) (lf 16712081637) (lf 16712081637))) (node (node (lf 3288473613) (lf 1008922871206674439) (lf 3288473613) (lf 3288473613)) (node (lf 1062944631225090188) (lf 9150485879449511854132) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 13758980291) (lf 1103496268250480666) (lf 13758980291) (lf 13758980291)) (node (lf 64877763379250) (lf 101166210547750) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 30238650327059) (lf 7822239225953552613400) (lf 30238650327059) (lf 30238650327059)) (node (lf 6863008549520194945170) (lf 1026920777712959542) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 132506252353743) (lf 6493884492663606050824) (lf 132506252353743) (lf 132506252353743)) (node (lf 3326217) (lf 7305793463174249873470) (lf 3326217) (lf 3326217))) (node (node (lf 12819095707) (lf 9150395794262824747036) (lf 12819095707) (lf 12819095707)) (node (lf 104466155454618) (lf 7822338331533634011208) (lf 104466155454618) (lf 104466155454618)) (node (lf 15101321375) (lf 7305577262904345001996) (lf 15101321375) (lf 15101321375)) (lf 3244363))))) (node (node (node (node (node (lf 548869) (lf 3244369) (lf 548869) (lf 548869)) (node (lf 10671595673) (lf 8412535038512355262492) (lf 10671595673) (lf 10671595673)) (node (lf 35738356244535) (lf 9150503904843137646664) (lf 35738356244535) (lf 35738356244535)) (node (lf 53332622901328) (lf 8781316788803793485836) (lf 53332622901328) (lf 53332622901328))) (node (node (lf 10268844169) (lf 864790088797028363) (lf 10268844169) (lf 10268844169)) (node (lf 10847144912193109417990) (lf 900814490588217388) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 117111747322053) (lf 9150621013826612281444) (lf 117111747322053) (lf 117111747322053)) (node (lf 1876169) (lf 7305658333195195957270) (lf 1876169) (lf 1876169))) (node (node (lf 9731940489) (lf 116557293109332) (lf 9731940489) (lf 9731940489)) (node (lf 4228259887) (lf 918833287144243252) (lf 4228259887) (lf 4228259887)) (node (lf 44535388921869) (lf 1103478676735262756) (lf 44535388921869) (lf 44535388921869)) (node (lf 2023603) (lf 8781505954281794551846) (lf 2023603) (lf 2023603))) (node (node (lf 10256632915856606773254) (lf 9150404799263056248856) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 3557064724) (lf 1080963973644107830) (lf 3557064724) (lf 3557064724)) (node (lf 123709085556881) (lf 5682263782215928414216) (lf 123709085556881) (lf 123709085556881)) (node (lf 3293453) (lf 7674737351848366751806) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1597575) (lf 3252619) (lf 1597575) (lf 1597575)) (node (lf 864778000343957648) (lf 8486421093999130017820) (lf 864778000343957648) (lf 864778000343957648)) (node (lf 864796144299327662) (lf 9150620998433449492552) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 15504023779) (lf 7305703363693911605260) (lf 15504023779) (lf 15504023779))) (node (node (lf 80999653353768227677749252) (lf 900819990092513334) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12416589989) (lf 8855446056262632734764) (lf 12416589989) (lf 12416589989)) (node (lf 1630279) (lf 1103489669972656136) (lf 1630279) (lf 1630279)) (node (lf 15906480301) (lf 909809594007109654) (lf 15906480301) (lf 15906480301))) (node (node (lf 12013707411) (lf 1080989263955099748) (lf 12013707411) (lf 12013707411)) (node (lf 16040452263) (lf 9150611980239078457396) (lf 16040452263) (lf 16040452263)) (node (lf 130305886822541) (lf 1103512761730449446) (lf 130305886822541) (lf 130305886822541)) (node (lf 2023655) (lf 855777393594843178) (lf 2023655) (lf 2023655))) (node (node (lf 101715094462613) (lf 8265042148516679974936) (lf 101715094462613) (lf 101715094462613)) (node (lf 105015642841255) (lf 8412634134196832010298) (lf 105015642841255) (lf 105015642841255)) (node (lf 48933972254741) (lf 828753600028393480) (lf 48933972254741) (lf 48933972254741)) (node (lf 3227927) (lf 8781587036667273412678) (lf 3227927) (lf 3227927)))) (node (node (node (lf 2483200005) (lf 83572212711448) (lf 2483200005) (lf 2483200005)) (node (lf 12013854883) (lf 1035913683316555804) (lf 12013854883) (lf 12013854883)) (node (lf 17248559281) (lf 8855464088253328293964) (lf 17248559281) (lf 17248559281)) (node (lf 9003074083391570215076) (lf 891789697939456012) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 139275) (lf 954868683179196480) (lf 139275) (lf 139275)) (node (lf 90068884532267569981440010) (lf 8486322028001467220020) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 48933166964805) (lf 1103492968776024076) (lf 48933166964805) (lf 48933166964805)) (node (lf 1080995317645164718) (lf 828755800930730020) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 83418980732527781374738436) (lf 136348770959466) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 132504104607919) (lf 8412580088802280210486) (lf 132504104607919) (lf 132504104607919)) (node (lf 7449862223) (lf 134703463465030) (lf 7449862223) (lf 7449862223)) (node (lf 7449862207) (lf 7674737344151785357360) (lf 7449862207) (lf 7449862207))) (node (node (lf 12550660251) (lf 9150539907251877609496) (lf 12550660251) (lf 12550660251)) (node (lf 12953526455) (lf 1116994970223198266) (lf 12953526455) (lf 12953526455)) (node (lf 135254830006422) (lf 101164197281800) (lf 135254830006422) (lf 135254830006422)) (lf 3260711))) (node (node (node (lf 188423) (lf 1080949679992307723) (lf 188423) (lf 188423)) (node (lf 125905692565667) (lf 8412535047308448284716) (lf 125905692565667) (lf 125905692565667)) (node (lf 55530505150531) (lf 8855473099850629562452) (lf 55530505150531) (lf 55530505150531)) (node (lf 9076870067985174806694) (lf 936849887495585812) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1433739) (lf 1080973871060746312) (lf 1433739) (lf 1433739)) (node (lf 24741830492172) (lf 8486367063997741006900) (lf 24741830492172) (lf 24741830492172)) (node (lf 14027399365) (lf 1103512760522489876) (lf 14027399365) (lf 14027399365)) (node (lf 17248952529) (lf 891802892078989348) (lf 17248952529) (lf 17248952529))) (node (node (lf 117108525670533) (lf 7084360455804573614104) (lf 117108525670533) (lf 117108525670533)) (node (lf 3557187603) (lf 8412670160794827784246) (lf 3557187603) (lf 3557187603)) (node (lf 62128917192777) (lf 134703462678598) (lf 62128917192777) (lf 62128917192777)) (node (lf 3252619) (lf 1071964475802632260) (lf 3252619) (lf 3252619))) (node (node (lf 2080595991) (lf 8486276978811053899804) (lf 2080595991) (lf 2080595991)) (node (lf 1531963) (lf 8486457142587358347328) (lf 1531963) (lf 1531963)) (node (lf 1818826) (lf 1071931485487562760) (lf 1818826) (lf 1818826)) (lf 3260741)))) (node (node (node (node (lf 286739) (lf 3211609) (lf 286739) (lf 286739)) (node (lf 15100797081) (lf 8412553052910864777244) (lf 15100797081) (lf 15100797081)) (node (lf 4362592303) (lf 954873079279550536) (lf 4362592303) (lf 4362592303)) (node (lf 6510280784) (lf 6272586616372495335436) (lf 6510280784) (lf 6510280784))) (node (node (lf 1138699) (lf 954862086377865268) (lf 1138699) (lf 1138699)) (node (lf 12282355879) (lf 8412634126500250615852) (lf 12282355879) (lf 12282355879)) (node (lf 117111478853765) (lf 1117019159479009382) (lf 117111478853765) (lf 117111478853765)) (node (lf 2040009) (lf 792716003695263766) (lf 2040009) (lf 2040009))) (node (node (lf 1187977) (lf 1117009264881107028) (lf 1187977) (lf 1187977)) (node (lf 7449468971) (lf 8486457135990288580660) (lf 7449468971) (lf 7449468971)) (node (lf 43985633099788) (lf 1103492970386636836) (lf 43985633099788) (lf 43985633099788)) (node (lf 2007269) (lf 7674737338654227218470) (lf 2007269) (lf 2007269))) (node (node (lf 12282175639) (lf 8486340027006813945880) (lf 12282175639) (lf 12282175639)) (node (lf 1098979476296319140) (lf 7822284280641524072506) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 132505178546321) (lf 7674512142180183867400) (lf 132505178546321) (lf 132505178546321)) (node (lf 3244303) (lf 909831584239665214) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1335443) (lf 100064618266635) (lf 1335443) (lf 1335443)) (node (lf 1008911880251703440) (lf 8486457122796149047324) (lf 1008911880251703440) (lf 1008911880251703440)) (node (lf 860289795624386718) (lf 8265096220299510841420) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15504007331) (lf 882806691430170636) (lf 15504007331) (lf 15504007331))) (node (node (lf 95118293082253) (lf 1116992772206690358) (lf 95118293082253) (lf 95118293082253)) (node (lf 1515685) (lf 8855464070661142249516) (lf 1515685) (lf 1515685)) (node (lf 12027736546106405347334) (lf 134699301928968) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 7584211051) (lf 7305649328194964455450) (lf 7584211051) (lf 7584211051))) (node (node (lf 801725406134829203) (lf 1117018061242564708) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 62126769446959) (lf 1080962874132480052) (lf 62126769446959) (lf 62126769446959)) (node (lf 1062962225558880396) (lf 1103490771766001706) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 8121139288) (lf 882806693846089776) (lf 8121139288) (lf 8121139288))) (node (node (lf 10268876937) (lf 8855337958876459368472) (lf 10268876937) (lf 10268876937)) (node (lf 135802505322663) (lf 8486457139288823463994) (lf 135802505322663) (lf 135802505322663)) (node (lf 48384216432660) (lf 747672310840082440) (lf 48384216432660) (lf 48384216432660)) (node (lf 3162395) (lf 8781587038866296668234) (lf 3162395) (lf 3162395)))) (node (node (node (lf 10000343173) (lf 810733703893778460) (lf 10000343173) (lf 10000343173)) (node (lf 8338730055520019054755) (lf 6715425585324827770924) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5033730115) (lf 1117004865827848268) (lf 5033730115) (lf 5033730115)) (node (lf 531485236082262054) (lf 6272568606372032331796) (lf 531485236082262054) (lf 531485236082262054))) (node (node (lf 385035) (lf 1080969471201902603) (lf 385035) (lf 385035)) (node (lf 102816082649251) (lf 7084387492795500675124) (lf 102816082649251) (lf 102816082649251)) (node (lf 48933166964745) (lf 1103512759985618956) (lf 48933166964745) (lf 48933166964745)) (node (lf 7584202832) (lf 792723700276658212) (lf 7584202832) (lf 7584202832))) (node (node (lf 99516071190675) (lf 6715317487938654404632) (lf 99516071190675) (lf 99516071190675)) (node (lf 106114751766673) (lf 7822320307239519846454) (lf 106114751766673) (lf 106114751766673)) (node (lf 16040730831) (lf 134705074077790) (lf 16040730831) (lf 16040730831)) (node (lf 7382745150) (lf 999895880608448560) (lf 7382745150) (lf 7382745150))) (node (node (lf 15944730714125) (lf 8855446045267516456984) (lf 15944730714125) (lf 15944730714125)) (node (lf 16711622839) (lf 8265042170506912530496) (lf 16711622839) (lf 16711622839)) (node (lf 66526426865737) (lf 855758701897170952) (lf 66526426865737) (lf 66526426865737)) (lf 3195179))) (node (node (node (lf 1237127) (lf 810742499986800684) (lf 1237127) (lf 1237127)) (node (lf 15369347237) (lf 9150404810258172526636) (lf 15369347237) (lf 15369347237)) (node (lf 55531042086981) (lf 9150666041026793046100) (lf 55531042086981) (lf 55531042086981)) (node (lf 1892581) (lf 882786896731209748) (lf 1892581) (lf 1892581))) (node (node (lf 1695879) (lf 112157300195339) (lf 1695879) (lf 1695879)) (node (lf 130303739125901) (lf 7527172400960118521908) (lf 130303739125901) (lf 130303739125901)) (node (lf 936859236700815496) (lf 1103496267982045206) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 9445818464107209818288) (lf 828759099599880230) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 7822122132367603810436) (lf 8486313005409049673752) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12148170915) (lf 9150539923744552026166) (lf 12148170915) (lf 12148170915)) (node (lf 101553901350691461298487312) (lf 134704133767248) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 3326211) (lf 1071965575314260038) (lf 3326211) (lf 3326211))) (node (node (lf 6375596055) (lf 7379508363183486566428) (lf 6375596055) (lf 6375596055)) (node (lf 34088820228122) (lf 9150593972437638709312) (lf 34088820228122) (lf 34088820228122)) (node (lf 14899822746) (lf 6051198665889813790732) (lf 14899822746) (lf 14899822746)) (lf 3211591)))) (node (node (node (node (lf 1106053) (lf 3162463) (lf 1106053) (lf 1106053)) (node (lf 15100780697) (lf 8265006121918684200988) (lf 15100780697) (lf 15100780697)) (node (lf 106115691405495) (lf 1008916274808094792) (lf 106115691405495) (lf 106115691405495)) (node (lf 17248821457) (lf 738667310608580620) (lf 17248821457) (lf 17248821457))) (node (node (lf 614411) (lf 98963160465419) (lf 614411) (lf 614411)) (node (lf 11879637157) (lf 8412670155297269645356) (lf 11879637157) (lf 11879637157)) (node (lf 125907840311429) (lf 1103463281693196296) (lf 125907840311429) (lf 125907840311429)) (node (lf 60480320978986) (lf 936849887629803542) (lf 60480320978986) (lf 60480320978986))) (node (node (lf 14027202705) (lf 1035951068658057312) (lf 14027202705) (lf 14027202705)) (node (lf 11879702699) (lf 8412724202890844700724) (lf 11879702699) (lf 11879702699)) (node (lf 130306155323595) (lf 1103512761596231716) (lf 130306155323595) (lf 130306155323595)) (node (lf 991351) (lf 828759099868315690) (lf 991351) (lf 991351))) (node (node (lf 1253401) (lf 7822284261949826400280) (lf 1253401) (lf 1253401)) (node (lf 1499191) (lf 9150449853951027707962) (lf 1499191) (lf 1499191)) (node (lf 8855378520966094717072) (lf 5682272789415183171592) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 3178773) (lf 1071961172301512766) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1089541) (lf 774702707851493400) (lf 1089541) (lf 1089541)) (node (lf 2885984291) (lf 8412724189696705167388) (lf 2885984291) (lf 2885984291)) (node (lf 4362584112) (lf 9150539935839179931724) (lf 4362584112) (lf 4362584112)) (node (lf 6778798116) (lf 1071957875780075532) (lf 6778798116) (lf 6778798116))) (node (node (lf 112710479093893) (lf 1035930177937129530) (lf 112710479093893) (lf 112710479093893)) (node (lf 1450121) (lf 1116987273641803820) (lf 1450121) (lf 1450121)) (node (lf 13893181639) (lf 1103464381473275916) (lf 13893181639) (lf 13893181639)) (node (lf 7449960527) (lf 936849887898239002) (lf 7449960527) (lf 7449960527))) (node (node (lf 29139004497941) (lf 1117019159478976519) (lf 29139004497941) (lf 29139004497941)) (node (lf 11216124826914795126800) (lf 7822257256844736544822) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 5436465223) (lf 1103490772168654896) (lf 5436465223) (lf 5436465223)) (node (lf 17249018103) (lf 1071957878195994672) (lf 17249018103) (lf 17249018103))) (node (node (lf 85231410240267290920763402) (lf 8412634115505134338072) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 9076653869361651925142) (lf 8412724206189379584058) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16577716423) (lf 828759097586614280) (lf 16577716423) (lf 16577716423)) (lf 3293467))) (node (node (node (lf 11074117765) (lf 900805696441352220) (lf 11074117765) (lf 11074117765)) (node (lf 29140078338053) (lf 8412526040109193527340) (lf 29140078338053) (lf 29140078338053)) (node (lf 13356277955) (lf 1008922871877861460) (lf 13356277955) (lf 13356277955)) (node (lf 16577847527) (lf 6272631656766815633428) (lf 16577847527) (lf 16577847527))) (node (node (lf 647215) (lf 954873081494143048) (lf 647215) (lf 647215)) (node (lf 837764100167843978) (lf 8412553066105004310580) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 48933703852041) (lf 1103478675661520916) (lf 48933703852041) (lf 48933703852041)) (node (lf 16175194349) (lf 101166076330020) (lf 16175194349) (lf 16175194349))) (node (node (lf 117110136283283) (lf 8412417942723020161048) (lf 117110136283283) (lf 117110136283283)) (node (lf 16174817457) (lf 900819988146356278) (lf 16174817457) (lf 16174817457)) (node (lf 14966972615) (lf 134702925807678) (lf 14966972615) (lf 14966972615)) (node (lf 17248952545) (lf 936853188446388286) (lf 17248952545) (lf 17248952545))) (node (node (lf 15944663597068) (lf 9150620972045170425880) (lf 15944663597068) (lf 15944663597068)) (node (lf 136902151184565) (lf 8855337980866691924032) (lf 136902151184565) (lf 136902151184565)) (node (lf 53332287234073) (lf 7674728314962298044424) (lf 53332287234073) (lf 53332287234073)) (lf 3211569))) (node (node (node (lf 9739988966106397196292) (lf 954857684640038923) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 125906229502117) (lf 7379562415175108132908) (lf 125906229502117) (lf 125906229502117)) (node (lf 97926681115943859833552900) (lf 9150612004428334268512) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16711999689) (lf 7674755343157132083220) (lf 16711999689) (lf 16711999689))) (node (node (lf 7600842271574581133446) (lf 1117004866834595916) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 792728653582860428) (lf 8486403092794760036404) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 12175328513094859710474) (lf 1103489671180615706) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 811091) (lf 891813892429758502) (lf 811091) (lf 811091))) (node (node (lf 7822230220957885309060) (lf 6863008534118911098904) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12282388627) (lf 8855446061760190873654) (lf 12282388627) (lf 12282388627)) (node (lf 132505178595533) (lf 5460866824533992112136) (lf 132505178595533) (lf 132505178595533)) (node (lf 3227913) (lf 1071971072872398928) (lf 3227913) (lf 3227913))) (node (node (lf 1564831) (lf 8486313007608072929308) (lf 1564831) (lf 1564831)) (node (lf 105015911211163) (lf 9150620994035402981440) (lf 105015911211163) (lf 105015911211163)) (node (lf 1843423) (lf 828743704692031500) (lf 1843423) (lf 1843423)) (lf 3342663)))) (node (node (node (node (lf 1597573) (lf 3342687) (lf 1597573) (lf 1597573)) (node (lf 12953264273) (lf 8412616103305648078876) (lf 12953264273) (lf 12953264273)) (node (lf 106115691372703) (lf 8855464086054305038408) (lf 106115691372703) (lf 106115691372703)) (node (lf 7181475939) (lf 7010528436916257636364) (lf 7181475939) (lf 7181475939))) (node (node (lf 1663115) (lf 1116991672963498036) (lf 1663115) (lf 1663115)) (node (lf 11879637129) (lf 9150539918246993887276) (lf 11879637129) (lf 11879637129)) (node (lf 8412634141899923931268) (lf 1103475376321282056) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16175177933) (lf 882787996242837526) (lf 16175177933) (lf 16175177933))) (node (node (lf 5570207763) (lf 1080987063388209163) (lf 5570207763) (lf 5570207763)) (node (lf 11745452199) (lf 9150593965840568942644) (lf 11745452199) (lf 11745452199)) (node (lf 130305886871693) (lf 1103490771497566246) (lf 130305886871693) (lf 130305886871693)) (node (lf 974903) (lf 101166478983210) (lf 974903) (lf 974903))) (node (node (lf 48929945329673) (lf 8855301930079440338968) (lf 48929945329673) (lf 48929945329673)) (node (lf 105015777091751) (lf 8855337977568157040698) (lf 105015777091751) (lf 105015777091751)) (node (lf 5704933443) (lf 675614716802023432) (lf 5704933443) (lf 5704933443)) (node (lf 3293461) (lf 936856480538820676) (lf 3293461) (lf 3293461)))) (node (node (node (lf 4630585349) (lf 954846692946640920) (lf 4630585349) (lf 4630585349)) (node (lf 11476967587) (lf 9150593952646429409308) (lf 11476967587) (lf 11476967587)) (node (lf 12953575601) (lf 8855446073854818779212) (lf 12953575601) (lf 12953575601)) (node (lf 125909316706469) (lf 855760900920426508) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 7526974222789667537028) (lf 1116994971229945914) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 58827831877675) (lf 7379517383576880857140) (lf 58827831877675) (lf 58827831877675)) (node (lf 15503843527) (lf 134702523580428) (lf 15503843527) (lf 15503843527)) (node (lf 131957436235982) (lf 891797394520850458) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 29139004465157) (lf 131950455947370) (lf 29139004465157) (lf 29139004465157)) (node (lf 106114751783085) (lf 9150422830154240180278) (lf 106114751783085) (lf 106114751783085)) (node (lf 6375989323) (lf 1103503966308384816) (lf 6375989323) (lf 6375989323)) (node (lf 2105581) (lf 855780692129726512) (lf 2105581) (lf 2105581))) (node (node (lf 102814874558611) (lf 8412670144302153367576) (lf 102814874558611) (lf 102814874558611)) (node (lf 106115288719541) (lf 9150593969139103825978) (lf 106115288719541) (lf 106115288719541)) (node (lf 16510599366) (lf 855785093397463048) (lf 16510599366) (lf 16510599366)) (lf 3309861))) (node (node (node (lf 13221798021) (lf 1008892087498440732) (lf 13221798021) (lf 13221798021)) (node (lf 10773348923200854310916) (lf 6863008545114027376684) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15235342531) (lf 1026937270387376212) (lf 15235342531) (lf 15235342531)) (node (lf 15503777959) (lf 765693306419363860) (lf 15503777959) (lf 15503777959))) (node (node (lf 1302673) (lf 1035937874518523976) (lf 1302673) (lf 1302673)) (node (lf 26941055131661) (lf 7379562419573154644020) (lf 26941055131661) (lf 26941055131661)) (node (lf 110514274869385) (lf 1103490770289606676) (lf 110514274869385) (lf 110514274869385)) (node (lf 141303419363537) (lf 855774095059959844) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 99516071190661) (lf 7822194189957278826520) (lf 99516071190661) (lf 99516071190661)) (node (lf 1466419) (lf 8412634131997808754742) (lf 1466419) (lf 1466419)) (node (lf 53331750412361) (lf 134703328460868) (lf 53331750412361) (lf 53331750412361)) (node (lf 3162371) (lf 909834889216999492) (lf 3162371) (lf 3162371))) (node (node (lf 86322065875085) (lf 7527046286976412385308) (lf 86322065875085) (lf 86322065875085)) (node (lf 16711688377) (lf 8855355995265201438784) (lf 16711688377) (lf 16711688377)) (node (lf 12691792317210304249880) (lf 8191246156226359771144) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 3326257))) (node (node (node (lf 9740205143287027277830) (lf 1116987274648551468) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1368103) (lf 7822320301741961707564) (lf 1368103) (lf 1368103)) (node (lf 125907571876035) (lf 1117015860944126048) (lf 125907571876035) (lf 125907571876035)) (node (lf 16175112393) (lf 1071938082557329428) (lf 16175112393) (lf 16175112393))) (node (node (lf 5435957261) (lf 1008922873824018516) (lf 5435957261) (lf 5435957261)) (node (lf 1062946280693858444) (lf 7822338320538517733428) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 13893198019) (lf 134700509888538) (lf 13893198019) (lf 13893198019)) (node (lf 2023669) (lf 999900283486847014) (lf 2023669) (lf 2023669))) (node (node (lf 84022336846697872777953286) (lf 8264961083723387158552) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1482805) (lf 8855464076158700388406) (lf 1482805) (lf 1482805)) (node (lf 123709085556937) (lf 7231754255613330292744) (lf 123709085556937) (lf 123709085556937)) (node (lf 3178765) (lf 7453367415764194721854) (lf 3178765) (lf 3178765))) (node (node (lf 14966579355) (lf 6863008536317934354460) (lf 14966579355) (lf 14966579355)) (node (lf 104466155389082) (lf 8265060189303468556360) (lf 104466155389082) (lf 104466155389082)) (node (lf 1827023) (lf 7453151215494289850380) (lf 1827023) (lf 1827023)) (lf 3293515))))))
set_option maxRecDepth 524288 in
private def p39357 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xca4854512f8d461d0a896c06f03ea06ac0ca505983ea01bc0d19058a13b040484e512b8a4a3f5a894c109013202fc05e91278452449c113510b80de07d4885507f8d4e0be23e7d07f0f9d449e3ad8fc2a24b1a9c2945123822a165a400c7e110011ebe41487aea177024407e82e30086029a3e4c01521761f22890c09b03fe442288fc07103ea0e8c0ca511d83ea03da88dc033094544660c4812ea22f12e42e24fc7813a3f1a7e5c0531f95411619186c881b303643669044a22b155c3335113a11a0a160348284a113043c0369088a2231c743a447918f220362887c1f50b85443608b854b01ed442e0d48194a213045c883c54d01ed282e84980aa93ff27fc2068a0aa20b0d0c07b5103868a03da3cec8210f394406366856ca1ff1fb43b9500780ca401a87ec3cd0769436e22990daa0ef41dc06c504b8616412a87dc7ef0ff720ac3fd50f9813a0c5c07b478b80ca03643c588290ee601ec002904ca1ef0d4c07b47f1822608a23c7c0d90f161e3c41488270ee61fc403c8007095143be06c878b0f1e20a441387730fe243bc25450f5875a10ba879c071063203da878c4d30ad543a60f4809321d143be003807aa1db044c07b50eb8732415a874c12121cf0e643b350e5807202aa803c339200e412a870c53500ca114c87050e380ca438626684aa9007200c2b650df821203da3cac79501b1437606c878b10521dcc03d50db8d2613e286cc777100d435e3c580d8a08b411419c504da09a0a1285fd0bf0f9142160329084a1ab1ddc3ec407f80ca01fa842c03d00ed415e0329085103a1f24141800f000a415a842c0650ef61eac8425077a0ee0a1a869c4131161434683c87b2a0c3005406c90610ec51f4e40e87d2a19f08fc17d50cd8246429a3fbc7e10fed424e84980d88f1b1e3406c506387d2036483181b6a197019407d80a700f243263bb878285870fa416150c7863610aa862c0950585430e40587e10f1143063e990bf903a1e1a81dc7172075426604c810b05e242623b6c76d101542f63e98015217720743b547938f26036285cc363070542de33a86c8a16b0ad41da50b3852e0ed2858c1fd085d42be0fb842aa15b0da420983eca083042482047998f3220ac3ba50ab86c60fb2854c54f01ed1f0608387c0a14f01bc10083a1032942960878226a1470d8c1c047cd90521f323e2c8270f891dde4138776a13b01a484e476780ce1d9a850c0f3085d1e9e7e08bf88ecf03643c787670f4e061a84fc7cf20fe0cda800c04f2001427601d8076a1373f0455b478190561e02823d047066d426602b80bca1170254034823b21160b143e1909790561f3a83bd0770f894256034908aa1271e2c414877ea0e703f417183368f83026402680bc8ee3279c4fb825914811db606c87710f291d863e087c90ec21db43b987f520e542463c780d8a0e741cc03d508f904e1fc2846c7c9103a1fd2845c23b05094226276808ca10f114c258508580ee000c0bf5083814e0cd4840c78120ff20ac3eb507d813e41ee2a480f6a0eb41d406c5079904e1e9a83bc8270f1d41d63c88ffd02fd1f763b687dca0e7001c25550718d6a2962820c09903c241023d1c8290f454176033905ca08701dc06c90430ee51ed641087b4a0df07dc217506d89b6127a835c397084d415682a87c0a0d3079c0bf506790521f023d8c82b0f611fb641487eca0cb03643c787670fe212a2831c7b120c320ac3c6505f887e10aa82ec12120b703643c787670f4e060282cc12303291ea63d488210f8d415e0bf80770f4641564148772a0a720ac3cc42d5813a0b52828c76d0f91413e30f8694a09b1f2406c876d0f250b5619082d4a09708ec1415049866a411e06c90458faa410e414878aa083015405e503f81c210ba81ec71d0e9510a6139900c884f10a40788426a077175439750398e22121c2d850378e221cea123c24704921c2a81ac18f077140ce0588530a0631c64397502f8e2e1d32816c71306d60e42815c7250e1a1d541e5873aa0531c743a650279fe600d2811c70d2045409638f874ca04705a42d950218e2205742d9501f8e220db40b18390a03b1d5438683df0e750d6e1fe83ff06f20b4a1a3c35b068e03da80dc6d70e85406601780310c61405e19082d08b3b0c7c16945938b26038c2ce5015803600c424e5013848208fc200501187fa100404e823f06420b4a807c5b9025d403638983d3071d402e0d1812302d94026329870aa00f1f0441487d4a00b038c0798228a00701cc39384c0a00301b408781af01193ffe3f98ffd90421ea27fdc4c11ff3194c32e870a9fef0db41c74ff581d203bc01a4ff38482090c3854ff18e4e1704039855109813fbe08781f50352089a7f6c55b01ed3fae38285c29fd314d42b74fe7821e07d40d48228902f20a440b4fe583463f8e091816e84630374075822c845708c406f822a9fc3184c7efc54d0b353f76078822c9fb7044c1ae4fd98ad61fb441488029faf185c3a14fd58c221d0a7e9c22704523f463ad87429f9f170c2e087271f9b152c03984db08ae13027e4c54b1f913f2e036811109d202327e4c4e30b3509a613d826900691cce2ec87329f8f0c8c16a4fc5848a0b427e1c6a70e8516362bc858d01ed3f0638b87309f7f1c6c3994fbd8dea0e027ddc3310da93ee61b4840707d53ede122831f05293ed62b185671881) (ReplayFast.packedGroup 6 0x1d0a92bc70d0ea61d0a92ac7510e85494e391873aa4a317242d7524f81220254252c25905cd126e24d801f0949493608680c0a497016428e8459093949261b08380a48f1c2432352458df218d2921c36d08010fbe20483eea41b024404a920ca48309dc1c9523f86da0e4a91ec0bb2477070c0f152398e56171a91bc72b076d48d62e5872ea46709cc1ca52318eb61862917c7570e8548b62498646a4571cac0c783b6a4531abc34c522788ca16c2912c72b031e170a911c35f070548862448530a43f0c84215512f8e1e44ba90ec7590e85486e2d586f30e5d48663788634a42f059c2da52158c5618a401a5213838617a287bc34121ed484637f8742a41f086c10580f6a41b0cc4172520b8286075a904c7110e85481e1b183f0a40b08fc1695203812e02448fe5201812e02548fc51ff869211228fec5650a1d47ee049809103a9248e04b80950d3a248c49991f98c3e1a6a8fbc1690b6542c619083f7216147d603487f5211e4144848800b0509437e04c90dea3e7016405f519d822a46728f8c7810fdd38a608180fb020238a28f7c4ab23db43fc03d510783f2045488351eb80ce421c7ff8186a3d31e8c3bf51e7a1fe01e28f2c04d017d478e094910aa3c317fc2f351df83f604a40e551dd8d4e14ba8edc0e301c21b128ecc12d06da072a8ebc1fb23ab069c0ca417f83da0e640bf51d38bee179a8e8c12503e6076c0e551cf81fe011428580aaa13f0b7411b909ea39b07d421f822ea39707dc11751c9a3463fba8e3c03d00f54716318870a85e3110c82081e100aa0bcc17891910e2246ea8e1c31b06b9470622f870aa37f1fdc2545063812a0c3483151bd8732046c82587a902fd46ee2238742a373152c26051a583c246928adc2f322b546de11a908520aa0a0a8dac36b071d46ce26e84c0a36301bc10080f6a35f00e4269850b235b01e48d5d0c9015146a61018194a34f10ec2125165861608ec04a806921221e4c3e287d322c946960d18226a3470d243e0511d80de4472372c6ed0dca1d0a8d0c61d0c71467e07d803900ed4676309822ca3370fa40f481b6a33310ac216919786e610028cac41b01ed442618d82052211464e34f87429fdb08147f6519182de05dc093838ea31f11342545131840201bc898518da28a12828c5c55b22d146261d883a90e153fb61948feca30f029c0a2879b0f05461603f90d90ad545c68b88144a30718fc38551818a1602a28bfc49d09421a8c296517d8ee61e8c8ab510da2f244328bdc54b0b294436084910ca2f31b9c371874285eb0bd43a151778066127a8bac4d700fd45ce1b483eca2e31e8c3cb4803903e200a8b7c02f04f945b60a98263006945ae2d38146a2d30ca43635167a182029a8b2c283058e0e5c1f38424a27b44f403f51639fe609f2753c07b20aa412a729ce530332067c7534e798eee01ea729ce53033a39e28b0c4570981450e08084d72285457e389870d07c944fe1d0913ea2bb1134255512b817e44ac116515b8a4a03028acc1230329455e0f381210301427e181909f0589455622b84dd0941454e0f38180a2a3101421a514f8c8a12828a6c3e7086210928a5c77700ed452622b84a0a28f0454114514588b61c2a8a1c6cd0a7615b28a0c329085944fe853812b0802109a89ec7730f46060289dc25d0f7a1f4289cc305226f03f402182e3210544d608a8594a26711ac2b1850ca25303f41828043046a0b8c14187c320ce1e043ea80a7066a07342188feea0f341e40c3511f8f8e3ff40c3510d8b3644ac2cb50f180aa078489450e98e560ef21ddc72b07690ece1d987070775439684684aaa1c704840c350838122420a505c09114154136034904ca0ef01a483b4ffb80e63fea803c305200d1d8603587609fe33fc42e142c3812a0b0a86dc10321e1435e04b90daa1970c4487450878a7e421a845c091219520ae039910c905314dc871482781224392412c30b211501ee032807a80ef019403b407d80ca01f203cc06500f106de04981b6850701a414140ab812202aa162c095058906e604981b88377024c0dd44ad80d612b2255c06b0955029e04880a689eb025c27a44a980d612a2258c06b096112be03584ae851301a4144428780d20a1a0c3c067030d060603381808307019c0c1418580ce06120bfc06702fd13ce04b84f289ef025c27b40a9812202a2411c5650a190b1e04a82c689f3025c27c48218356447a3b2c8270ec9204641388108f7b209c3de479b904e1e6a40fc82921ad1d7e414875e8ff320a43fc47e18fc2209240ec7e1103d20563f0881490171f8440547eb8fc21faa409c81d10451efe40e87be8fcb2084409476390561d8a3ddc82b0fc91dbe41587ba802b1dbc00a476b8ed600523b4c76900291d963b280148ec71d8c00a475f8ebe0052825c069209541a6090806720d140de39190368b3b02742ce5017813a405a7e4c1111f913f8608a8fe0818b026406240c1813203021c9c7130725140604f8500852b01c414a42d9813a0b62168c09d05a10b4e04e82d29f8b02747e242d7813a0b5a2d9c7110b65130603984c0832b01bc0ca408d80da023205fc099017d02f604c80bc8187026406146478e1e191a2d8c7110b6116d638885b487231c4c1c843958e260e521c7c713071d1cee386873a8397026c0e550cd834e43327fbc7131fed3ede0388fb6a263)) (q (ReplayFast.packedGroup 6 0x13ca82ec1e720b94e0e013801709864e0c34084a0a707130c9bf9208a703096431d537f804e005c34f8641093d4df634f8500a6f74dd46e151ef802600148f753798f761dd29bbc4d303323a4a9bac4cd09a63d729b9c7730fda12a28f8d1f101514dc601380170c821282140d0850ee60a0440f4dab80e601c403684cb09ae36aa9b7c07300da379c3258ddca6db435419b536b81d601cc0378ea91f460e643258f9322823eca9b4c07300de17129b3c7bb08e14d9638e86b10e914d8e039806f26c31c8c2e2511fa23e0a2297ec0ef01ba4bf26e8c0dd01de45e42cd4da180de01b46d083991ba14d7e20688c890b7103481247998f3201da419c85b10654d761b983bca6b71a9413b9247a48e0e3a9acc07100de0dac1dc530181de037498053578ef21fcc26684a9000e01e29aac30520991d863b08284a6a70dcc1fe5351889a131c254534f846a4d361898284a69712ac06b8284a69315ac73cce79100d4d1e0268107011943d67fa84c09b0b156426047ff864a43d23dbc0e301c21b223c2c11d039e06e20dbc4f50d76204c3ff400387d20b7c3c281b70006003c6c247858f6e1ed43e98785058600140534d8586063612871c1e721c54d1608481dd01794d0e230870aa683037406d845900ba00d299fc30b05114cf60f68186a67713ec8f0458d8c3239542c6533981761a9c29648398aaa11842804833906620fc0a1883890b74ce4427813d10b54ce609c813711194cde395870aa66b1c941e7873aa66711b4998c61f0c694cbe39585c2a65b0f0c816532b88d618d2994c1f725054c9e30e8634a64b029428953238e5616fa922d24507054c861b8815707254c7e356931d8c461a52248c6a701760bea23fc47f092200d298dc40d08694c662249317865a1b4298acda71dea132477b53139dd63be43498f00a623026404e86a504ee0bf2987c26b07294c361b48413258d4c2e1718e1ca6131d5481b530788de18ea982c5630d9d4c0e2b386cea6031b742cd52ff8aca181a97ec6e30b354bee12c8384a5f3104c93452f788de18d297ac69d0e854bce05281d4a5e31aac3a552ef8b961cd2976c13d07054bae1b08850a22f0d841c1488f87ba0f4c0b6485d8e4e445a428c1370705210612c90a29077172c90d4835906a214441d81431081214609c8137111d20d641a8851027a2172328c6510e154ba61f19252a5cf189c38552e58e361cc2971c2bf0d2d4b861b492c6a5bf187c31b52dd84761d7a96dc59b0a594b6604f809b0bd94b5e01c80792192209a96ac7130e854b4e04c809b03c54b462e58fbea59f1c8c3aa873aa59b016406052cb831e16c42e185c50aae46ca964c6b520794b1e15f83eaa58b1cf4961c24b049a1c2a960c70b049a100295fc09506061e4a27cc53d08a612c487d84f8a367115c8d952bd8a82114c32584b0a577025c29f881ea5730c440f89090a56f08d412e52b587aa4ace0af8394a56306740c252af83fa0fdc0e552ad82264aae0fb80f6a553044c953c1f901ed4a8e7b184d31ee94a8673384d31cc5479e18b82e9227f08fc1684e8b80a2023272fc4b30069395603792a09c9f187c31c4d9780be46326c3d28301ee026c2004d798a0e14146fd4b8397060f946bc81f7044e109c157839303b624cc2004d7d866210ca6bcc36d084d2e0e0fb8227045e10143918753084e1cec9518e551afa0db41fa837b227e0ad434786790b86171492d85f10aae4504260801f08ae16c40b981e30142397c6bc8e4f0e9a1c745c14d7987ea0ae46bc8da31b2e066c6c34e5fa052260a72ad2a3084e07dc11381c30801394e8f384a89c9f394c7278199033e3ab43498e8a9c9f397c0ce8e4f0d26395272fce5f0d2639fa952ce03033a37aa400c199033e3a3a00ac80100294a8e0fb8932a54301cc2e0529f822a0424700529d8a6e13348f684aea5370b74862509f8d26427a93fc1f724fd4a5e01c85070151361616f8d849ddb0c24776506b80b605ca6bec397087a41ac0fb8d7d252d361605390c1218935f61cb843d0e0e109c1bd912d252535ee070822e9af3024c15c8707087a07dc1f383f3252608bc11580f9022a04240e68d791afa35ec6c0806703ce4a5418187b50f2214ec8a08d84a5331a4c27a5297a4fe08ba94ac1e7024206da949c5f70b854a3e2a0869301fe141c054877f0ff213da8a5d14b0f054a1686480a6a2d701248b55283813a0c8407b5281820201da835c43d0e0e06ac2e192810b8a06c4835839703ee4a3c941837906f607dc94792850bd94a4626a85a70bbd4a1604c9284a51313542d3928900f14a3e1fa8426a51b07dc216528b823604846f652898f32051a943c7630ee94a16039855708ba140401a85f7016e08b2941c5f703c608b2940c43d03ee0e5c93fc0e10859416e033905aa4fb0b7c11d90c4a4f7017c01a5279846e0b8486252778c5a1ca438547cf86060cd43e790c4858b0c0c11b82dd058949d63668338a4b7154492d527383fa0fdc1908424a4e30fdc80b526f8d2e49b620282bd07f549ae21583f5233149a615f86af1e51499e20b926586e60fea931c61d0c6d49860ad8390a4bf09ac1c7493b8eaa1d0a0bbc125039505c60bb801b02e124d6357874a92670c842164923812e02544998923245224d2491cfc112761c343a889230e8549760868598a4b7117426052598d4a) (q (ReplayFast.packedGroup 6 0xb8c281825f0c66127a70dc0ef01ba009c00b855f0a2a140c0cc81011cea00ec03b87730eea1e8c3c082af1c360c147248e4322f23f82724c073004a02a405581cf27260b6c16f8edb1d5e49c47644e4380e6018c7248e4303de4aea705c101007601cc261806f1d46135c0cf8ea100ee1dd43bd87810fba4ebc7058e870a0602ac17182af1d013a1e037807300e23a1c18280ef01ba009c00b8597093e1b2c322833705c63a029d7ce75275b03bc88653a985c608d41829137275210c43c187bd0f8a4adc141837f072e0f929d4c2e3014d3b6e039806f1d023b6c08d817e922f377c039891727514eae1988438922f3c3c48b4833844608741e98832922f01cc48b84c31ba14ea69d484d709aa3e629d4cf9b09a63e8a9d3c1ed26a94e962d18146a74701cc011830506220c2c79d92af1e31377e039806d0462377c6ee53a1812a08ec3b1539d8c2a39526efc4c3273a168c039806d0b4e37549b885cf0b9201b40398ca90e863e2c039806d1bbe18549cfd36312414e76098807300de16cc2e085f726c64e6e47f85d5121d4e6602081cf028d4e563cd87b2a7270b8c0554b83887a2e0a9aec5f5103a1eb23b6c76d0add1e563ca881d0be94b2e11a8282a2970afc7dc50958d6219327d8c07300de1c142e34fa98d623e96206903c9f431c1c2e34f9d9f3a370c26a8f5c9f3b133c2638dc0846308c47c5c5f11ca93db603993931dcb3b942678f4f899a3dd2772cf6b1ce3135c7b449179ace13546ac4231a6ba245c73882309d4b08ec8264e7b84b20e1a738c4c30992133c7728ea51cf639c2772ce751abd39ee26784c909861d0c78986131f4139c626784c9099a130c6b78e7b1f3d245e48b823126ba3a94261807300de009c00b8e711e9e135426b8f991ed23a846b282af033a3b940d88743056a19047a3849f0d4e149c41b82e31c893d3e03984c31f46359c2698e7b1f353d2e18590949ce308c49ae86131ce1157e2af85969e2703bc06e852126fe165a773c72b2595242e48585cf0d0a3b12485c8c70662242a762c9490662234270dc10100e601c47628e1b007a0b8c8a588269ce33a9426180ef01ba01cc7d48d6909aa135c7ce8e711f493a960398ea51e263b9c7a78611056a3d2a7a7c073056a3d1c26b8f489e2713342678f130c224bf47ba4f139ef20ad47a74ea59d4a133426786150c2e3ec2752c07300e23b9c7528f130c223632773cf6b1eda135c3088f689d4b4e541828ea5020201cc7c582af1dcd3e2e0ce84d71f1607b48754f8b8ea61d6c07680eb00e63e2c216902f079a212a9cac3051d4a04043ad80ed01d601cc9ca819d09ae46dc1cb8399085a3e2a752c07300de3a8c75284d70c223a829cbc39708594e5630a8fa89f173e1c3088f8aa6bb08c4261807300da39549ae93951bba376c2688dd50c2a01b40398ca91cf54e560368e5509864e546578de3098a376430a8e7aa72b01b472a84c30996131c6eb861500da32b473dc74326fe190473d539380e601b46e18dc7099637129aec2311e1f184c72a4ebf8ede1f5a73ec6a10e8539ee78493630d2139d601380170e221c3c2504e71a2f21d0c29085969cdf070c9a94dab8b9e1cd26cac72b26b9364e37a8382846308c46c7d3631f8224826c6c07300e23c446d58f0e9b133b9c26b8ee4922f3624039806d1b1a245c73884d71ce5245e0398d891cea184c11884c301de03749b189210b3619d448b8d8f0b9e16cc47f4d8fa6c640c44904d899b1213242618d8f1b263afc6e84d93899e133473d4d8f8986362426484cf099a363a6c8c66f0941363e73e85b31cf63afc308938f1cdd3626118806d1b2636442618d891b1d36460368d909b1301b40388d8900e601bc9808d950c96245c9c8c7270b894e3e9b887429b23184c6c7cd910996363a118c6030462182a9c5c7050b894dae3fd87c2a6ab0c4487552fd856a3d328a7c285072e4daa865c6750b353c2639393689d7f009c00b87110e1e128466e4ebda5fa1d0a74ec039208536862648f6091e3009c00b914e846301cc0368da10462370c26b8f6a8abf1a0424f4231a70e134c26b8da10abe15842b48567098608c40cb938b26c603ac06e807300e201bc0138017045208bc0ed8445087a23c475f87110e864d5424f8e9d1e123df48658ebc91e31c3c3a186a30d3a23c29c5c231270e135c6d0807300de4e2c0cc8ea2a71736849c384d700e639ca9aac69f26a93afe0398027002e3afa118d38709a6135c6d085610ad2130c0398027002e4e2c2d982311d7f12847cd42318462134c26b80731f3508c626b86330c8a01cc038806f002e3a8c7888e731dce00ec08d8235210a1dcc3ba87a30f021dbc0c0817f04be079c7c482db1d7e10f49a282311c8e0734054538d8e2e1d229c5d38709ae4d8c0d8873510954e1e9b193870baa17242eb890f109606c42d953879b4201b40398ddca7071a9c05d85309b43159c6d084cb26c64d5639a89489bd308d49aa4da18ac2157c26584cd27061d6436d93871b4201c40368dae9b4301b46d085e51bce4af46f04da181da03ac039806f00da37a42e3864b0e561c9c2168da111554af622992bd21f613ca9c3c5690abe132c26693830eb203ac076807100de01b46cf8daf26d2368c39590cb085a373a9c1d383270d4e26077802726f94e1e03684c5099a132c6ec538588a6) (ReplayFast.packedGroup 6 0x4e828dbc1eb037546be3889336a34b00f495b518181fe46028cec31b2559456e07f91ae85870c3416150d78a7a435a843c06b210d422e01c908a9ba314d46e847ff84021ffa8a0c2052281453e09491d6a17f07e48ce509d87a648ca7e2c10d22b5209e07d88269e330db41fd4ee58ea6494a762c15b26590f861f092ce92130c7c7e2489380ae09f243dc6750d1a130243bc89310ee21ec762850312123c6477250618a023f5622c85b49f17007400f82d301ea140278cc89310ee3c627b6c64b0ec13c6678c887a924b070c2f54909921221ee0488095128221ec34e84a512493d1e0498095240d3cee2ad832301ed3c6604b80950cea248c774c6230d353b963548097012a1a6c311866f1245242635286a1240224a243dc9410d4221ea43bc8931132024c43b8ec50122480c48d821d03aa219243bc8991d8a025c04888771dca1444232846f0b62242243bcf1911323b1404b8091241a3ba4288846508de16c443b4f199132232a789c55d0c313bc638383fa9dd321ec772c6a512493b6e09883869d8b025c04a8ec50d3a1a8c764c8ef245223ca762cec511da1a7c494889912493b169278ec90d4e3b12766c37307693b26900887a9d8b48044774899812e02549144897a6464162449cec511321a7444b920111253b1644b8ec51246480433788929d8b225c04b931e9ca7169c0a4478f8f1e00040068e529d7b04043b04eb5a0aa01da757c36d07f93ab622684ac9d57155419186c28ec347bc3b04ea984764cfa751c05b02e93a862378e4e9d3f050c4b485cf12e93a3e4a989510b9e256a746d2630c6e187c6254e898d621abc61142e988020ba48084e8795ea302c0a18a1e9d0731a42378c4c9b4700e46d14e818f52061273ec23506220a0a73ac10723c939260278123034a05ba713c9df13ca11bc4f04e1b83fe05da706c70b228a382e31780349bcf1c5c3974ddf8eb21bba6e8c44f0a0a13ca6d2c6591b091676122859c9b4703ec94280769b3f4b0c16c4d9d83ea04248d24d9b8252429a6c6c7571cf9248601d92808d83048c1ce91d4847b08f414a46bf8d7e03d436048a98ede1f0a419c059017920be268850b008a03fc29b844d26a21fbc84787bb100e11c42e6856a905b024c09081e720c11bf62268537239e1e0c84784a88737014c275808c854f1c64398423186c21bf2055c64b2699018e07780dd00e201bc261823101560e6c03182a7099e00ec26484cd1d123a7c75493af056a383474780fb105a165498085031d5a192c1578e83272642fc9a7482d80de018c0558231054e133c26184cd1d52132474f8f1319e23e2c7ea8eaa854f01bc03681310986367c26584c71b3a366c78982a71caa01bc0368c991fa91ef63c187bd04bd1b8639386908c1b077405f455f826216ca0bfc39724e5018e0558063099a133c2af823107364bf40388f150332046c080909d060a1dcc3d19067055e05fc7748f93236e08d421e914e8abf3c3c7c580ab0abe4e7c03184cf099a18322afc0630156133c39a4063846204c403182a70156018c26384cb00da157c6eb8231098601b4656813100e601bc2e085b30c2a4e3a2afc23100c604c478782a78b664d8c9cd85c90b9e2482031c4c300da02ac1538de3098a37642af80eb00da08c41cd811b106602ac1538de30a6e368c6e786e101da4e5c1cd80ab054e01b46f18231023620cc29b86e11b1a03ac06e822d105a08bc417806320ea07bc9c383cd115120be038806d1b5e0c144174d8d80da36326d1c06d01d60374370822d105a01c46d7806306220e640f690751b1b0414417c2b51b7920b604880931b0607746d146e180e201b46d78063088610f46de8dcf060a04141cc81ed20ea20b41e4882e854f01b465784c301de0374787859b054e1d6475e42a7898603bc06e823110663c3c2ca85030b3601c40368daf02360e6c075822d039a36346c180411ba21e943d5878120a202a407e8dbd0dc2379c9b782a7269e36926e8c06d00e236bc07680eb02fe060c9cb8dce9b1b01b465784c3275920ce0368caf073602ac11884c301d603740cb8d8d1bb213146f188331e1e08ba419c131088a3af42da88329b1b01b41188197195e0e6c09880eb01ba374411784450e86130c6c64dd18986157e11881310abe36362d993708abf01b4657939d0e850e6e7b6806d0abe328c1cd4d89a45e165a2afcf6d0abe130c73a839a922f09f415d439b89860e6a485c11b030120060f781808abf02ac26484cf1ec502ae6ef80730156351c2618ee507373c3c6e840ab9bbe08c426180ef01ba01cc0378027002e0ad448b839b10023d2426b8f470abe01cc9d78e2701f600ec28180ab0eea01da055c0fb00e601bc74680711de200ec0118781015202ac15781cd039e3b3475a82e127463c648db92af07323cea1cdc4c3122e39d41188ddf007601cc01380170202382c0cc811b1c364ebc6c68305213a1dcc3ba877b20ce414c3b787dd055e362411a91b7050a0e6c3248e490a4e3a04250863304be1d0c22287390d02242c3978ec49d03392407580dd002e168c2498147039a02f416d8335066e10c4365822707c61a42724c0dd004e005c05f849d039a4e92722c5151c8716cc24e4e1b9c160664080803b098601cc70d8d8d213a1dcc3ba87a30f021dbc1578d891c86391426b8e469c8708d401380171c92)))) (q (q (ReplayFast.packedGroup 6 0xb640768034892f1a34250448b828616aa1f8c49704f2191a175c2bd09e206d4175848b0eb61d5c3a983f111ca240c9ce88d91425240e15e8fc12749239627882bd256e4d2491482bd12310fc616681c909f6122c3ab875309fa027c27883f1057a240c8fc9229124e018c34388e492073f044a148d982861a6c427c6f90705122e245884f27464e6427882bd036a13ec46c809f27424abc94e89030e852476526814318dd240e387891d23f2283c481814327392476508890302864dba481cce519b61d1c673484f891613ec27e82bd013e13c43a18861253a213c16681c907e1213e387801712064e6442748618b0a1862427c0710e021bfc03986670e1e4ec4430893f1262050c3588ce6891706d427d82bd09e2122c42788d9256e4d24914891987de2b6a48ac6b1207923669d0858503e6072c017802305b243e419186ee909f13c415e8fd10e06027c27d848b27424abc37f91df048a0ef438781b515ae4d5a39bc3511bbd122e27d84fd013e07241668743109e0fc644880350b0e02cc4fd42eb836a0af427882eb09161cdc1f888d9141a481c34d891517550fc627882bd15aa2c6c34d86f907e123669038bba8e6f13ec27e82bd013e13c439b8c7512322364914891c91b3018c46c8581244131d616681c925fa00d447fc4970a611cde16681c909f613f415e809f09e223fc39b8891006a4ee463a8c571476050c9db53b98b120d4c298805f05fd4ede42f93b584a20e1a63ad1f9245231d29d9cfc118fd23fe15e84f111fd2ec68fc869b18a628dc48ac6f90dd91cde48c91f912291bb60a183828dd319a458c448b85d613ec5d8848b0e6e477c9d086e90dda166c9a6c4e10b812b660a1838695a709bc32346e98e6e027c27d93a1255e13c40da82bd0dd209148ef81b5057a2b4c56c81b5057a47e4507814321d306d40e94ad9836a28440a181b503a62842569cad715b20fc41af836921d22b2239bc48b09f613f404f873725fa2b4c06e859b0ddb1bb49d652fd859a07244488035022e09e417f4ad3891613ec04f85831caa224239bc2cd0392122c27d84fd057a027c278873712064bf239bc2cd0392122c27d84fd013e4d3439b859b01ba2b4a9d7c5c90b9630829c3c5c90b9630aa39bc48b269a0b341fc84fb09fa0af404f84f10b06224439b93870e2a4ebc9d8d1f92452249a9d7d23512854e1e39e870b0cf618c239bc73d0cee18c439b870aa69b13ec27e809f0b0216249c38890a5fb2244569cad30069460e7e08b308dd34cfc9b791f9240e2eb2245c48b2746027c29884fd269a460c9d792fd0dd2191417f53af8e7a46ec9d6c26f05fd460e39e92c505b203b418b803505fe04b48c14a0fa40e283a9a6d3a30942477c9a653a5a40e2f1a245c2cd039214c427e809f0916122424b8035270f01bc7f8486380c6215a245c53109f613f404f9387059a072429884fd013e122c72a803490c321848fc8862920f018c46a4903920e47e448153878942005c02f885f11212ec65d89386848b091418f82d8a747007400d82d901e2072a9d0c0e101be0b6401781caa73304940ba4a13942628429a6c4dd0b814ade95b8ae8a15b1a347554fb183e608b25d8c2eb09f613f404f81c9059a1d0c4278891006a27ec569c11704da0bfa4fdc53100be217e1a582fe909f1bfc9a642eb836a13ec27e82bd013e13c405082ed05d6147428c80b901664abc42789fb0e7a217c44891df1762191c38487051b3e0c7c1de8ad315aa42b45614bb191fe2b4e569920b141927ee04f89fa95a7481c5d549fb836a217c4fd8ad2941b481c5064ad39fba4ae24fdd2af13f523fe58b91f91635224616581c701ed217e448885f241623fa427c09f255e0bb405081b5057a13c44278fb123be4e6438786470e121c146cf831f077a2b4c5d8868127392ec65d88b6b273f104c8554ad395a642b45605399836a0af4278939923f20754516539da40e48a45d9539b864642da9ccc1d514614abe19092af03fa008c07b5387a3be4e1a9b7d20717614cfe58691f916213ec615e809f09e207241668035120e47e44818fb10c8d213e17680a1036a0af4278884f0e1e191c3a1933f27324dbc34086850eb94dbe3ac936f2416284a9ccc647049a027c0e48fb100694cfe30d81b5057a13c434d933ea6af2b648568ac8909f02849ab884ea72716ac9c7c6fb07054e1e3a193718dfe170a509d2072452284a9b7d20b1423481c5085357836a0af427893572416481c50891f9141d4d5e0da82bd013e13c416581c701ee4d5c90591f910c14d5e9058862a69b01bc03985c6a53b0c8c36249fb889207cc1ee8228909f0bac05081b5057a13c4427802f0392071416c8323253a4c0499f81d5245227ea9a4d22915d54cfe0ea89f8a6031d641164ad78d361be430f83f115ad4a763a186ef0e1a4a72427c0a1109d4bf6391875c909f06d404f884f006a0b2495cc1f301ed4ade1f78ad8909f0754427529da56e1cd494e52b78b964a72956c5c90b962bf294ecb3324522cc2940c5cb0b9a25d293ac103269106de2a081b680070c1c001516d84e245b2831c1e920c5420e07e90829ca7012472950958e3a4252938c10326ad493e2359326a467041493a51ef80d24ae28f5c103253947960f791eaa37b07b48de50078202401a8e6c1132399475e08e9398a3ab010c9c951cf80d2) (q (ReplayFast.packedGroup 6 0x13c40a19443288a029490581b5222e1444237919716f9511673d8c44a887050c88b932314d551062788b0714b60294a14851108d219fc57c42e58d020b92a1dd13b15690b9617282eb1f8250ec0a1942b09e244ec73d943f989219c4621543da1d217a2a1dc4f1287616ac558913b0ce22aaaa1dc4f1152644ec3388a90a8730294a06920aa82f050ca0b872f070e173c12c86190b163002a0bc14328360e1c12c8c3895071cbc1c185cf0df618642d6858b08de2a0a172c68105c94e8639392e6a277188c35a869485cb0b9417584f12276187c97b8b090ce2505a89dc4f1164e2c0c52b80a50a2211a43448af491cb44ec8fc42e585d613c417283e711ca4e8489dc46f209e0c3c2888ea1014a028c11b913b24f14e864728e8789e2505c339933315dd23965818a570a1f0294a0681d485cb4bbc8fc86991606295c58b86ab014a1d5c172850f065a239251dc68114763a1c9d0921314614e8615e84f1242647e45164e8794760bac34082bd28724e8415e84f11d0d50e627882bd0d0228ec99f53a1953630cc9d08c5e9d0f47e474354378ce22902a1ac9f913d228a4521930784b24c1aa19d2ef146d50c63388b26a85b0dcc20b83fc97631ca47664a3b8d020af4278868b14762ec4a169213149550b68fc921314892ec651d8681057a5004a16921317624d2615393b7148d2ec627882bd0d164d245d8542d89e250b4a17d21313f150b68fc9211a42627d251dc2eb24221a2c34082bd09e228eca168ab7189e4e84645542d82860af42788a0f23f22ac4624942b814a076251dd3ff285247e43388a3aa7430964173c0a505cd4846175868125de07349088bb1857a50042788bb10b7e1bfc39387430eae0a9c63c4bb1a7422ec2908c4f128020af4977859d285247e434c869b162e28ec355861b0eae4844333542994b62c8c583846f284f0294288542180ae02fa85bd421216e10b2a12c361281d5066a0f843906be0cb4a0c8380a847094419682f8a7eb504459845ab8c3e4bda175c2eb242616ac85b942128023bc699193f50b7e10b4778542181c203d41a0850105f6007c05f50b78eb20d44a0582f905f6015c05f80e1021a42daa0fc40107f606d420281d5086e028419682faa83b043405f541b828620eaa0cc25105f1505e5818b05282b1ad4827541388c218c2a08cb1b25a22b222d5c6810b55503e1288380a81b06d42f4540b8a9215543775407839217a2743c69b1dd21bc462e86710e62318a61ec0a105fd28ee5918ee9164116ae15e82eb280213c42d58a3b23f23f0495b8c6c9477317c77493b718b916aea0382bd05d6500490984f10b5647e474385bf0dfe1c8c3a18757187a11bca048a4b0b9628eaa04c143271f4e3c2d64c3d989e172c61e4e87a56e47e4743846f0b5e050c39a8a4a9d0f313ca058a288b57501c15e82eb2802484c27885ab0b7e1bfc39187270e861d5c7438c8b0b9631ca743d4091dd2050c643883b18e116ae95b940d0b56322ca058a428b573ba434d86f70b5216ac23481431d0e19cc520540d98922894a05c143243550269a48a36a80f283c1759401280e4e863ab93a10e85501e27882bd27fe4cfca0392ef1635501e8fc94058e6a172c58b540386e649daa00c45d0aa214029ffcb2723f22cc29fbc26f05f14fd69fb93f4a7fb103481753fb86e6108c1fd53f783fa08047d08400a7eb0fec1ff870703f6171a175c2eb0bd2071c9fa93f700de01cc07693fb07f648e421653fb80e601bc7d053f7813e0bac27d85e9038e072427e93f6a7f343dc01a80b905f54fde87b82f905f602e41308034a7eb13ec90e83510e060bec1fd8519083242de85b8736a7e7024c048920aa7e314542d84897912e17029f7c5490b354fb604f85b10b6611640aa80349fab027c01a816d1fa94fae0a89118a7d317542ec89a8a7cb03cc21648d9813e16cc09288d90069236e128863a91b311642d842c9813e13f427d85e911b628349f280bb038206f490b88d9047e0b2487682fea42f125490b53e58bd24f942f488db27cf07cc0e553e5824a16ca46dc4fb09fa0af404f84f1112240e446d93e3892616c29f0c06311d1231603188c491b723848fc806311b5238603188e0a7bf04c40e9489183920b3444880350166125429885b5022e24fa9eec1fd08554f6e09890b8a7b306d490353d78062007c0b953d586c20e129e9c58301ed4f46202874ca79f0af48fc53cd8eae18629e5c71f081a1d2a9e4c20701ed4f1e2329330a78b07dc1fe53c3842605ca9e0c7270ccd4efe3ab8860a77b3f0452553bb9f822f1a9dcc14321714ede39385bea763172c2e78c16a75b1c142df53a5881a2b229d1c1150b354e8637f85bea73b15543625399880a1d2a9a4d1f90d364d24522536f9b261cc29abd11717114d263789234a5fb0d249d652a3a54631aa95bc7230b7d4abe3868742a5471ac463252558d5e1ad46124c678d5e1ad46335221806a0dec3854ce5880a40ba63acfc118d92b6e381917895af2dd4509c143222d200e082880294234a8c6e34a0f8e1a49524fdc70307f90bae17585e9242613ec27e81c1037a02ec4fd8a0f05fd27ee04f89fa941f28341a590f8941b009407682d893f708fc13688d892771c3449d493f80b60bfa498c0f1045d0bae17585e8924f10245e1491986920bfa481ce89185123962ae86ee91b3) (ReplayFast.packedGroup 6 0x2a0a2cfc8770d4213c447289c30b3e44ec4f3459f88de1a841f384f102861444051846f209e47e435c86b510f23a842d6825524f2167c2d090bc93871a7c35094151521239634e86a122762aaa175c2eb11ca050490984f1138628ec34f869d1d0d270e34f869d160627d405289c293bb1ca404f92671f164b0ca01803493871a7c34e8b0309e21444234867315e90bae17588e5a426050435084f107ce1a7434f89dd14ae239452944378e4a0f2c1da42eb82821a7c34e84f105d613c40a0843709e24c7221bc69f0d3a1ad4175cb0514762c82172cfc114690506172867d05ca05042788fc118da44ec3348c6885cb0b949df868b05d50d1e54b904f0d6a4c1a175c4f105d6050421b834709e2278c51089c3140a31b24e1c4f1148e317c62b82590bb2270c912924916d5291e89d8a2918ba2f94629921d0baa1bfc7138c0a944328845234ac786ae11224f1ca9f158e1cd21a3c4f105d60b940a0843709f6027c4468b11161a2b8490e933f0e06413c15e85e907f61aac0e38419068e03dc2c48dde886f10dc4f18ad718ae31b42ec89c3244a4c6c5b54ad793c62b1c7e08a04958f2a5c54d8a9f152a413c2ea86b514fe293c54c49e393c6291e39a8c6c93c7278c510c735140b28a463149e38e6a2a7a21bcb11161a2c2c58a904f0d6a2c3c39a85d5149e2bc20a0c2e5277e050433e8141242619fc21b89e30e6a173c2e58a1c93c713c4525913b0cd2292221bc2e5277e10da41dc729077110de21b86e9828650f221bc43702821ba433e8b308dd313c489d867d0cd22cb221bc1410cfe1c3c90e86e9028610dc41d8dab179d10de0a0870f086e1d0a374c1410cfe4bbc6d58af2886f050417584f1086e050ca0d921b0b9e19fc9d88a8124462b1a21bc72d02821ba421b86690cfe496c99146e9828213c489d92ef0dd1273639592e692ab03c4113414192aa050417589cd15ae484c4fc89e914960964523846d0d1228824e6c95502820bac4e6921309e2278c5148a0492a304f44a84a0593d6413c35a867113cd278e4fe904f0d6a19c44fb49cda4261a2c5224955939a050417282eb277e2b8c90987350ba6172c4aa89e3244a511c5024ae3a42650ca4e6c141285e0504908933324261a344f7486d81624f0c0f1414185ca0bac0a0886d139a2b8a838c25915b12b8e0a18ad71cf6283c55b4ad7941e322a4e6c9cd277e506c56b4abf8b3a3b32430c59d10c127360a1941b2436174c9df9225139921b617582e50282050c278886d157e41c473d814315c6445c89d867114d141c655f814309e2445c5c0913b0ce22dea55fc14309e22afc8fc82bd24ce41c473d868b14f941c61b98ac70d162b8ea1d867326662a2a55fc143157e2b8c818d0e928592b8e3458bf4957f0dcc2788abf158f050c1c383830df21a6c15e82e105ba482c21981b5080a100a55fc68b156121b617582e50282050c9b74861878e3b32187c1432836486c2e99225139105060a0830f10c2283c59848618e5a36ac57c8581086e1864a0844378eae4fd2187c30f0d162cc2187c30f1b5619cc57c430f965240c42e9922512e105062788141061e10dc4368860945b0c8c1fd486d89e221b48278abf0ce6283c5164abfa55e21ba436c4fb013e13c482786ab10da19cc9998adf157e222490e85e90dfe071c7df83470b961bbc2c293fa90db2b1c2e5886c958f40c47df8ac690c313c45078b27227621845904ac3a4da1d2a430c6731b562bd221bcae323f2413c4309449086d28b69998afc886f41c443786890d6a2b1c57b840d08da10dc16e8e4e90df1ad4596486190de19cc977886115e628b45614ae3958a10349648b210ce62bd4a188a2d8b9e3efa187c7570eb21d441878abd15c64b4457645f386b2440a187c4f1145a47e482785e9036a0c3c5668a5d081a17ca187c30f280a103456154058b961d1c304430f8be60c3a527c7271c4d0c3e52792d114a905060a084f1061e50148279437289319cc999867115f950de35a8b2d0d124ccc57b5405a09e21bc39492ef10c24fee9998af31c4f12e42df486fa5de21b643086b516310c3e278913b164250c43968861145905063ab87590ea2050457692ef15c505063a8875706e613ec2788a2d23f2413c15e85e907f606d420281410be629720a0c373057a0fec210840527f60c3c3ab8503028217ce0ea82df086d0506202886f10da29546c386b7205e07540e980f90be605045054a2da80a2c9a4f0d11714cd0b9690982eb05ca389c4f98a3113c213c489d8a2f286e19a45165437945228c2713c2e51c4e50dc33e8c74a86f0bac1728e27153630cc05284f118be14442358c0f1f821a246364e278d020b9417584f11f82389c278913b286e28a463194418ce23172a1bca9f260f19c454c4e27961a2c5482786b50ce22c3a514c25925bd27c682786b5161e4cac3398af085cb484c17582e513e2389c51489e9260e1a045214a478c7218743388a469c4f1a04175921305ca27c4a0084f12882389c27894491476291489d9436a89313c4515913b0ce2289a713c9e51c4e4cc2a20d213276e5102a23c25924914edea228a3b22764edc5205445944a096473d87350b4e393aa20d21313be16ac4f249f189e227744fc89f10cd244ec4fb49f189e227e44f889f5147711bc8fc851105c23a82172c68105d628ec17294412802))) (q (ReplayFast.packedGroup 6 0x4f0c0d784eea7f3070c817840507fe0ff41af85ed1f160e0c09893c2a7eb17c46ef53f18aca2c129efc3cd20691d7e3af87e308e54f1e09e89b0a787078c08480c0a76f499c2ce8b23882e2c8a4e6c70f13994ece2418646a7134e24983531d8b96173c2e989a6a17b1c6c38c8b6891ff1a1c98e81c304321c3c351921d225e4cec2f6859b09fa23fc22090bc91ff1a8c05b88fea71317342e88c18a6df2de42e48b5aa69341647e7533f8e1218ac51d52ada67e2f8a85ec3fd07fe00841bc90bca42305cc9084af395e62bf458f85c916292bce57992ad0baa2bc2579caf30b9e2c2a99fc5d517994cae5b285cf16a14c7689786810eb94c1e4e889b10b92271a97fc0e515ad4b6e04c809f01b603a496d52f380c620f2010c09b0042459a90dd03b07f50096012824f059e03da85ed21b21794b9e04d802b14754b4608a90329c4f16c490981c30bda154c71352af8c461ab434b526f8d5e488e38f8748a43703b41695211a78a3b6a8b3c3fd07fe027481d5103813602741ff50e981b6039411750bda07600d485bc1bf147540ee1bc837b00693bc66bd835a9db7078c084822e9d0f324c97f8c4e9c4f124c706c4590a01377e357938c9b571c3c1bc862b0e15310e2eb860e9763188c35a926f20792dd62ec85d5204226b2591c72b1d992c1e35f8f76960b1abc3674b038d621b3a571cfc118812b5e078820506b52afe278931e955b3f0462d4aab85ba1b42548c6f907012a0e35786950de21d2a430c41724ce1cac4304a698286074a52dc40526a527e635886d093d31ac44e1c3310da1238601a83791c1922469338417157d144617183868593015405e414184b249245ba402782821c4416487570bd2464c01342c98d1605042f481b524260b2438884f11122238490e86a1138627e4583851114b5270e388921d0d3a1a8490989c3148627a4531c2591db616ca470c14111222384a0094070b6616c402e84590a0203d47fa82cd1de1238616492130bd206d444888e1189e292c9798ab691c3050416492130bd206d444894010b6604c40e9934891230b240a092130bd240e447084fb09fa501c04f86812766298c24a851d006a0de44488a69166240ec57c4a6988ca23842f481b50e22027c53485b302622a0c3938e0c95072a0c0e98a4a950717541538c2294d31cd46459381156d224634f81c721ee224417d4a638b620502164c68b059127c612c89f094af1ca4317870a94a7445c5bc4a4780aa042c05e4a418b3a0fea51dc40107fa28de19082d294631c44512c69f2439281e1ff82bd0d3519ce1b991ae8593050438884f1242617a40da82c9243a1a8434f8fc10ce627f4584851114b919ce7e0814105921c4490e869d0d42484c278867313d6291412c861f23f227c415e836124ce28224fac5610a1927c61c289dd93e218e2339c2c902821c4490e869f0d3a4e2435085e9036a501c2788a0513ea2774503861f144a28a4995867314c128965148a62940f299c2888b5e93eb1c4490e8a0522761a7c34e86a113ea47e415e9267145229a24facc430a222aaa4efc5b10b6611644abc05d093d1dc6098911685931a040a09213059217a43b88957144a277a4abc1b509e229744fe8b2727fe074c0ea813105c216d42328e4e90af1c9c3854771859205044ab89c30282484c2f4903909e2215c4fa91f9054e0af42d88465092a393c46c82510ee20de4146862f049d27d650f87350baa4fc49e68a3692af050490989f50bd2009c5128a21146e1cd42ec8957244a281a4fac1412426289451089f4944f489c31a4a2593860502510d3c70b61270e2f481b51441009e4e185010066009c00f88d88a23029428881d713e31194437c1310b690b267e0886f09f613f435081410bd2071ca039213013e0b244f88a2717ea23445124a27813e289c5228869144b43dc51249f18d42226c57689f113f9215e031903910ad28963508a24944f1a84a0c4a2585f2094496f49f1a7f20de4a0f486f90de27c435081410bd2071c0da921309e228948fc82bd216e16cc1fd8131244528965108a07940a281a510d3df0b6528162af911693e3500499149e78e523832437c4f11f8221ba4f2c05f00b616d239bc6a10e6d278e21683fa93c311bc2368c0493bf27ac5148a4490df2c9c33a886f209d270e2a493cc91cb28ec584487980be12822cfc6b52221143e1498bb0868f16049c1430f85a60fea175c1090179050617581410d3e1a84909830f186628c42878a9a861f3f04187814105d61a74278859f14521a7435084f1068e2a7a2cfcc6322765102187c1410d3e0bac34e84f116222c3430f89f115fd0bae0a0869f28021a7435084f124260baca1a869f0d3a1a841879429028639eca21430f988a2c8ca1c8aac85d713c4187859f1476050434e869f242621e4175830f09e244ec52088e50ce22912472c4f128024eda43cc59f05d60c3c35cc0a5028607622cfc30f05d60504909859f0d3a1a7c51284f10d7251143388a2a8d735054513459f85d60c3c0a0869f0d3a1cfc83884f1227650fc38b9416861f0bac187859f10f20f9c278846f209e47e435c8ea10a22143412d927901fe459a43cc30f0b3e0bac374c14308de4e3a2cfc1410d421a7c90982eb0dd2277a187c1410d421a7c90982eb0b3e1a7439f89e5151e0c3c3388ab0861f050c4f0830f0e2e) (q (ReplayFast.packedGroup 6 0x2f3e95685cf0b962f3aa3ec71d17091e3e035878e971f2e3c2098b42a8f710342048b3ea8f3064c91c547788120faaa3ac1270e1551ce07180f3045d4f2610993c8a8e3102448a4acf8ac251c255ecabd08262b3aa38c4690b923e7a8cac41923290936126838ea8df0f7c772546da8da173c2e9895ca8db29fc2ed895e9af700a46bd546b8a2e1d0aa34d2051e31519e22b94658b8a46a42df545f85c6368aa2ec20b03b624caa2dd0590b8951660ed85b2a8af2ad412c8b2ca8a70a2c1dc54358afa16446c352e791ca0e3a830d34308c51676237859c9af700640b992d296eb0094552c5f724252a6e55c8259166529ae2f88f1293e30f3c772487f85360ee2423c3570ddd20163fd8804908b10346be459d88da301a23fc6ad28b105063118696804b3f040128373028211fc6bd859c840f16cc3b88b808283081c973836d10fe2c6c55283730281081e973837b06f235ec43f820713e216cc2d8815d02ce29ac5ba85d908fa2114423903a94d7251c4a189d9006a175c23e8c2a93e34b9c43f89f115360dcc1af838104b229aa54dc9f110fe35ec55b8a63040d27c643f92e706da35ec4f88b30840f21fc973837306da081ca1a85cb16222daca238a9a93e30dcc7df8ac890ff3f0410392e706da0de41af8d7b2426070c2f685ff20c2059ca2989f110fe4fb24f8c61f13e1514e44d93eca0c316d40f1851d20c15106393870b1c1718b470554358e6a081aa0ac1c307f94cfe24085b494d73efc5354891878e224297fc3c7158f1d6456352e79f82009285bc1c3216e484a56bc387070204c437c94410b69009601282070e222b5c39581c3258142de300893291cb098c138803490db17646f3424da8a64042012d2e70049081e6bd847f040e09341b9859d9702322c90985f10b3e49bc6438675191909361038d7b08fe322c5d88c87216e24ac0e183fd080228ec00e803324261c9c97f85ff0bda4b0494185010e2621b2103cd7b040e239412687030e0e1c241b98a6f1af62adc44181c3242617b42f884f122762ad4a2f835b07fe0c8c2ce926f0cce2ae45129400849b35ec4418025838610048088a3b0b3a070c200824d07fa106c90985ff04320092472c20728ae516c99f83730e060d7ca148d7b159a35ec59881c3242617b42f884f1282a239299fc20728b6070c200859d147640449739435042a4cfaa1ac1c3080209341fe841b0432009427d85eca82b28949378b329c4f0ff40fb8932840f35ec0e18e270802081c15e8ab7278751748fc4e2783861c1c1b992130bda4b642ff8601282a03b4070822f286a1404a00801f28724f0a103cd7b28b6070c71384010b3a081c598944717124f7e39593de840f070c51d801d07fa10146bd945728b6081c90993c30be204c4a32846f0e9a1bcc2d6546594522c22103d45b25ce42dc0e183fd080228ec00e824d0b3a4044713886d040e108c99d8024a8bb13c42f6545ba8b65172a31c69f0a6151761b681c320223fdc1e0836d15af070c973893315ae484aa2dc36d28b5515e6bd8a9f28ae517458a944710c22dbaa30c5f10bd1517e2029024a8bb0db4a2b945b8386404480654579af6515c58a8a9f145231b2a2bc1c31d5e1014a2b477f8ff21dfa378c72f0de218daa2cd2df0da20b74a175457886a2faa766c21901ed29061b98a411d9942de01790b6a86b070c27e9435207535ee6bd945587be4b3aa29c1db072151461bd8a3aa2df016c8b7544f8b9a513609e9392a89716c4a24c4650c75511609e8386a8871a3c5e6544188ca18e2a1fc6af285d50ee34f8a0e9af71c340e18d7b0e46484c2ff85ed25825004280836d06f6007c22c93c30b6205cca1cc1a30b8935ee0e1870d0e464b6490986010bda4d8c27e92c106e640eca0a94351af54b069608a3aa86f0f4439d543582b202dc0f142078386081c499543384b250c61c086f90c6d50be30f86969c4f389c51d53d38ae64f4aa14c2590701506e0e185eca83304f488b533f803a00bc99f540580aa05ca23fc47f06da070c8088eaf08020c847fb8a3b087a484ca0292ff0859505e2eb8c12a82303cc2ca5407822a08bc0798598a7ff173430453f5a0a61fba99fc1732785484602c81e29d0f1abc9e54933880224cc1fe4e27803a00bc9084ddf862e0fea23fc68508fd23fe19886af0da111fe0e1868111fe377c5998b3124261abc2f8847f285a488c566447f91fe377c23f8b1e9bbf3a1c713868111fe484c2f88ddf1de3172c3044ddf9622377c5894e878d0223fc58e8b1b27ea484a47fc8ff1c4e1a040e18ef1285a484c2f88fc127f6070c99f93ff1d0e501c937941716c5501e5c590250b3e1c7c2028c910e920ffc1fe86ab0b3a1c1c3339403a80217b2743cc931d0e4d949c3866d191d4ffe6368c6f24de2dba9fdcc7f190249bc5bc4ef19de24fec23fc8ff1c4e1a0490985f127fe500c5fc8be117f61abc2b2874f0c0e10142e4847f17b1500e2f894072822500ca0bc5650c155056216835aa8072d8c2069402a823216c5c5540783860dcc51d94058e5636aaa01cc4f0d5e1d3a9ffcc6d153e30dc5f58c6f0662159435786d2a7f73bc45f78681190231fc0e192130be21abc42d874f14b62de29fcc5530a013bc647f92130be24fe223fc1c30cfe4bfc1ff83fd013a0de41bd835b0bda03b407080f528023bc47c5847f0b32) (ReplayFast.packedGroup 6 0x55de1888286aaeb13f42314b95972a104c5a44f6d8a8a3db2ab9c0fb00f555c619182d8aadf073cab750e5898e113411d854521c955be26385a714351ef602182e30f7a4752ab6c03d00f155ae19486c4aad300bc0b65567805a127aab2c039014d558e09081b8aac34b0c168555f85be0c0c19a555da586405aaadd0d5066955663f285deaaaf00e403c55558a923832aa9c0a512c5553e00d954eaaa307fc0e540d9861203623e7c23705ba1f3aaa7c031093d5536019803106fa4512aa5c09506060b748245549846a0a12aa3c7eb0f11551608781f5045d550e0fa8edaaa83013c0b9553f821e08ba638cc7118ba172c643553d801a54ee009904caa7311649fc55378e7e0be2a9ad347057554ce35082f8aa630f74563552fa32a3c6487c8448aa5b17a42f6855308b246548b3552b82c60e529b6c10126da01eaa94c21d07c9446e02f911b04f9549e29a856caa4b017c13e5523a93e00d40a78390aa4305a4816551f8bd217b423093f8aa371c1c2e14961aa3625842e5895eaa3b2a7c55485cd12c5546e2ec85d3152920662fa81b90f622062a7cc6850d514c5e202891494734c5c49a4a179472285a98bc40529f128f613995149473547451e8fc1147e19e451c86b1262e546aa8ec68b2a314c662029318aa37546433c83df0eaa28e42248405122a1a2c51e55199f8228faa8bc3bf205954561df91b4aa27041429c9048a9f7187ca7d8636aa23017c715525d8a324972a87c6a124393ebe29f85390a8e3ebaa86cb5124922bca75ec3051d79542e883854b0b7d41ee0f9809b022a41ea880c10522015426227804b0ed1417e0fb905ea1bb019486e55078cbe46caa82c105066e15b43efc80b0fbd50560f7890aa7fb150c9a852ef8a6e4d42944c09d063e03da8d6c53d08a612a2778c4d50a1246b2463c0bf003e140245fc03b251111062208742914707bc0c3488d889a131c2d38470910b3bf41cc8f588e67040403d40ef85b6029a076c77900f103ae39180eb0e66363c07685cb01de2214463872b0b661dc445140ef81da1cac3938e550be24ff415388aa81db1ccc45f8e550be21cac42d88ae81d71ccc44688bf26c603bc07680eb00e601c4395872727c222bc49c842d081a3e24782864b1f2e1a3436348bf8e46234244ac1050871223638a872e907f151411a90e48e671c8c399883f11361c8c3958a05115d20fe39987270e5620fc1538a05115520fe15388948e671c8c6c7873311364bbc44647339b1e22fc3998e550be201bc0368023002e20fc10a8175282a06ca41fcef1107d50562f88ef107ba20fa399cd8f117e1c5439948bf81d61cac39187071b1e037448795032a0a212c09e85cd117e39a45c1941504515416391872b115e0d8410a86ed10d1540e011801702ea08540b95501828616ba45fd0b9117d4d6639583c126b153fe3848705077153f6943807aa9f750bc12882bd05f153e619684488f9308d43e48e7ca4e314dc9385233861248caa7bc0bb23b90fc635383f0a45b1a8c91651d581fa4752a1bc7250ea650da9d4c0fb27510a060348280a2570434895507580ce41d274fc1391d3d439632590e5015553d6269803f00f153ce3e3877900ee0014142505d81264172288c51108710d3e1a7833f01ed53c6027808ca9df017424e54ed86e20e42a75c115215153a618e92a8a9cf17dc9d854e58116538e0c781b2a7634ec460785d518ad53867348dc703323a62a6fc0f101e61b1289ccf351dae38d489c8efca9bb026404f852ea9b7496c8dc8528a9b30644a6bc5c5297e170a9b7c191077104be383812e8043026c04e80e501ce46640104107820e0302001c0fd00052b462048ad08cc7198c3854977881225da5a8cb5126dd523624c948ca9ab07dc90f54c9a5a60574874530b81c224c27b3c37329050d063db86ee84f70bf417f834105b109a613d82689ecb17646174f1b8bee17a278bc2dd08653b3e04d809d08013b1e78b930b1d8d3b2e7a98f650e8e3d9a715c09f2991388e10283fc9c2f385c78d8e2b05c23b3a70bce1705ba0b8c7114e179c2e0b7c7654a5f881a102452f54d3a9364cdaa68c1c10bd1504606f9410a30301148c054cf847e0b5aa66c36d0721532e0fd81290329532622c8034a98f0d4417f54c586420b62995d4a514b92d4699585d516a151f63a6902528f9530e2029236a9830ca436454bf8aae1302a5ec409086952ee1b583baa9730dac99b54b789fa14a2a59c1c1296652d69fc85eca967179c2f4850103823fd2a58c1bd0bd12d465a78b510b962d6a134c269293e52c2a3dc72929361c2a9c4d47b271152c60a98390966b102459a54af807601e2a56c457293d52ae5f58409176952a607080df0855529e79a8ed705ba3c7aa52cadd057e2cc2a51c1530069528654085cb14fd527e1b7837100695236242948ca9370dd4a4d549d95162aa42e48a9ea9370ddc01a54998a9a1652a4bc1df0bd93026a4b89a50bb23022a4bc5d30b96269aa4ac7490e9e1c74a49cbc508122fdaa46c169291952462f681df0b65505e0fc8edaa7132e5c2098b4aa60f4e24983941718b5523e204874ca91b4c841c9836f0069522e5e386b5178952260b48394a90f1cac1bb870aa90b00d40aa85b2a9071cac81a5481831e0ecaa3fc15b07294dbe9b78b6ea55b172c59b4bcf979e2f645f585c917dd))))) (q (q (q (ReplayFast.packedGroup 6 0x1c4487e84c70996329c6568523093543f638787111d5a12b4653844b094142f6387870d0e2200dc002803b008201240238ca7192a326c348849b22aa492c14d82ab0c92148c6548cab193a3284656853d060a132c88984ae9fb309549314d5b8c06166267ac7ed0fc52236446937900f933b629b8fd923591af628e84a28c4b148c8f945a58b4e3f042f042c58116130c0c681970dfe1af4ace90fd058a17140d586251a8e328c01d807d0ee61dd43f69053235a35242d28cbf23ae179467a45a58aa6042492e85a509dd189687e81310116567435e85a719da00ec0208ca7192a042411681dd0c4a17b2676c6ff058a17140d5808b19da328a312c51d0c4933de07f91ad0a0e47c2676c5a7058a43f435e808b098606340cb807d0ee61dd43f6878119da13bc6ac81150a9a42fc2cc91ad039a140c6ad925d198603ec0544ced858a1bfc2e281ab1a8e022c35e82c5032e130c03e87730fda139c33d877d10161dd43c086ff0b8a06ac09894e521fa567438787110e82169407080f90212044c1098ced19ee128c281852d0bca42f46648cfd039e02a285ec5a723d614dc2b585cb264e354e387870d0e262c9c0a18a4499ef46b42258459095214dc6b54ced803a017c3edc295057516963b987ed098646b4098822d0b4a3524312c70f0e22116425185e52421169626184550a3a17940f144558fda46b46a442c5a1fa04c4a72808b032e16e40d987db0b4e169485e84c3007601f43b990670f461f3403284a709ba138415182af056a33b46ae8d1d1a1634d408d890b22a64ec40818235060a033467b8d5329fa0a1493991410c4a34b46b182c50d26115285ec4dd194d1f6e3ed803b02621c4425c94e50986065c3ed807d0ef21f942f090bd0e614ec60f6890a8fb7022c09890fd0b7206cca72818d0986065c64c84e105460abc15a811b195a327464d8ca10fb63ff43f2818325ca17823edc105046a0c1438787110e261f1c3ed8283073232948a08cb30d9a31845898259066d43f604584c3032e1bfc2df85c3035643f46518d4f09c200ec03e8d4b0ef21814aac50fd8b4e211e26e8d448d7b130c0cb86030d7a184c42390fd0bbe203440887e50f46201c3bc808b09de130c0cb813129ca16e40d982b5276233b46778c99292b040ca7a53b1921607b406480d500fe32b46528ca10ae245043668cb2a1fb022c42386030986065c2d38ca7007601f4872c7790fca178a423c4dd108e1f9404586bd0c26065c37f85c50356351c6a592711945211e30184c3032e178e7e085e28d7b1cf430c86ff068b13842df42218a0e49d20c6c18d0446063411086ff2b32211c96c86bd041e03dc1a285c30316085c0e58f1a8d7b1cf42fd857d0c310d162f88847068a1aac35e938d0e1a52521a2c73d068a1d0437786130319211eacc8847031a0884381873d0e823b3c1fd90e50bfa17ec07b90f90646184c37750e58e26361e01385e6908f06341108847079a083c37f87032b32489481a85fb064a361c2154d019a0235646a284cf0572329a680c4c709aa351c15c8ca8908f0634107873d0e821c4c213842d068a0ca43778613004e474a0c6c2210dfe1a34acc867525b206342e185c5297e496c2ab803108ae443c42380f699e71c446848d2b1a923544ad986932761211e88785ed108e0f7410a8ac70832072a423c3450e221c3488786ff0e061cf43a0822d03ba14bc8bd86ef0d560c9c19490fd2b622d420c6c7110e1a1bfc39e87410e26063c0c68fc1108e16fc2a585590dde0d34ad9950c908f1cf43a085f10ab615344238cf2831b19d40c685b919f3496c2f3418d84424b640c64cf38e221c34adb8b50831b1c44386818d2b3203dc1a2818b032e1cf43a095b9179e0f7410a8ac71fce106419083250652072c37785ed0b2a146428a8cf91a02439468e8cf32ade32ea680c711199e358cab78d0099f332a467c8d59198a03ec08e81cf117d439669590e51a8956e6388870d0dfe16fc2f8818f16a210c4adb4a3f947e050c62d55b78e1a1c4442d8bceab6b443cacc86ff2a1603da110c2210d1a087c1ac808702621cf438687110e82538c5a881150dde1aacad855b38e261c343888af30e1e527412c93af98c64ebc63b55b18e1a1c449e58bceab5b173cad654e3879a538aad7cc15275e302aad6c5d518a556ae3878711229156a6386871312ea174457e510f8dfe07e4887458d8bf61632ad3cc550bb22702ad2c97504b2275251ac70d0e221c4c58a89c7026e28d2ad1c5cb0ba6272aad0ca35027a27f241ac1310e221c4c9698834ab3f172c2e989cea9cb0f34a72559d8dfe06340fc85c29467172c519559b8e1e1c4c2e58143162d566637f9368ab2f14b42515595827a276aac9c9d7027a2cb2ac8c0491119036608280d8ab1f1c7c209874aab1b0f4c563558b87be47faa7dc32d29f556262f68e1b0bcd561e1668400a2ef00748bb558582024212ac1c10f045153a62698f449c47156ca7441ff83fe388aac0c36507053afe0808303046e00f416e83351d7e0972abfd55b21094fae1b981c927d555f6395818f0b89041e02681068c4316cc02e85b087d7104c1b483ea88cf1abc34b440b800e040c03d877b0fba003429d923321ba102c21a425f85c6004c00387c30f021dbc8ea825f0c42119c31a557b824a17a2abcc3c1236953ae04e832329d5) (q (ReplayFast.packedGroup 6 0x341a099c2cb07f502263f6880c810f022404385a7026604f47e08a349d1f01f4679d0ff235928d6386870f106b275499889d88bbb146408685490b2d0b16082833482671c3c3868713026656a4593867b02774c9c59641338e26173c2e982c512d1022638687110e26022406bcfc11629022638687110266022409d8a34811304cc043870d0e22177438681330c061c446799599010e20d437f873d0336067c2eb85d9182631bc06b8ceb1946139427582a501120ac4aa28d470b7e351468d8d090892113441f8fed1aa1035e386870f0e22318c67981330c06035c043874105720abc64d910f04b2547417f80af017608bc61b843d0aca32946a9c60b0e8e1b3a679c1330c06021c387870d0e220cb451a85d70bb2304c631867b18d233a4a8e834908722faa674c25924c528d604381330e1a1c442eecd53138d04ee2eb85d90d1a304a099c1330e22021c3868c5b137a176c604867b054e3152099c0870bba04cc3868711101d04ce06b808702621c0c38687110336067c099813b1f8233a49a38ca3193228d41e381dd07420ff4a558ca499d31c34389821d03c633cc1cb8ce899e7078c67982b91932325415182af056a366c0488c9d1936328465280690f92097c73e4cf399d6328c65f82b705620a946998d092252346a674c3e5299633aa51ac70d0e2654a465145dd810e1c3438885dd101f3f044e345dd8e221a34386867b027604cc261870f1f8224446318c6f0bba31a4486880f146a1d8c993861d089a425251ac70d0e1e1c447ec8c6281af021c67480d7146933a604387110e261c346798e8f19d225aa6a9c5d5134a19ec6a94e8f810e33cc0a18a359f8228d26a9c2a7138133ce388870d12b63a3c33d82a712b133a61628e9e88ab0d0c22442c58e261c344ba867b031b0a9c4b740d78e1a1c4c2e9813d027227f2043c13101ae0f74043808b042a06cc10f82c525b20634674873d0e8219ec150829b1f6e112417c83252362115414a4ce9a5b2063406b83dd0262021c04581b30e7a0eb4423c2a10891063604380d707ba022c10a82c50cf6088c218818d0dfe1cf438988470686112415d840504a216fc2f88ce90b4e33cc2e58a172b36050c9318b1899e718ec6a94ce98e1a1c448178c6f122a31a2423c0d707ba021c045821f058a04c40d9959903ea03dc37f85ff0b7d115638786ff0e221d0400e8033017a16fcada85532b2e13ba162c08709c2035c1ee8131011606cc2618197108e328c6a585a7009201f43bc87e50bbe18142dc8d4e810f035c1ee818d0e1e1cf43868741058a01cc22a8087010656ac1118fc90d22196415882b7097e1124106821525060be43e08531280233ca22ac3dd026208540d981f5043e16e40c592d90e1a01cc387873d0d2212fc07b8343089246540e585e8858b035c1ee818d0e1e1bfc3868d470d22192416290bd194647ac6a58fe10b7d0b1637f81a90b89035e06b82c501061154ad587110e1e128422c82b908960634386869105620a9415b86491a12346c6998d471a9208d4182853d050a4234258445581ae0ae438682c5031a035c04384550e1e1a4415882a5056e34243248d45098e13446a38d4b1a3634cc25f8fc90b2e08d41828503050a1f0c3c091d5197e14648e9445581ae115415c8d4488ab035c16287030e1a1c442d38c1305720a94a4191f081af065c87e818d058a42f422a8ce91d6a357403e877320ce1fb41e6870f0e1a1c4434882a3055e0ad432480d722a6169c60991f1a5ca2d3a8a9c6491ab23474685865922a655226aec4d509ae357275ac2c521fa1154674818d032e1c3c3868eb523e21354348865f0cb20abc15a86491a3a358c6858d35269e415449051f1832e43f40c682c5217a01f43bc87e50ee6419c75a854b08aa33a4387870d0e221d04348865f0cb20abc15a8649250e347468c85a718222f342ef83310c0647c2943c70d0e22454c1428287046a342c2d392e51825454e18983051a813ad616290fd08aa33a40c690bd032e1c3c3868d0100fa1dcc3f690670d220a8c15782b50c92035c68f8d0d1a6e35c611a8cef860a0a1206bcead095e12b468e80d700260a12674c18d0dfe33a40d58fe10b8533a667486ff03561712674c7110e1e126c281818d217a1d04ad5805900be14b492d8197035633bc26b807d0ee61dd43be87a320ce1e044058d7119d2242c32c82b501aa345c8808d069ae3197c3248659056a35c468c934f1a8135c68ea9143199d33be324806519de3444664865f0cb20ad408d809101f6348c6b88d3b00ee08d49a7825f250d115687e818d058a42f40cb91530e1e1c343888d450d22126c3248eb51a8e133c8f5807d1a961dcc28a84549d6b1924ad586590cbe016402f8d511a3632fc684934f01f63ad28a9d0fd058a1c3438885a709aa4de287ec2c5222643f46518ca70b4e326c0c6870f0e1a1a4432490bd0e221d0415182b5193a32840348305046a0a143e187cb0f021fdc8a994fd09a232b4a868c9505fe0b8c8ea846b152d54362a5810d0b2e14646558097089e1d8c08d81ab193153f6386871126f33f0460951f194fe166c2c980b305fd454e6538ca91a023ab287ed11319360634162870f0e1a1a4432487110936140c65182a3056a32746508305046a0a143e187cb0f021fdc8ea8c9500b243f48aa8ca8a2270abc65150fd8e1e) (ReplayFast.packedGroup 6 0x381c94580f92c5603dc700854d21a119863308df2a517381c0948ded03d20ba46f880690126033c3319091211e4a546fe864b2a7612c2331c12b0252151c2a28e05201e37f2330c3fd05b10ba6b0282e886b30a84af7430b87ce0b62174c12b005e0a5465a87270caa1c2a067c30105d2381c01780cf0616196c14a430b819e0a746fa83072c050ba6067830925150ace1ac86c281a3198433140cf8602008c014802f2c3e37c418983050616381c6fa8df3019e03dc16990f723b5033e6f8830b1be60c0401782d90626381c2aa8dff0ab237f4229855b1c0a008c1858df3060a37d41888df901a2033c08c8031003600a41f3903b07ee37b48db87b305d237bc11a8765007a0acaaf0c197254a37dc1d095e0abeb07c4af183a11bf120763028539103a13746fd95f50be958b692d8d770c0a14e4b1584dd1bf653d4afa8773102f205c2fa55f580e6130c302962b03de07ac0f88deb1bda37e404d95f529ea1df4405962d0aa246746fa84b92c6957d60cb95f4ac6b154401f86050a72574436586cd22d2381ab19c0650c0a14e4b158794ac6314ec2a285411c0237f46ff809f105558be29d8315212158b6b15855d1bfe39dc29a856aa1530c74854557787323a04abb562b82065882b14d1b31bf55896262918e85670acc6bb561fac42587c0fb8df8ac3f587c0fa8deaac3f587caf58df1073258943d590512bd637c41cc81e526aa39f40808def055637d2b13c1012c4158960fa81f31bd641a46f65603ac0637e2b11cead1bf5588698e8d76ac3f07d4952429d853a37dab0ec11322394a2e1508df4a23f37d4409c2b51bed1db670386cd0a760414324830109724a546f5806703da00246f8831f1be64afc40986bb0d261d1c6ff876d1c0900260f680670732002484887670f8a003c14440098012002c88f476d897a539c70385b90bee37ac9fc86490bca37b4b0e8df503ce4a2c2d98e03012a0c040708cb50a061db47008fdf0a2e19c44de819703021e943d881bb03720fa40e68df9088242fab0ec30106320c6c6f88df904760e64b0e476d83ce019c366810510061db42eb905cac3b0a243d490e290071b3440154e79c0e038429d85450a8e38046fe8e051c0612e42d985f71fbe19c435b94e7185631fc2e48c6cac3732d429b85391bfa57747025619832a37aa8a6c30305ba55fc8a690c4ac2f0c9465a802f025a585c38593370e4e0a52b0bc02f064a1984b018294ac2b1b3419b51a7a34e37dab09cdf7053237ba156c2ad1bdd58463f987f51ffa41440c0800f0509415682a8286ac1f0a0c82a807ea4f7451493d51e3846a0c14082855b0aaa38148f18dfeac1b424484796072359478e04b853700d6581c8d687f5211e4144848828303de07ac1cb8deb23c637b2b05d6071bea041401e807b0ee61fb4af78e070aaa46b46ff5609820601ea159c2b31bed581e2658e02ac0b0e8c6fb5603873e37da752c0951d4957eeafe95faac03192c2a2908f0f8a12acaffc013015557f60828313099a3db2aaac5152aa9209616e8824946f0c14034904d208e08cc11d82db146e37caafdcd77055b0ab46fb55f99bd657de2dc8e04abeb366c6fb50eb9bd64a9487555f3abe637e40f485e51bd957ce2a994c0abe3578c6fb55ef9bea0c2408284cd1eda57b66f895eb854637da844c2012bd2065400d8e030996133c70090891aed57a66fb81ad835a579e6bb95e5899e380aaf1d12d035604a46f681e91bf2578621e927f1705577e0558dfca63b0ae46fb52958b7243463a38e048caf438c86892948ca3195c328530789ba3692604cc091bb213347cf4c09898a13246f149bda60e302498e85db0baa26f2a55c38f205a016c0b74b958ba617646294b938d420d34a554927924e2fd259dcb3b168e104c5c94b3b881a102459d4b3d972a10342048b3cabbb16dc12352ada712577420495cb081a4ab2aeecb8f0b962d165a28413172154765f58a1902862bb24b0c9612a39549e0c9932e9cef549c73b85091c01549e28585051bfd39e60818e792a4d576e68995d9810e334a741ce83190d41d608d9074abaf0784aea52d781f64b5aaeac05502e91af602c870f0e221af2ae9c05d02e91af622c86bcaa4f1414a9355b9ab720bf2ae8c10309ae15c486c8078ab9f021c64b50c3a18615b2ad5c0592b5557360e38eae93ef00442544979880207f41fd495992b228bc09e89f692ef25dc4bc55cb8812103459c55c9a5b203daae3c12d0395044608894f0ab8b169c26389a4966b103459a55c3803a00cc25055c182d24b4aadfc15b25a556f62f89224ab771a8c24994dca5fb1a9497e55b9803200ac1a6827cab6f026404e873f05f9396617082df1cb156c612882f6ab531a8c96d848929b9465e04e809b232d567615f8ec6ab37114c29e84b0a487027404d9242ab33496c8dc852cab2f09aca3f4a0f8d42283aacac4930b69283617e82ff141a43e2ab7c0312aa317b4aa885e6aab35524166921aaa9300d40e49166aa5313ec2fc85e6aa1b0bf4a7ec10b017d52ae13582f8826b0d9c09a8382a50f15548b451f193a215944dd51eba192209a87ed0fd162946c638687110e262cccaca8c6ea2a7043c745494f92ca25f40a1894ea21f199c34850fd88de2c2285ec1cd19ed423621e91409fb3040c0808d3a9d6b435419c4e9f8236060a51acd110dd6))) (q (ReplayFast.packedGroup 6 0x4a2c3c5905b0ece065c1cb83991bf210fc0898425037e089a3c5c12f1bda00bc04a878b1be50c2eb109627025237ac0f780011bfa04bc6f680cf005e0ab43258e07061602546f983230f17072416c430b825237ac06781ef05670464952905a855b47d4a9e84b0825f04a40da812f000217120c1c0011bfa04a46f58119004600a4b0f80f92c5603dc700854d0a9238148f28dfe8197196c703400180020ab498e8d77000219240c18397025237ac0188cb50732032c6fc8df7019207bc0f3817b1c0a37b42ab843d025a49cc6f98f4b20ce1dcc3c5807e8197033c06580010c9204a46f58183073237e415980010cba194c0c183970062006c0118029005e587c65a9221085d0ace18d83211bea37ccb138ea48197588409492a5019603540008649025237ac067811905660602144cdf9250637ca076c1291bd6008c014961f2212045c6fc90f3073237c2000c0310616130400084e11c010006018830b0982130c0948deb004600a42ae962b000238140768d77254a0a2406a81ed03ce37e46f6919d1bea13746fd94f50efa202c3d5856d0bca39da3d5c6cb0d9a462c70347a9807e39e4331c5e51bfd0a26018830b025203b46bb92a52c5613042618deb023244f2076c031061637a2000d62b00620c2c26081291bd607bc29c800109ca35da000c0310616130426181291bd6033c08c82890302416c7fe800101d90a260948288861704a46f580cf023214cc2ab85510a9638146ff8e0103de025cb15905b05134c749528d76830704a46f580cf0232060c29985570aa2152c7028dff1c0207bc04b962b0ecd060eb1082891bea589c018830b0982192409480cf254a060c159cffd29e60ab632f8df085130a2470080310616130401180292c3e0acc08b882b2152539a144c031061613043248129019e58ac701931d1aee198c0c192a509ae37d43d58ffd055a41443bc8df100f2001414446639c0604a40c18ffd254a135c3bc8790861704a4261830b1ffa1de498e8d770cc637c41568df5254a1e46b13807e855b00a4b0f82b3063243ccb1882ac8cc74c746bb830b1ffa1de43d590510986033c20186631bea032c15946638986033c1f4c3e900f5100e39983e9800a0a0a185d31d1aee060e0948deb02324a940c142b3825237ac03380cf023200c4159831906360c5c6f88df91be607b404a9079212258ac70084e10982192499e82e98f523aa2159c0230052587c87642ad9c0e1994159418b852a0e5c871418987320a0a094c1890316381c1938df1055a0c8c6f9831d1bea0ca46fc904b1bee0e5c0948ded07d2589c0958403055e37bc17b82dd14be1f3a156c1890316381c0948ded065237e41918df307d20ba408c82ad0f85062e0c4818b1bea0c5c18c8df31be20c2c3e186630c923d2a331c30b0f8606240c58df5063237c418b8df30476577c0c4818b1bea0c646f8806905d204a46f68093019e0c2c331878d2c56380407a803109c21302185c1291bda06240c58df5063637e418b8df307d20ba408c82ad8f6206ea0c5c2ad1be24c746bb8065025237b40c483251bf20c7c6f983e92c4e038408c961f0cc6418c0c581cd061610c4113430bac4e1f3cb0942adac4e0ba40c480f5025237b40498031061638142a387911aee28dc6fe82ad0c9237a627284c0855b589c1564a37ac4e192c156cde905591e461748069025237b404980cf2122423c3c990510f2237f4325908901551e4617481291bda024c067818901ea04ac0188cb50cc21e2e2618ffa8cc31e2c86e8649007e58a2185c6632c4e58841748069025237b404980cf212216e46fe95e52c010ba60c480e1025237b40678023005203240f581e91c0a37e47f6931d064a381c6bb8df10b7237f4af28f6c831304a46f687911bfa06240f595f6831300a4011961f031203dc94f830b1c0e58746fa86cd0a7603e43308df905d237c40948ded012628dc3c88dfd031204a46f680930256033c01886490982403c27084e51c06381470096331aed1e461858e070052008cb0f818901ee0ba46f880cf0f21422600984b08f2303e498e929f0ca3581c7b68d76861706243308df9025632d432894c0831304a40c48dfd0aae15442f741898f2238041748df1061606246f9853300d204a46f68093019e4224703855b0aaa38146ff81eb2c19422611d8533025237b406780ab0c961f2c75287f703d6422470284530aa637fa3c8c30b031237cc29980e30cc237e41748df1025237b406780290a9644c42a68dfd1c0e381432581eb1d490c2e98e8d770202447a0c4c6611bf206246fb83a12bc5062629982e91be201a40948ded0126033c3c8879321221ed4828908f0616381c0c485510a9237f4700864b2bfe42262999607095506260948ded0126033c29982e91be201a43c887b50616381c848908f01c619846fc8119003600bc6ff82d907ce46dc70285570a9a37f4700864b08a643842558d77098642240c4808c86170464017855b1c0a0c2c8db4661a1a21ed40948ded080a04ac017866103d204641f481baa1a3434494581291bda07a41748df100d2024c06780230052587c3c8853301ee54ec70295ef0a6e16e46fe55efa1a204a46f681e90126033c1748df100d24a2c3c880290046587c299929f01ed54ee29c929ea517008c014961f01f258ac07b854f1c01434601180292c3e) (q (ReplayFast.packedGroup 6 0x25c98e8d7701a2062c6fe854b0cc219240c38e02800b034488f95eb1be20c1498e8d772c4e0194000961f209a41dc00283970732410c1748dea8ec337e4361c1ed03e257e2328c18b09c237f2205c18b1bfa19443248e07081637e40c58dfd01a2447cb1395eb1be20c1400492951bd5198e000961f032e06541ce8df68817062c6fe854b00e64c746bb911f2bd637c4b0f92831be6138492d86492aaa3d2c6fd9067007e1dcc39984d51c0503460c58dfd0816380406886631c0e15046ff865189c2496a205c6511c0a447caf58df1060a589c98e8d77081608f46fc818b1bfa01cc29d85351c0e37fc04f8fec8cc7587c0c58dfd00e6034470385411bfe539c83e40d18ca2381488f95eb1be20c14b13931d1aee102c11e8df9031637f403980d11fd9194688f95eb1be20c14b13931d1aee102c11e8df9031637f4039961f0a72151c29f8e011c0e37fc194907c8817062c6fe85b91c0a14e42a3840b1c0105ee1cb80012c3e065c0bd96188877192c205418ba63a35dcaf2818b1c02447caf58df1060a4c746bb96271eda102e01b8e068317129c88f95eb1be20c1498e8d772c4e587cafe818b099a14dc70387610c92102c6f9809d064603dc0378deb0ca210ec04b8831215a37fa328c1ed0ca237e2205d5eb1be24c746bb911f060a14dcb1384cd0ec21924afe8e07094e062c20594c11bf1194665a81ef1c0a462c258c6db203510ee03290ee881757ac6f8823b012a14dc98e8d77099a447c182962700ca43bc29b931d1aee133488f95eb1be20c1420582830f96419c3b98733000e46fa205c1ed1bd60e5caf843e987d237da201c2db066d0fa6afa81ef1bd50e9627383a38a2a165a1cfc4cd2c110c9e3df877a85d3065c0ca429d8a6e13148ae418b9bfa37c414e8def0316381cafe9620853b0c14035962b0a6657ec70385550ab637fc702809708a6581c83280012c3e07bc6f5931d1aee46b43fa87f720a21df403f83e9032e0ba20c5c32d23c6582c6bb4185853a380c26b855700e20194b0f8cb51bea16e4aee8deb254a1e443b987770f460c9c0c58ded0136061407b4327ac560c9418f83271bf237cc70381ed012a58ba0c2c3a50002587c6fa8df7025e065c95283a3032904be000812f104237aa097c7730f9a0e7c6fc87a303da04bc1cb8184825f03e4070812f052a586c94f439f81c20a646f780f92c3e0e7c14a8fb7046645346f943a5ac260d6601e80f900f50c2e18296270002587c3bb87c500fe100c0cb92a505d30e5c0ca42b388ae589c2b886cd260e381a156cdfb007e135c3d58e791bfe05f63be877b0fba1dcc3d184d7060a589cb0f855124b646cc6fd881d1c0a16e46f5823d1bf21eac19c843102fa0ab49cb92b0855b079c3d48dec82fb00fc3b990670eea135c182962700ca0c841948df31c0e0254825853b103e102c0be91ce847b37ac0f690ea830f133c26a8dfd1f9a37ea067c6590d8500de4098df51bee380cb1386dd0a9e061c01b8df30ee608f46f88327019d00de98e8d770a9e000465a82ad00fe01ec9528037007e00f48968dfb1bde0e941ce84e70c8a16cc8c642ad89aa133c6fd8dfd0cb246ca11ec00120ce3d2c8258649072e44b46f5839922d237e20c3d31d1aee045436e854f2c3e027419194eb223a01cc0318dfd254a01fc87f91ad1bfe3aac32495552c45060e22b9306825f01947db823d1be637bc04a830d007a410a094c453096103b608b90a881a300040158019005a027c6ff853d1bfa196427090f4819f196c3634001800237f40978ded019e150c29e86631c09033e01180292c3e060c70280ed030e381c2ad80f7253e03b40c38e070f16060c70282ad01a237c40008dfd025237ac03380cf004600a498e8e232c0e35dc6fa90ef05661fd43fb90510efa100c0bd807e856700046fe80d11be2581c0148023030e381c0c18e051c4637d498e8d771d7a19240948deb019e019c07682ad0f1643bc8d695f31bfd061e07681831c0a008c0978ded030e37d48908e01000237f40688df1055a033c98e8650830f00046fe80d11be2060c70280ed004600a498e91071aee57f470040ed81a237c40c18e05025e37b40948deb019e04642f28dff012e03b40c38e07065237e40f690e6830f03b40978ded030638142f28dff01a237c40008dfd025237ac067864b001213e46fc8693064237ca076c0f5030638140948deb02320324b1596271c0237d4076831d062e061c7038df30f4a1fec0978ded000237f42f290d71bfd034698e8d7701a20c646fa9627025237ac1928df903da0c7c6f98095019e0aca068c1831c0a04bc6f6812d025237ac0678119005e32d415682e91c0e03443c58295072e1d9c0f696171bf10ba617482a51aee00041ac8dfc85d3060c70280230052441c70042ad804600a4b0f80f92c5603dc2a68e00830757b41858df5000237f43e78e070c960ba40948deb2c3e10ec1568183072e0e648d38df885d304a46f58119062e0c6c6f98df907320ba4451443b8f9e381c1858df5025e37b40df843b06361d1c6fc443b861637d408980011bfa1f3c703864b025237ac0f7812f1bda033c011961f055a58ac0c18e01073241ec6fc8df71bfe10ec8438227032e5842156c0011bfa1f3c703864b025237ac0f780cf05591f3e1858df5025237ac0f7812f1bda033c08c961f063a) (ReplayFast.packedGroup 6 0x74017816e92ab03844aa4d7795de11bc5784cb582ca054c7054a5f80ba46324e0c38d20d525664ac89c10272050c4b749c1938204dc5874a378212030a4c4c05923190f561ea838e884b08041928424829b169c0a6497789c245ea451c11d117d211e264881e90630e7c29b93729043016c02b81e2903f47b48d6481d81b6039411648138516520a3fac2bf255d1f8682294c107f51f561ed925e8f9f1d4481b47c98d4248223dfc05528391eae08487a980aa02fa3c8c3c52059198e3938293206a52040c78f670e061c242e185c52952155c10284bd01ee51ec18d80830cc60aea3c6c03305ad1e2e6db8f3309a63cba3b6c3d928fd1d862b286ce8e0b1a7c91746c3a93e0e4a35dc4950b691996a8a805b2a2d0f0e1b583c32455198e02d8051036519861b583c329051946135957889ef1a9c17f43bf86d654541df90b3089112b6018801f02d910ee55c8aa90aca2a4a21bd5a32b4d102e04f8553254d0fa639f844886b33a5c73381991b890c2ea70830b1ca2067c6cc430b833a066c6c542e9936626d42e589ba858f0c2489b42b386a21122156cc0909a6377214cc755108e10da144c6a10d4e165a141c37102a64902140c6ad0d9d08f6352864683771d6496a41ad8f36051a0c5c46509e253da0c3c46511b5061623282511c9d05fe06e92d1022a5444296417d8d4e00920bdc73f025f14a429780eb821a02f206cc7090e0a0ed206ac0eb26d1034619492aa819b25dc20684131311032e08d83990f91004e2279298801701647154005937a39a2000d5ed1bee000418282b51be90006000800501f24c746bb800b01964a7c29c853b002638147038df1047a37dc8468df88197002c1cb80cb1be203540008deb000a03e498e8d77254a415a065c005253e004e0098dfd263a35dc29c853b1c0a381c33281848027001429b929e801757b40098df7087a4c746bb961f019a37bc11a800501f2038400980d10ee6419c141839700161f344098df5229a37cc14280011bd6032c939828103ce37b2005c0cd1bde08d4068877320ce0a0c6fb8013000a03e498e8d7700ca05ec40f843d001503460668def263a35dc01e8001000a03e49528076819b0abc6fb400b812a024c0058df31bda05fc14140cb800237ac00280f9263a35dc04a8093019a37cc6f6817f20ad004eaf680011bd637e40f6800501f24c746bb9355263a35dc9528001800a044c701931d1aee001400084d7253d00060008dfd0b723814701931d1aee37d40658df1000a03e418588070026380429c86050ad615c41598d790d9a37ec6ff8e07006e19640be4013822a0012000cdf5019637c418280d10ee61fb483380d9000210ec14280130959000606887730fda03646fa80cb1be20c1483380011c0214dc254801305060e5c8968df681b34c74af340d1a63a35dc00280f90002587c0688195032e57a403f40d1a63a35dc00280f901ba036c0008cb50e56380c267835900f601fc6f7803f0cc63fcc93d8dfa81970004b0f80cb2c0a0652065c00501c232d40c780cb1bfa16f4123865f0529032e0cb800501f24c746bb80cb0ee64214b0940cb832e37d400280f9263a35dc3f68df7035a0a646f79085025e192425785450195003e32484ae800b062c6fe800f000a155c1f48e04800b0014700818b1bfa01cc98e8d77223e57ac6f896272c3e03646fc92831be603443248f4b20ce1dcc70195e122e9034606c8df9001e0014700818b1bfa4c746bb911f2bd637c4b1380d11bd607bc7028e03254a135c03f91b30559034606c8df9000a3804068818b1bfa57ac6f8911f2c4e4c746bb85b91c063814af084d70c0a58b41858dff100e15ac1598d7881b3003c0c586c31bf9003e0028e0101a2062c6fe8073223e57ac6f88305263a35dcb13961f01b237cc04e800f1bf600fc269803721ba1dcc3bd80970016419c3ee8dff0506154494180f71bf20c8c703840d2465003e06c8df3013a001470080d1031637f4039911f2bd637c4182931d1aee589c032961f08ae003c84880971bfe154494180f71bf20c8c3b6818b1bfa025c6ff85512365003e06c8df3013a0014700818b1bfa01cc88f961f030e003c260928301ee37e4191876c801f1f1498e8d7700ca447cb1380d12bd637c4182818b1bfa15446ff80970f1a1ec42ab8e0525761f540028e010ab2381c3668339086203d406c8df32c3e0a246fc842d243e0e5c1f383f7050637b400781ba8513062c6fe85571c0a15643a38e0681b3001470080d1031637f488f95eb1be20c1498e8d772c4e0194b0f809504763a9495f90910c921f4c3bb80371bf6115c0c3925b1b0a13046ff8e0701ea1a4c06c82c7086210248b28df8830f4c746bb911f2bd637c4261830a806f00fc2699608800b00dc0c58dfd0a9601cc98e8d77223e57ac6f896272c3e00143b092831be6061c3248fcd1bf600fc14487fd0eee1f1403b817b20950a26328818b1bfa152c0c386490982112c2058dff1c0e587c03980050ec24a0c6f9869301a232d427a85030b2e45ec3718fd6830f102c6ff8e07031637f42a5961f00e619440028761250637cc34995eb1be2034488f83051e961f0c3e587fb0fc21aec36585970a0613da002c40b1bfe025c0c58dfd0a960344039911f2bd637c418296272c3e061c75280050511061e88f95eb1be20c14b13840b1bfe)))) (q (q (ReplayFast.packedGroup 6 0x3ec0318f331c66479c14b80991e3a3bec92c88e4829b399c01d839106e20e54120902d039a0dfc03792d90f32532c0ee81971c663dd491b904b0ee61dd43f69053029a3d84a88805f1b0a49047b8479987220dc48168799032e47d23ccd4cd25b201bc7338eb7023a024c01d806507220dc41ca8241039a0dfc0a287970f3203ec0808e331e66015c14b91e7006a3bec78e925988964b723ccce6706fe00ec0e68eb7023a1e640a2523789aa48dc02f8f60a48346b47b45237899e13547b48d851ec147d60fa8194a3e7045c2cd400d9ef63b5c7ba8f6b001a3bf28f6ca9515322a7287dd06d21f646b28f2c3c12059478e70d85b2906714b44198528a3af09bc11e511986ee44628e7c567050146fe2369326a30716c4abe9183244946d605095b0a34f063c1e69236a10347548409072a307115ca5f51758b6655f484684570b61459626e85b0a2bb0064ab3514d8c4e08f2884c0ff221144f62fe9526a26f4f6c2d9512d802e008c036912ca26352fc9c54a0180be19148aa49ff940227fa896c17503654486130826d006928062048a00a23f039c2154a0188262802884c5070a6a282a880c13703a53f3e7e785b0962b4404ad08139026e2c52880c9c712b6050c4ba50bba17616ca55dc40d08122aea87fc40722e543ce0f69576a1df15842e4860ea1db0d8c9764f658ba63d92875cc810b9a31ba873cc7b0b3e31fa86bd0d70bcd438e2fb93bea1c319e492d50d78bd2477c7f850d18e0e171285dd1d11e3542ce20490aaa15b1c1c3818d9ea153104c812508d82a2058401a435ba2060d6a703c71d1c0d4226182927c83130c440c443a58a920e92843c71110ad41ee27e956ea0f303f4aaf50778a7644026edc02f1bb5000e0f48002a0db14f49c250658eb21f2282fc5372c49415e35392d4884b0eb4212504d87b2565a825c0fb2aad41161a89532a08700e4ab9503583525512813c31b20bd406e2a4925c9f37155494e4f99833650527b9c0712511008601680209e6f1a84a6347ab83c21eaa312c10d0c491bf626286fc9cd340bca3e427b8d4209ea416c0671059376e00d94b2849b0db41264021803200826ebc7132971295e1ba8a569bab115c2da4c09a6ba242a594c10923e51e163c2939523ad1836084860c9053016c81344af87c63b92201c2df2ac90a7603381ed0f25003611a80ab0f961fdc3258545053a38d400684c3095d0a7611a80ab20ce1dcc021839f1b8e097c15b8f34801b08d405587cb0fee192c14e8f630f8a1f64189825104fe00347b9851d10523cd415d81050d9a100c083400d846a02ac3e587f70c9600343e1806b08a643846e38b29268d003611a80ab0f961fdc3258091012e00344918e351ee620fc3378675098617747ba829d1ec62cbe02c84590a3a127a594d001035239a474c804702361d8a414c64b269e419c3b98829000e0e7c59448298c964d3c3e587f710522ca615b8dc6874715241d14b1b86464812156c2ad1812133c26584c71bad0ab61568b1b09aa13446ed4b1b9f32135c6ea42ad855a3e6a588d37b1ed12be60b381551c152b2622b906c8cfb19f48c146b3865e1acc3684971840640da2d4c5a90dee18d23e7cfc3004919f63458b2f15922c6c33e860f0ace1a3c57c467d8d1e2b2458d8af90bae17244b88b110cfa2cbc2b38f37165119f62d885b30e4619f433887cf0406069c99d91b30b89403e38792f49d5308fcab84b3182f2170a574c6ab2719123e24785b495933f04598900f07be2ba41e78ac91d5217c49d29024a01f3f047728b309f471a9c9044f138ab61b12754cea90ea6460a594c67916513aa68c186791e262ca47548f3796062cba797c70f24b137ee2d98dfb0b613c863508fd09dcf06d478d4ebd8e2248ba754c68b23050ab61568fa29d4b1a941a493f685671d641594e379e4238dc16f8f369d3b39e464886b5192539e635786b1191d39de35184fd090614ba72fc09100ca03ec74e425f846a01a4171804301221f0c12f87810ede1d8c85d813504b939461dd81949c0f188c35a864e9c0b1804a584e038eb64b524f3d2d90e2216cc2fb8f1b23a618840928e5508b23fc482c91df112e0dcc4f3925a9bf74d2430c49f9822608ba4aec5c5024651921ebd08f231d036606c8a6107ae1dc452840d981b240ac53b40d987ae27e406c8a7f14a22574a2789f11501036606c94bd0ce629c24fcc3d714a204c44fc86791dcd27e61e887250e761d445449437150229fc54c939281b31a2c54483cf0cf22a1498b8679150a186c06c827f0e3a1ac432743d78d162a246fd8a7707ae54541c7836f0eaa19e44fc832d08924004700c2bb1bff0c9414a4dfb878a37ec5304dfd83fa10b26fdc3db1fee29c46f9c40708690f161e291b49be30e3c383873a8d83187497b42038b6616c402e849f0062116c22b85bf0b8a080c0d381950d8246ba4fcc68f0cf227e45424def882e0dcc9154a999bde2a646f986030b96527433d8df1156937e67d48a6e9bef15742778df588ca4c9a6f9c6791be21a3c5424df18d621b3c3029364953337bc53f868f153e19ec54c86b1160618149c64def8c06130c2e485d50ace527433c8b03153137b602284712a8e02a26f5c46d0b5d37a635a81409b6f17c43a74d99895a18c480c801d02d9362e99793230322397a6c2c0732959004e2a080129af3) (q (ReplayFast.packedGroup 6 0x5442076c01701d9034600b80d09d9b005c766525d802e5562910c01728f5486e00b9548a42b005c90a520f802e57228cec0172441441600b9104a32b005ca75516d802e486a1a7c017069d459e00b952ca25b005ca855107802e54ba87fc0172a45388e00b8e22a1f3005c9e44e2b802e38aa87bc01729a509a600b8268a1bf005c8ca50c1802e5212852c017293d40ee00b948c9fdb005ca1a4fd5802e526a7dfc01727a5239600b88e49f73005c81d4f0f802e459a470c01711c1236600b88d89e13005c9f64e55802e3f526fbc017265137d600b90f89b2b005c9544d8f802e4a0a574c01723392a9600b90f69287005c86f4939802e483a495c017220d243e00b916c920f005c7f640f7802e03da01ac017006923de15586ee91e319e44d548d5828604e44b448cd88de268a459c36d07b2497a44dcc2d180e167444d8c18915f3f0c5ba48ab985a2f646be8a8a914f13c42f743eda81a0fb244dc5651f3d223e389870490db1a9c05d82fc90d353ec368486387c226a2425c3d91fed1676609859d1841210e0a78837802e4b9a221c46f17990b0e0f981db044d035624085b080db1eac0f0903902e1018e02182e1046e029c86082c28047005c0b294a2802f22ac00b83df11564b3c00bc0630556005c06a886d004601b4431817280e71a1c251406d9156018c221807300da22aa06ac8ab106e0f4c036c0d500d920de03688ab106e035610e80d4906f018c036816900e70aac1ca406d80c60aac455807300d90376214869080db20dc00b802310da05b406e806311560d2405e806d109621a444d81370002029447b93e12072243c7df83c7283222ba036c06d10da210a036c063002e008c436816d00d920de00b802310da05b403188ab069201b441b48898626429241fc44d08e101be226883e80db22ac037806d08860c2a436c8ab044622ac1ee8d9500c60aac5748863915601ce039806f21a24032031c0631e1e018c2ae8d8f1caa17c4305464384ee0bfa038c5651605018e7e0806300e601b403884ef125619ec6fa893880e31a1c031c8630b66218c03188ab0eb601c40368023002e088c10e816d10da4b5415d86431e1216c49bf869090db22ac0118017111d20f634f920880c74f8443180631b2a363c436883c90c7218c6fb88ab0046005c444821d128605ba444d3e110c637dc6c78889114e23549ac85cb1199229e4318df7111201cc037806d055a23c4868838e9113540c45548639156018c48383dd078e0f4c97988a7111204f497590b910c622cc55280d49bef01bc03681b300e601c4037806d061620f415d88f10559365692e85b295d322ac0378215225906ee34f81ba9287088c45548e9836a43fa46fd0670ee61cca462c537095122de157923e9157018c4a188c511be22ac45b48c592861a3c33d88ab127122de33c867b11d122ae4a188ab00e601bc72a938b0be22ba2455c8c500e201bc72a85f1205e10149af84091156365445b494989e2474a4a1c2a7252a4a2c34689491f7224ac6fb8942a52b1a3c9454df780e601b43568df70d9d4a2e153936327c13ee615386870d0a4f8278bc4071e2e3ee2944c0bb09ed49f60648078a2fb45f4825525d82c60352421cf09054e210a92cc5f70b8122164428e989f7f01bc036830a91a305a42da48cd9f7e229a464c6a125a9231646688c500e601bc72a938b0be2232434788d091932ba49b288c895d301cc0388ae927812336466868d1189484602e9210a483058c2d9510f8536443a91bc0f5085d409e81386ce9b571c3c6d59220a3eb39d489287c0a3cf026c95c4e25a3ce38cc0828e24a3cf03f407f8f329c27024404b8e12a3b30394921842aa37b11bc28944758b4e012423a519b9ef61b3479a518783ee08b22b8c53b0d9a15c28b8c113087e0d72751cea32ba6191a89fc5910ddd24269d694010bcd0b5648482d507693a060f683991d02062279dc09d1e7544c60fe83f52b8d429607d8f6ca0d3037c079859aa04f141434a4eb7a2623faa540c5cf0b962a020e2c1c51cb318042f449219572200e48a8ab48f6714ec40147699cb20002154c427207624ca11dc5f90bd5031e73380c7299a0aa48ef8eb700de0dfc816839507224b641b889211e6642648f382971c663c7477d8041039e08ec0348769089623923b4c11d01261d943b487b30f3a466c0a28f57032e08040ca4921872a09ac816839106e20aa48138f57040206540cb8707072a399c06394cd23be3adc08e837f1a962484aae8e331e3a01040e780fd05be461a813c39106e20e548168e67018e533415491df1d6e04741bf81e9261e24847198041039e000c78e913f01e206540cb814506b31e5c3d781b885530aa41ca826b12410aa61ca826b1cce3a5ca6690691e66479c14b8f1d1df60aa481391bd1ead0aa61548358a0d3399c71980411d2e031ca66837f065a47d411f8909227e405c77d80e101e23d5c1cc91d91d6e073c8348197214a08a43ad8448a0d3046c8b89068a3b3031c8ec8390a3eb38cc73380c7299a0dfc78e91f5039e3adc9f3812d072142960cb90a506b147d616f80fd1cce010474b811b014e1e0c3cd814503363dd2490c0c700ae0baa3ccc47b296d05367ff9156818f0e54158839106e20e540e694cd1cce0dfc6e280650076053474b8359023605143cb879d0ef201dc03e8921018e) (ReplayFast.packedGroup 6 0x4864398427b86a602fc13d522dab765654916815102c248521f8c3f1262209dc9ad838f02be555aab7c6350dee16b29d9c1c32a3d1b0e04e809905f90fc613b86a707260fc438493b287e309dc98883930d861c241f85567a072279c2d851df8d42027404c95b905f5453e2fb914f1fee477a8a7cf1b23a617dca0091df0b82453c91f53f7865a4fda221c46b0885475e90a91d6aab30f64aac484b84e6212a2f9c5f30ddd557e23285b4aab31c4c350930f116609ac1a6925f0e0a057c17f8353017d555e24190a4aaab52d42f443eb857a0faa0c3c1872911189e3139086aa9347ec4335547897a5192aa2d595245a550e0b3815524290d4e35080e106a642b417c553d860e544aa9dcc891f52320a607cc651866493c60755358e0e51f2a99c6bf1ef554b6383947d096642929f0c72727c130e62b38c3893df0d34350952c92a33edc15d48d591aa25444f7552f92aa250a81dc273207554b617c82ff1f6e54d2896c0f522593bc607d8ef090870db44214eb78c4e3ada973d24325cd0eae38383aaa27f1d5c89f4571820a15c2201c0fb080540ee81d88d0aa4f1614a315171863645c2a84c7552b15376e0188dda9c27024c709429987960a62065c069019505fe058817ea2cf4b648b353a980724ea24b8c72312e1033e2ac80cea9570daca5547b386121eca896c0e92259441e92191069de30114778481983d620624fac46913e920c62668830908f00fc42348a3833e228a004c3110011486e881921aa9430404abf4f6d86263db2a4ec1152b692a0604b9508917f067c45f4997932e5272134c26928f5265ea508a810baa2a522e9c9970ba6173c4ca4997932e176c5e6503bab8240ea4f1c6a11d790a46148833d0575217e35380b310bd25e64bc89e2a86f48fc921816b06da50daa7ac7270e1253d4852552385fe536417e551190da4a24a6cc33d05b14d561c494d882ef562428080f302ee4d52a85c05d094522a64548284936711b423589b2aa074b945a854b9a97216c25d1c46d08d62e8a63ec7130b6618840ab928a96ef02dc0304187830e234254eca9d16d92a9e5538c7d16ee4c345de54fb8b9e176c4e251d981ce4762a7ac4bd0ccd53ce96c928aa9d70dac39483c105260ee4389819124ee2392a73d4f105755386138805d0729536699f86baa9a74bd44728394a98f12f4a3e46bb86de4bd435d90a494731abc51c86d098d70f648528c6aa97311f4a5bd2f50b650a363ae9208849f0a3412754b3a572009225ac62d096a11ecaba54b18b962a9a635d0ff005e20da54ecc6b153a4c345d952b58c5a118a421c3d91086533292ec2712569093e166824e945f1a9c2988529017202cc27d90df24b9266e51785cb142d04ce09980f693032604206899a9d233a440ce8dbea95b11f42d854a3860a4db20dfc1bf0069527e38d871916f5526e0e385eca91b009c2f55451975a2d9c62f8a9722962f925b9cb730b962da29aec1c928a12e565ca935ca3bf17a42f391df280217020fed13103fa05dc1c8521d8d3a1c3c90e5469a8f609c41319468a90b17c42f3547d86e25192a3dc38f072a05948525469804642941c85441840a08042e04dfd86da3fdca208dfd202151061b68ff7240a0fea882c36f22094dfe9bf82f8a86f4c849f6543582120beaa0ec5f1262d5056ac485b29b57189c39386210b6212146d5476d84e61db2a06c48506de4bd29f6c71125154fa684685b2a7c316cc98e84bd12b94f6e078841b28d12f069868bc0a7a70f64389836d1fee5334138814f25154f2610f90dea78351d40b753bf89e244ea9d2c2732af14e5e1b98bb0a72b1a947e845d9a3a650049834275ab3e31642ec89c484cb09d413280348c871a94321538d81c203d42cc538b804647929c2c72b29b14dfea1082fa9d6f18a475b537b8b1215dc07b5369a37214aa9b1c0e301e608b29afd019290d4d764e485cb137d4d6623e90c0a5ff105c97f53558bd2154cac453498b6216cc7e68896a67b188401a458f809e16d2211c57b0b1e03da210c421084603da1d5c3ab0b8d236631088d8a5eb05ac97a53298b6616c4240908c931314a44c4852ca63b188424f85b0a62f13c42f34663879a198a983c5f726454bd60ab8034a5e7105c1e3850ea5db107c07b4a89a88e2a22973c3d3299a0db4806827125721c4c42b928b196a055c0a792dd86da40341e9827120225334968c12502dd466e8cd8f74a57f11942b29324a2db437c8b652b986da0f4c92f52b19f822d6c8128ba0a2e73f045ec8ba11be62d6a81fc1f7207e08a27f8c5c11fe212f492d5025882640942f8940d22e54aae1a4953512312e363578c2a96831abc4344b35966a2d0459a841317194aa696182d6a54f428c5d047c98f920092952c3dd23fd4a7e61093e918290d2e1a580f69fbb03847ee529d81c603cc1134f5f874e0aea718c2af05ed38be94e8e310a0e14147174e319ebe142c718529d9c663dc42848f60a533532caa1529582d247924a8c8d512a144166bc83929e770d548824017802e3cea8f3c01723cd36ae00b8daaa2eb005c8ba4829802e20a2890c0172241423600b908c8553005c1544af9802e2be22f9c0170be51b0e00b86c28817005c2054e0b802e382a945c017288132d600b8cb49b17005c6c54663802e198a83ec01720f9002e00b800aa4f7005c93d5283802e))) (q (ReplayFast.packedGroup 6 0x1d206ed2c9190d033e0678db125b203741e984bd1b760e541c8837111c936ee06e80cf07a6291e389835507163fe21aac65f0575033e06e807507a647cc96c80cf072a0e4484c83710d3a14ac22e88e4819f01d406780dd25b20d5492d83430692291c6dd827304e245242959069105536ee92d83d3071e393434e936886ab037425f834306aa03dc97380dd097a378a06ec07503764b64704807501ba1c1c1b8946524ba31ac6dd8e4d87a656e43484e0980ea0f4c70482711c9a0e4485292e720f53936393871307164a2c0a7895c9c131c9c1e9945b07293786294852b0d4e4102067c07507a64b64ad1407587a6033ca8a836b0e5601d43aa83e1206e37767f1887e80eb033c03a93a50d224e94a8a825129d63f044a392df125d36be74b8f5707323bea067c3d3259e36bc1a18355019e37846ee82ab25b20f4c1ca838f0e0e0dbc704815f21fe12ec10680f69c13464400f8dffa97e1304af485c29bc337740678daf06860cb403a83d305560a841c787070b7e17c46f089031bfe488c5a84dff8e6a306436a8c2c9bc30f4c1c787070b7e3c4c2c98e7100193776067807507a64b64ad08690819f36bc03a83d31bba4b6425e8de106864b9c39383490b261c4c155866f0542033c1ca838f09364ac4a7a815f2ac226f47e094012bc63ecc7cf8f2d1f5a1a4cae44de38c02435a6f0d2f5210e0dc41b794d29bbb01d46ee92e70b260f4c337849b1d35377696c83d325ea421c393924128f936be03a8daf1b6336c484e86909b6336c46ddc2730d2136c696c83d3071e0aec383836f0d2237fc6de83e902be31ac923845728b536be96c8daf00ea164c1e992e71b620e541c8909d04e2126c95890a5097a2c426d8d2d90b261c4c6dd805b07164a2c0a78db09b774b9c1e982bb0cde197c24d82ad256136be03a83d3248236bc84e90050d220e5413892d905360e4492094f52b761b126d7d24100ea0f4c6d7836f07160aec6dd8dbdab760a526ddc0751b5e05ac96c90a50e0e055c92095469b5f055c0b592d908524fb434840758d160d5c03a478b8e4e382c333469da9c236120fec50921f501d61e9807503fa54541b5818f1b0507f63ac83d300ea490422481f70f1610bc8508329226a1bbc34e849b07a601d43c58759089242840fe8dba9b5336a46d74dbba26a4ac4a0182ac8f171d642249243279253340af90590f1612ec635478b8bfe1702063d5b1018e1e2c950830526ee43526dad0430ef61f7419c90791dd920c601f883080eb1d641e9844900ea5454a8b866506d6105c8e88d831fca547c8d74d838e5621fa03ac75907a611240fb95bb00ea10ba46cd05929da065203ac3d31fee09cc1e98ff704a21d6422481f7299a45641b683e7045203e480291352b76250c365843125ce4ae414d8263220e4b7436490110b62236423291b300ea39c431d929e80eb01d44e78e0913524cc44d649cf9b06378c6f08ddd0a0e43ea03acf111e920c1419c87d90fae1ddc84b8db5139e01d48cf49cf939e393203ac0751eea0e7c7b54db59b0642246da4db99b7a36e426a84d71e8536e66dd84d11b7136f6a748dbc9f0f3e4c2698f829e9f1c9c0b793c10246194c2e34db18e4e40244ae4d8188ae400a6bfcd8109a236c46dc82df1afd36ce6d98f4f0992134c7c34db39f0237242668f7c9b0336ec6c082df1b6551b6a3695eb953e17444b155e981e64562af3c0310941454e8a995deab6b56d455b4f4da3ee126a7a4cdbd1e9a13347a4489b8b26226a60ccc2d180e159460c55e1907a127a7a8d34f050a0c147a8506f935e268c2b289a69e9f372c2628dcc9c8f41bc1f449cf89ae133472349b99ce23d3a4dac9b9139e158c4da558dabc2369a92ad58d04c619d46ff47df8fbe15ba883c2d305ae038407880f5220d3a6e58892b09207495448149b98ac2159c4dc4e099f3a579c0ce8e951c12222474d55e79c6a3dac4448f7a9f3b3bf40ce8e84975b3e745d655e59f8226c2785c49b142136b63aa86791c0136a66d48dad09aa3c2a6d4c4d709a236a2af1cfb518a231bc5678c809e9f3dac7a78dc6864f0c9c8d255e19dee133477d55dfa0020e528a3c05d09411b8e3718fd7228d53a6a748f4c9e2b0e3c1b78e0086270d5c3658431062536be6d78f0d09a63c52aeecec31c320b847754f119b5e3c442668f14a1ab040419c90d500ed57266368469189d190e3528642ab8f00c400f816eab8346441ca55bb81c203c411455b98d46120c92351f38a9647caadaca9f26662ac2321c39502be3fdc38983f10c860be405f80e11b3d56c601d8039000138067008448a6eb1c4c0b7837120321c2a6d0d03f08912c4658893751b423712ad3cf771ee21a4c78e55a38b6216cc24081570d771aec41b4e719ce237142658dc29ce3133c73855a1a13a50342d8559f8926164aacbc23504be33baabbc70908c54bd6384862d0c5e4bd41c84badaaee3d8a54bcbad057e2a5aac5c2bf153d3ad62b08c5086273dec6e38f351dfa38d418981011d6a467a9bad375098a3702850c0f5214155fe08a85989fc70e3c1c8805b1fc554ce74e9532aaef371c2648f6aa46f48dc2cd540d8c8a50341c7557588da16a2949c72b031e4a4a90ad2151faa46baab9c5d92072279e2d985b11e36076c4f35557aaaa11642f65221a4ee382c9105219a51221b418b8d9e86a7) (q (ReplayFast.packedGroup 6 0x1c1ca2d43bf922a31c2173c99b05ce2a6455142e785ce30ec91a8c3084ef09dc1db82e7296247b21dbca33142d09de61f85cb1869034623d869c804701d434683d300ea008ca8b839507224b64138952c8047008c10e807501a209dc1c583d3004608943ad83b729563f8c0148437083e10741df80f6876f008c13b826304e609ac03a83b7013e380c35484870afe378221bc449052e0eca068c023043a09dc13192d9076e09ac96e80d0877f1d6c2c640d1804609dc13192d900ea0f4c1df875b089209ac80b868f0cf6089485080d1080a410425b85f1086e339422444b780ea0f4c13b826325b20edc1c58fe3269a48c4011443791ba24821dfc2ab04ed0edea5c807484ef008c3ad80750e264034383870906de4b64a5c821d2782021413b957900ea0f4c33d8f1484ef008c96c8343201a1c1cabc822500ea257425b821101ed008e1e9802307220efca8b92d904e209da011c1c500ea0efc131827100460edc360841d0cf6107c395868f04e605a41c582510e262a84318802d096645146c585f1155e15747df843711ae28f474e9110886f09cc21b82730de2181c48746f184a21bc2557c2b109dd2a861df802307161c4c99b48d38e3a24d2360c0230e560efc1c583d305360ed21dbc023077e0e2c1e9872b076e377221bc6070d810ede01183bf04c60edc20f8436876f0f4c1df838b0e56098c1db81f5086f234c06d82288047008c0e2c68d00e9008e1df92d904c607140118075096605a40a98a8d07a61a3ca328715086e225c2f8953311c639e43a44437838a05a454684368d83316c6208c770d8231ea546c67b00e91a767df90410a5507161df826b038a1a7496e4a3d93ae31a42e68c7a91c743ac4ed44378e6a0a9c21b48c988de31ba34ec3bf25b2098c46941c5877e09c413192d911920f4c6d088d302de01d4135827307163f8c42e957b0be207146de80310eaa04c412887130562238c31894cf0d7e51d438a85b70d3a11942778fbf27a20caa34ec69d147a199431d936518e128f631d8b9491c70efc138826325b2234c0b7957b024a17b401893f891bb3a7471b48d7972a498c21b48d387a601d40ab94ad29a5232615583be8d3b1cd42d7863b18c50efe03a83d3071e545496c83bf010a54b21dfc07507a60e3ca8a92d906de0e541df82bb0cf61a746de43bf87a6545403a8395071e4b641df869d82ca54b2332cab919262f249868b8a877f0f4c1c783432a2a4b641ca900520b23654a8d42839f823a7213bd52d00e906ee745808d009e0e5203ac3d300e9031e6cf82f680eb01d415895df00eb01d410e82770d020f4c03a80c72a2e09dc0a9951504a21caca90836b0cca1c4c8c683bf005600b406d80e90cea43d40dd8595055a0a0a1dfc2770d16031c39582770eb20efc2028075018e3b141e99521137a19941b5872b0e26463413b951728d219d48e0889722f217c41568de70e9a1c74613428391a6237446b8ea111c509de0638a3d018e01d41e995211d8a0dac33295150e2609dc967872b231a036c074859b005a09444de828308533fec156428391d61bc446e4277818e19941b5807507a6545c0a992cf151d09a661189151851031e03a821d00ea0f4c063842904d209dc141935b262251fc1c7947b08ae1c1ca3244298eb22322134d2d9018e01d482680c700ea0f4ca34826b24be0d2401980310e0e2a32063d2d900ea0f4c0638269042a09cc214909d2b721c1ca3e81db28050c4e01887272a8d031e0638075004a1a2c1e98075018e085496c871325620c4c1c8870706e247dc4de94650d3a45e4508490f9bce31da189c3d300ea08543898169137a06ec8bc8f0a818f01d4012807507a6031c1c8816502d2054c1c7831325b21c4c54787550e4611248c682090432078491b893b121e4d0c29586a8951f1c4c9458690818f01d410a83710e0e4b6403a83d328d24b3c0634a8d9b5a0aeca32865f0d21291e5d38b5f188a4c34547431385560c4a2fdc5fb155d23965b88bb718e64be455045fb8bf62dfa189c357062521fe235846d15190c4e1e98075071e4b64a3f947b072a054c96783128dc711ac2368c2e8bf72f0464443138e0e031e726946480eb031ca8a872b07a60dac03a887f04465454128872b06d63b9438981911fc616c48d78ff308ca49ec31f8db0818f0f4c03a8de304461d6c10888d9044a239496c84490e2636ec139826b04e2031c1c88a470dc60c4c86f85fb1bf64b72189c07507a61d6c2248ee521424ac418991b313710c4e03a83d3044616c40b793750062400c58840c787a601d46f18dbb04e209ac3ad82250e26239438294210446084446c92d908921b2c77284310e0e0db41c590a524aa1714aae842f256216cc22b83290dc60c2c6d4831328da031c6bf48e59b0601d41e992d90446084446c8e0907221c1c1b885c507a63b9413988e51c9b12f43484e0980ea378c6c183d30446084446c8ee504e61a44523c727148d378e1558d8380ea0f4c6c18dbb871e1c1c1ca875b1e2a4164523ca470b89360e1a183d3072a0e3c03a822525b21c1c82c82110b8a03dc25f84bb019f52fca8d407587a64b3c067836b0cca545ca8a807507a636ec3ac883d1fca360a6ddcdbb019e4e943484dbb8cea033c03a8a3d2a2a0944a758099013e036c074859b0a5611946d8cfc10c7624ba067c0cf0376) (ReplayFast.packedGroup 6 0x3b846e9803d00fa1dd43b7825d234a08dc7838fb71e5109de0428023084e0314135952b1f82497c1b7815f04f64e2433d814f893617f48b940cf8e761f6c63140c5829e1a2c340814f019e1c4c3828023010a057c920814f121e1a348b9849b018a109c7e083ed27121cec71c86e30e761c4c1c78ed906be1c1c95482771e460b849998ab6921f19d40a7c0cf029e3b944874637a5be18ec31b826908da1874632490f8046107a0a7c14f019e19ec46dd07b11b317dc86b414f810a008c213815f018a053c3428273071e0dbc7e082d7271219bc35f8e9d1c823ca477082e1207a2ad20a7c0cf1dca053a35dcbc3191a2fd4a388c86829f008c0a783ed96763f041f6414f810a033c9208023029e107c35d868f0dc709442e5d2df0c762784607441f9f823a749c4903d10050f4e9c485cf01b9053e0429241004619e433d8fc1271245cc39d88db072a0e3c098835f2ade09da06ecb8f0812103459b40cf810a057c06e868f019e053c13188d6829f0e541c7814f06de107a0afc2712565033e06e8685019e008c213849b02be0944a67868b0cf2164c35f840707a617ec4729451148e2b3c2b289031f290f4e1e992df04d10f4e31b92630c3e31e460790ef1895057e06e8685019e126c0118427010a1c4c1ca838f02be0d7c38380c525521a2c2c986790d7e101c06c83d30bf623942b38edd1f2638f479282e115310f4e2c983d30b961b8c8f68c0f153a4b1c8e78bae81b31afc48180d91dc23ca41708e408dc70f4c2e485cb954e1b8c2e58e39264e3e04998850718950f4e76f8e3f1e4e0f4c7c14407966a2cec2038b3c8b9744cc37193271875037606e85cb04e6008c7e0938907da094434692630cf6200e7e08e9d17ee4f2c5c243ed97862e04645836907d903762e5827104c6021446b80dc8d533e0c3548f2681bb008c06785cb04a209cc8b98fc12712200c46c80dd1915236639d92631c9e323a401c6750046172c1399173019e09c41318427010a3f049c4866505ae200c46bc8d70722053c20f48d786e2107a401c49b0b263ed47c08f250d53572439d87db152d17f62c995e31f263e0439d93ae8b97172c34683950b96410401184271f824e24332838f06de0b5c33d8e9d0d7e3b847948e4105c2200a2e5c38f06de0d7c042839502be053c01180cf084e1aa434091730b964e2416b8277083e126c06287db1db238e47c185fd1e451f6e234846d18911cee235846d186d1aa61c7836f010a0e540af814f019e3f0435446c191060afc46146a980464e2421391730cca0b5c20f8593018a3ed476e8f931c7a3c942fec2e1132d172ea8187348b1b4c3464543ed97864b1c55842778d822a7a072cfb51831033e920808580460394042836d1fee533413892d1278a1632042c0cf0d1e008c13b925f06be02140668fc11326261c38f874d0be20fb2042c0cf01ca1a3c13b826b2b82021401184271f824e2446b869c84ef033c346802301ca033c13b82710bfa03342e5885d1f82276c48a89d68bfb039413b82710046109c06785cb10ba17f4158869d9d223d622fed389054e2cf213bc0cf01ca57040429105072a008c13b885d12aa3f6c3ed45cb9fc64b64a9640e5819e172c13180e48b970e3c1b780cf01cb008c07294b8819f033c0dd80810bfa033c0dd808101b60ac41c793210e0e172c2d845fd856257022c6c36d299a4b4449940cf819e0db492f802312aa37f21a5cfc117b210345ad40cf819e008c072c0e501b6089a067c6a90d3a033c92f826b261e1c1c1b895c711ae546c2fe94650aae52fc148834b06a9033e35480cf07221c1c2c686538ea61cea2c6c023019e0e441af88d706161632067c69d2b8e194c139838f0d021c1c3378277019e2572329c69d2b8e1aa48a38ee500461a74ae3865311ae42fc38988d891bb3e3c79386931f2d2366a8d8feb0b82215c8dc46c198da4b1c5da4653804645cc34e95c7055a4a7443d802312aa1c4c3488fdb0ca6197436082712781235e0fa88d8880f187431a924f08da2e8c5ae840717b5226e9c48e9d1eb51aee3a98df08d3b16cc0ab85b10d76503434e46f19f26373c2668f888d77120435d46c1a2e60aec348865f16211aa6011822a8d3b277cac4438b8e0e531a13bcd7900463f8c8ac8707071651f406f827687a70b8443f427781e20f4c1aa82768b97519c852458d9f8203344b18993258e276225bcf871b9d1156391895c88772cd47ac44379f82226a1e9c0f101be0d721dfc63b16750ede6e784c91f1109de1ae87da81a34b7c9318c8e8047008c11180d0838b1abc64540d180460f841e98075038a4b9c346884b1166497492194b310863fdca6693db01a2490412882771d3a0b9c21b8c770ec23122173cc9325be3232068c4fd08f603440bd841908a909de1e9802324820714a5988b310964b9c1f087170e5e0db47fb9011036a53340988251086209dc20282e7086e0efa173c1d3076d09de01181c51166212c1b683d31fee40440da94cd02620944a59924108620fec15e8277086e0b9c0e992af1485107e83d92d90069071601181c52af20a6c33041c5838a09ac20f41c58046497496c8c6b151a071403a8687042a41ec920868f083e09447e086651d3a1b3c21b843b1786321c3fa8c8a886f4b7c31d8e8d24c611bc632441f8046497496c8c6b00ea12cc1e98395201a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x23441098313072a11b48bc852908ba3df46d9829f0c960a94781439598da1ad463443139f0a3ca423683f0830f021406c815f004603043468fc102b61a0434591730cea109c389831308ae126ca44917905620dbc0c38c870d6a322a1b7cf8d1f2a13346e943139f822344109873b05b34c9c14fd331191d057e33a836e82b7008c345827a81b3056c042803301820c4c3c6815f0046109c06c847b09060e54060815b010a03640af847b07da115c232863b04a20b6206cc29f02b603040af80231f82109c06c84c30d1e12cc74e8f8d0a0613f487d8f9087e331b4ac58bb481b302140ad803301820c4c3c6815f0046109c1f6868501b20e562fd88e507e2159c36786af17e254ec5be40d9853e008c2138f53053e03040ad808500660c4c0af83ed11a21e3420f80d904a218da06cc023084e0214189839503c2036220fc8d10046109c2368f5b080f319c951429f82be008c7e093890d0a101c232829e880f008c0428fc127121a3c59a86851676057c46880dd08da0a7a189c26b2a210a7e59d93271679057e25e80850182007c018802d0f160c4c14d947e82b7056c259808502b603040af84bd07da0a7c987826b006637c439f94972a450a7e042815b02be115c25e803305ae008c213808501820fb434288d1080e164c14f82510562172c1f885fb11ca51442e484b6853f109c4688593072a0e3ca3f835f083e0a7c2fd88e50ace3e4c2e49450883f109ca4b80d8853f0a7c7c28f811f063dfc79189b50bae1a4c2e88c56853f11b45d1846b10fe4b1c619415b80463f04060842702b61a3c33d889a82b70304042815b07da1a147a680850182056c1f686850b260a7c01188d12aee0e3c12882b1055a2cd421d43ed80463f0421393890d223a7481d876d137a3e5a0adc6790c5a056c337849b07da0a6ca44429f883e1a3c2c980c1083e19e4342808508b223442788023084e118414f84551b650a7e2138903053e0fc48278f8508de3012230c08500462cd4156845585620b6221dc63707e1107e22c8461018210ec011867b083d10ee0118fc12712109c2c9815b1d3a3e347ca8f85098a30621f6c01f006200b43c542d9872a51fc22a415b8b26008c8b987270cce0a9415640c1804602140ad815f01820b9ca34845705b21a7c96a86df0a510306042802301820efea3482e7ab7e43a2060c08502b6057c22b88d105ce1a2c01995711726008c2598fc1271200ccab88457003e1564213868122e6033c7bf8f23097a1edc364917b01820c747c08e391e72141c16f8a9286df09ac826868d13dd0b9e0ad82d9897a1afa0afc09f08ba51a20adc15f05b2056a109cbc317021634558415b87da008c2138213010a057c0e6875d20ae4b547e08fc70d7e476c9c4836f05ce149c2908665077e065c0ad947f25a651a42f384b50be245cc15893fb0ace3c9479e8e3d1b9a0b7c6d143bf810a008c874831328d10b9e04282e724c2056c38492d308c651a2173c085004643a495a94688427084c0af42d98d3e1b6c96a4213810a027c27e946882bf057c34583ed02bd06ee07080e30d8d057e0af87130961057e04281bb02be0b643b692612042413401187090e0e51fc128815b05560ac42df92d9042617c42ad94690182166423184650936130c33d82e7255a40bc31d86ba85cf109c4e783bf1c5256c47c4881f1f1d06ee04281bb004647dc346868109360b9c8b9436f863a0d720ddc1bb0cf61afa0ddc023010a47dc4de859306de10ec8ed81ba8877008c213827b0de10b6616c868b07db19e435f42d9810a0b64a3f809f28d211642aa8023087644d434683ec85b31c4c41c8085013e51a4a9a870b071e116401182d90e4e1afc36e843b955e45cc21bc2b105590b6622c82d887db4e3433d86c685cf0b9c36e859286df109c21d42e7a2a60ab2062d5af2b5a4eba042c08523a60dba042c2e7018a490c04284fd10850b9e0629243010a210c1f684b3010a0dbc1f6868f018a3fdc128815f1096022c9218843006200cc1b6871325161a348e98e2b09de3f0474e855d0d9e0b9a1f6c36f07da03149218085108611748e943ed810a0fb434580c51096407c24d8ff704a21c4c33a82b122f20ab47e085cb18410fb61b78ee507d90fc660d8c1f16a63ea45e843ed818a0214425924327a61a421b7c0c5010a008c4598fdd1bf90b663919060853f30346088bcd1f522d3a148c40d17e9031e24d8436818b021406280c702be09ac1f886a50bfa497c1b7870729b2190a063c085018a497c1b7815f11ae0214062826b018e497c1b7930f02be37c439f85fd05b2038407880f50f52283212ecdd31f0a134c7ca40c7810a031413580c720ae057cadb907b18d5053e3578c6e818f053c06280852ab2031413582db0046109c042819706fe031c261808b1f824e2433d83ec818f03149878131010a09aca958023084e126c8b982771f82033c348925f06de1c1c987826b02be065c389837f0c92031c12e8ed8818f0a4437180c6852306bc148425d85b60cf4a7e82d91c723c8c021823704ba1ee43b790670eea3d2c8cf8f03053e3722371ce750f7e0d546d945fdaa1a0be20a7c0c5010a497c1b7815f11ae053a13dcfc1271109de59d80dd07a637aa0a7c085018a09aca95925f06de0b6c011842702be065c1bf8fc104f64e240a784c3011609dc1f6ce9d0d7e) (ReplayFast.packedGroup 6 0x2d2c5cb826b14fa0fac5c9426ba7122d2c9708b96838b572c5a240c78d1a26f2060c1c5018209ac030834d0d420bfc0f0923e81830714135923f00c21a841a682ff00aa0304063888f017e1edc89f41c5810a22dc0e2802506da008ca2e420381aa52da0e2c023010a0f641b680610d1a1a0415780c7111e07144aa89790b6245dc16941c5911e48fc1b695c7220a0c3c28091d2818f021401183d90455030633a806180c202141ed80231f8203045fd8b8b1d3a4f2a060c023018202141ed80611f824e240634165926651041fe40c180463f0404283db00c23a74060836d02ca1014189840d07f62e140c3c2bd02810596042802307b60184063c915100503060118fc1010a0f6c5fc806117ee188c5a5871f0d5e0db43a5840507f60af423340618cde008c04283db018e3f0474e80c12712018481e8c9080c3031c0118fc1010a0f6c74e80c1084e4e2435f8061030e09ac77082db09860dfc0b282b505460ae47a08f071ba60ccc01e832700f505961ed802306fe2fe45fa942f056a0ae47a08ebf1ba5030606380231f8202141ed8e9d0182071415e8165192650bc6464165804602141ed80c70182071415e836d1f823a740b2820306963f047d4942f17110d2ea178c8e8407322c7438b80838b09ac91f836d004625e420080e1067a41fc17b81df0f5105967e08bf917622fda060cfc11d3a03046488bfb1f4a2e2a060c0c11f823a747e08165038a270c6fc41c597f211fc53e41879f824e240c38165122a2ae45fd8b8b17923c5c931416597ee32445c288451569056e5c0931b17e903067e080c117024f2c5fa40c78cf6018604283db00c21a42058c5b30935018604282b90162031c135808500c20f6415a928927c2126a063c061018e02c404283d900460ad415782a302b648fc1c991f70e0e109c389849b25520dc4384870725a605946c2866729be06542e24165a5a64844a65820b043654a407b832b0cb217120adc713071205a40b28153228e00b49454061804602141ed806104d6056c91f9173084e02c416d88d10c920dfc15a82a325123f040e2415b8162008c04280611f8209ac16d88d10c920f6c1bf82b505464a240ad842722e607169c480cf1b923b647818f39234a08d418288a882b7021405883890e26490c65a885680c302c40e292d300463f04468808507b20f6c38982b5055e0a8c91f8393084e45cc9c48707255201842ae834b04060e3c852864902b63b7c79f8f051e4e196422e88dd10490e3e5bb86a880c348fc1c98fc1271245cc21392d300c236ca12ec1172386377c1ae41c5816202140a9816507121c4ca79418795620e3c0e24061830e1964a7a8061016e109c12e9389019e12dc7c084d71b9109766dc842704ba0f4c39a425d896e0974a7d85d328da1b347dd41879f82061a1c7cbf5081a2e02189cbf9081a2e22187c0f501b20c3a101d5eb0ba231bc7dd8bea838b32346be8bf48183071464640b1810a0abc063802307b60f6406085b3247e45cc21380b10406126c0ad86591f82033c7368f831b923e140cf838a840748fc46d40c1810a0abc15a80c707b20f6c011838904060c4c9f08c7d013a41fc0604313804602141ed83d9018e0ad415783890626080a1c5c9d90d5e276a189c16b2642490c9f6420387121c4c101842722e602c41898ff902b5080e88283890e26453c7e082130626080c2c3838b1f861a9c30882ff00aa3d3a1c5c2c314750d2e4ec89d52662275423689c684270d2c21a8bd884073fe415640c7810a0f6c3488085057202141ed80230eba0f6438982b5055e0a8c0638fc30eba1c4c324820307161f3c91f910506da1d743e783132b8e26f47e08a3b25a201541c7821324e6385cada8a8a84270fec71f8f051e7e3b7c169825f046a084c7a8438f880a0d2c1fd82d301c203d42cd8428871726f43ae842722e608ac0e692d51f824e247828f3f1dbe373c9d48e3f0a4a149c25b4203a86e1d7482b80c126aa0e4c389838902ae05ac060928a818f02141ed83d90b26080c4de849b018e1cd4af180cf1f3d080e042872704050dbe4d288cd13510c4eae3914684ef014c046415f8b5e0fc20adc15f02b60eda0afcf7d1b92133c7c140c19f82039c07480c082b713542638dca816327fc06e80b104ed03369f7852e816304e40664085810a02c40ad815f0e263634126415f82b61a34058871302b61c1401180b11dca057c1399173010a3f049c491f7084e126c0678f5282bf0214058838f0e0e057a0adc15b010a02c4011836d28ba53320adc0b11dca056c35f80231f820a7e213889a842703d4ab58a2c830f0d2c45540c18d8a03020adc0850e26056c921836d1fee533413881532515056e042815b0722054c1c782710cde497c39380b11dca008c33d8a8f28b619647e080c082bf4b648e985f728d211742df415b8162021410b802301623b94337867b22e602148fb838b28d23f044a38913266624ba058c0b106da021492f802481b303d49f240b1810a008c05883be8183027421389471106230c4a6938924d102c606c80c10046109c04287130d1a1a2c33a868122e6056c0af8fc1030e1a7c14f846508b2115c10991790a5a02c4189836f29164c9c55a8c8f261a2e12189c2b128fe0e6a14fc0d9030e1a7c042803302be008c060868d05ae3f040ad86810d1645cc33a84270e26)) (q (ReplayFast.packedGroup 6 0x244c42d466391ba239c1f08663184a244c81449218cf252fa46ec685183e24845ac840d17ae01d457d8a8912422d6420688dc924310144908b9f079e24c414c878d1cde08aa498c37307a248aa490c40920562f5a489c5f10e4633e42df490fa97a4c245eb48fb8e4616c42d984851bfe2572472d419222e157c60848dd880a54245eb43cb87964c22287c3cf0a1d0efe00c83be84f32b4456f426784f2099c01a48dba1ee065246bcc270d6a30aa468c305259517f68cb85fc919b026404f852c91133bcc6df8f551c5a22247ad48c9847e008c13e48b78e061002356c6ad10d122ce9ec85ec9137096444d48ab84b24682454c75b225d226e0118acc911f258c15f899291070af4a1f45b78b6e3fca402c87f100a374243fc5350a0a436a1bec3f506f9215e0cf919e909719bca5f48458f461fb42a189f71001210e5af840d17b920fea3981bb12621b1a41dc97f081a266241cc01b2bcd20de0f181f32a7d20c61a4826f251120aead28962903f20ac33348138ab64452401c02f003609f22c7c08d0736163a360c6c1128d1f6e90f90c705f50a5e14b82fa8fab47c44ed47c981721da23dfd43526fd12ceabe84b321191e6689082f68db71cac36d4791857a4aba0bbc1770aca30023c6c7250ca51dbe74e86bf1cfd1db69bd852c8def1c4437b918284cb115c1324769a6f6518a39dc6af27e21b4447d832d0d4e172a231c1c30802118c2f6472d9496050c636471b98d2050c5244705953e050c4f5418ba662062c34a46f794ae45d2066c0cd0b251bc6000876905c63972371c9eb026e258a36fd3c715f91b6e1bb936e8d93064c0fc923885330dcc20b82988d774d944c744ad895a4cfa354c465027515ce24785728ccb059c90885b4891f059c247466188da2bfa328c0d5242e4302321c567160503ae02b80ea81cb03946408eb5185918ee998863b264e19f412c8ab2827704ec9938ab482774e0409d4637852620ea317c05b04f918b60c7885c8c230dd440945fd86e648822fdc6e50a59174e67a883e8b97027404c82fa848b531412283b48b8f0a4ca408f67227a447c331459d85360914822458d803200b425094dc8b0703c407986c88ae74d642d84555a1b201fa25bc053094112d6a6f80ed273a4ce2241c4ed268d0f6e1ed8d6685d31cb47b282e888c713c49e74133a48601d4353846324860db403a85730b06437cae6813288f70f74045834905f219ec4a844638f3228ba230d1772a49117e4db89bf08d226a21b7c9b306dd11568e9925b260d093e317824e887700c49c244378046458a065c0470195093e1bc824e87db293c9a443db8992357a1e2c6af204d0f063ac87c88757197c1d543b79c56179a1cac0230723460c138438f880e173c481438986e6469a1a5d5430b690b9e2429385051f1264242921484e700d425e85c684e316cc31084ad270a05b2135c3c7057509a610a89bc84c747ac8cf424d846a097c0554203859e45b20bdc1ef181105ae8a2815282bf00ac016863082af16e427741539fe6471200ac453002a41b2068c26b0e6902166208c370b9a26ea030c1312b29008e03083c106d602141498727076a008c8ec808506d61c4c1e08293107649dc0c88836810b03441ed8ee502a602141b687d50049021606883db02a6008c0428ee505ce51a481187230d161a14389806106d60f1499a868f0e7e0a6c1db933723820ed49d694a91fbd054e06887230e26057c921836d00c2054c1c8884282a70e24030836b02a6055c068872307b60e3a0abc0d107b61a2c7728085206e40e40ab873f01aa4b6c41b415380c21e44068c0d100c219441e0824d01a2490c030957904e2098c389836d266e0f04816872b274a1944042935f0c62504c93d817b0e861a7c0a9829b1ecd054e1a595c681a30214011871302be01841b591e52af21cac0a9826301a21a7c0b582e7271649ec9a194970a5d05ae447808482bf01840af8389051e01841e0872b071d057e030957905360184abc82630e5602141b583c100460ed48ec820281a3008c7e0838904a209cc06886ba81830cb461e408582d60304042836d24be0932042c16b0182008c389808506d64e94762957904a2057c34587251dca1a3c7a690e90b260a6c99b9469076a117c202843704d24b7c60f89151835057e06080850ca205acabc94cf04c609448f28131274a4a54762836b1f82008c389815f0d1a0fb20afc3f109360e544de815f1e550efe06d808c82ef158c61c416b81821c4c0bb836d1fee533492f826304e609c4042872b266e404431891c1077e05dc06080850e560db47fb924304c605aca66442995322aa21c7c29b085105de06080850e560dac3898177071d10a6042836b1fc60ee21f8c0cf0b390fb635d83ed07e1107e4648c5087e318e437b861d0b5a31a21f6d2631d0505de0bb93432b110fae8bb91450c610f6601a81230b850f4e4da906e873f00f41cf43c38ed2395a1dfd57d25a10ede9a18988872b4cdca0991d2851f008c1e18661051e42ba195c32b22390e4e27585b082d7055c0b58713006a45142d84391a38255f21c7d1e500c10e26abc806086e3116c318434ba0721a4213fc27f064f18743274313a93e1cc2187c44d106109ae39887190e362dca060c3c100c30184011808507b603047e0938908690186011808507b603047e0806117f2) (q (ReplayFast.packedGroup 6 0x17946e88ef881f3043c06d8ef5022a3bec6d380f9061e3bda07cc5b91f39036e08a8efb01b614ec29b88311e01036e77e80db0b76043c6d380f91f3a067c1d490591cb503e606d80f91b4d0fd6011817481f316ec46a80e301be03844a18e1920961dcc3d180f91d0a455c758913107ea08649ee40f98b760ea409591a9043e49fa06dc5bb11aa038c07080db1de6042470c810f1b2a369c77783071dfa03e40f481ed1d623a142dc8ef70fc2412c3b987ed235a179477c47e1832e067ca658e5b06e6474207ccda70072024446a80f921b916ee484810f1b4e3bf449e81151df616ec77a88c91f3a20bc3f048c99352036c071893d01c23654777810f1b4e235496b82db05c60b7c76192051dd516ee4d480db01c624f40708d951dde043c6d388d50b76232496b49898a6a3be22ddc9a901b6038c49e80e11b2a043c6d38efd022a3bec68d8f9d033e396c09185bb0b72451441489891ded26a649e81151df6140c283850b1df254e477a499b8a06141ca9c8ef8931f201c84792ee93133bbc761839f219247524bfc7ed20bd24f608a8efb04433bfc11086051df9232616d82e305be3b0c775805f1191088677f81091c32043c49e82211df124f60878da70072045477d853911aa49d408a8efb01c6140c2858e0d1de9232632288c8873f369c1cf8ec2926f1ddc821490982123862110cda70072045477d85390442235608a8efb1dfa135c0878da6914f2324775483183063bda3f0c5b91ded1ede96b91d505b60b7c761876f96363baa0c5c61f03151cde9b5906c8e3719e462a46b7881624ac99c46ab83c60af49ec44b584ce4e0c99c883908b213ec89084a110da4a2442f921103e637d218ec6ab063a12d2355d2891d521242354c8d5134a286c09b8af08cff26f40b88b150edd00560358097002917660cc82628b072474599442389ae49d21ddcfd50775099e05d8e7708461a943878fd701761a942968423119a13ec10d820b0d4a1c3c3a1861529a2484c1338a0c88471a04418870f0d0a1d747e140a388462fdc3548bc50afa29240518c6900462cb438d85d8818310e406081d88a1b26242c1850d014615f438d8a4918d21aa45e286ed191e3a741af86f51586213a2ecc435222e29a42028b85036a4d4a051c5d927c6028a2eccc8708462fdc2be8a490d522f142c180a30d4e140c16d8937086a4c6c202840f08222e1421c935306e606d4647941f03a6075430f82bd008203f434b86b71415028e211858305b62fdc2be8a490d522f1449b8c4d0bb231ec35586a10cfe321c21a931b080a103c2088b8526a60dcc0da941f191e075415e80a323f250bc88487470c1519fe355842317ee176463d8c4d0cfe309c2b08c432636182c4eb95bd17091aae6488c4d0bb231ec2b2842317ee1aa45e2931b0c162e142f889090ce51766647842317ee160c2868c911d0e17645c24583956a15f4524858318d2008c5969071190e108c5fb868119223a744e1458388462fdc55a8583066232444c78023165a515c56b4583884610e45fb45118a2207622bec57d080a1aa45e2842317ee39bc2068b848afb108c21a8bf68a1b108c5fb86ab080a143439b840d170a0dcc3db858307f61f8400b857d27991cde355842329251aae28686ab1b6e1b749e646a9884652f45fb450d869a1a8475e87570dde15742c5858518d2309c626846912921432211c93d0d5226a45e288a706a21a844cd897f0e6e108c63d913f0afa437a211c8a713522f144cd8419127a106c354897f0e6e4dec6268423184e43bc8328c6892ff266c4bf8b850e3e1014978499b8d52229c350875913522f1415982af1e6e266c52481dd13f61d0a4cdc02312fe266c4eb8b2d25d62e124cdd531114d266616582fa914f26a45e286a913320b2c49e89af114e29244bf8b8500462cb497589d7041a087c99d80f6933326640118b2d114e1aa44bf8b85284a41fa4ccc3490d51229e45389af1492008c4cd8b2c914f26a45e28999191e32446268c7b0aca26d430583ff0be20af44539228936b06d44d78023165a292453481d30abe31a24d7c9990d5226bc4d48bc50596070c1ff49af841226a45e2893d0432484c2ff80f6933325fc5c2871f080a26ba354c9b50d5226645188c4c935325fc8128b8493331aa44c789a918f626642b089b69333266423589b7984e1a343544999956a26649928a488d5326644d48c7b136a32443548c4d0aca2ad45248c4d014a489c28946a9936a26dc64380230d5216c24dbd3e3136b26244cc871b12fe445c5c249af9d3a1d2a4d4c023165a2664524899b92fe2e14975822313ad266610e8ab512fe2e146478025261a2f124bfc999042a26244cd897f21722f124cdc1312a2e564c2d98c68933326644bf8bc5004642e4596499980462cb409885b30e35263e3408c86909f213c34b497f8e5625fa4c4c023165925fe4488373285a105c1e383b523fe1cfc4bf829b123125fe0da80a103ba075452449799cea085c9a349559412050c5b74951804619f2498c77f01511bc6581897287871bc41e14913803a55a2487cfc11715239e01a8fd528a523967e08b1491bb08146c747319f7a1cc2331c6631f8230b2331c663135e237403a8afb11ce2e7c14c88e516b1239e33189af00ea2bec85c813d18220f7c48748dd97ae237421a46638cc62d641f08bd70cf2) (ReplayFast.packedGroup 6 0x369c77e8f9d033e07d472d90590e56000c00c822f205626f4896913514624e8a00cc0ef1b4e3e7477e819f1cb6416406d819703ea048c78d82c303b62c8c0e5400381de369c7ce8efd033e396c82c812303ea003c77d80db000615e400c80630136076c21081ca80c73c6c0014019801e3bec07c80039a36036c0cb800f1df6006470c80ef1b4e3e740fa8efd033e396c0318eef022241643958123045208bc0e681db08623ac40cd8ef32976000c8968eeb2afe465481c8f0120d60b1c761419b81de369c77e819f1cb6036c0cb8f9d03ea08a40ed822f20b2003c77d841d20fa17b2088c4c301f61b2c2c5857b045e10c43ac874308921b646c78db480c7003c77d8d1b0dca03bc6d38f9d03ea003c77d819701b6018c309857907da044421f8ae9044e008c6bd4111801e3bec07cc61301de369c7ce8efd033e396c09181f5032e394407c85e880c703bc6d38f9d1dfa067c72d90590e56048c0fa80191c3203ec0078efb032e036c11491cd039a076c77994bb1d6244b46fa957f1dd640e4031906b1d8503be0078efb032e3f2c0cd80ef0b6a008c0fe40ef801e3bec276819b01de3bf40078efb032e044472d80230d52176c7728b148337003c77d81971f963bd4077861305d6396c2da82f101b63a2c7618efd03363a14105808d0036065477293230a96007c2d386170032386468d887b056e448c7778fc305c651b453f42f1801e13b477d42eb801e3bec0778613032e3f2c01185b12af65502077c00f1df6065c0778e5b09da0442110c3231dd507f62d8817081df003c77d81971f9604c477e819b1d0a3f9c2da90351dea006470c81e3299640ac4de84c309c64c8c77b85e503fa3be2069d1790b25006600c81e11cb6003c77d81971dfa067c2418da68033003c77d819701b600646d380ef04523bf47ce819f1cb61eac2bf85268033003c77d8197268e39d4011857f1dfa40e40b88fe71cb6066c742400f88ea088477b8537003215740cb80db1a36003c30183d7044e0acc178958d01920bac0cb80db08ea003c1eb822705e20324069875b0862346c00c82b304423bdc16d8fd305ea0bcc777955b073d0f5e23a801901df065c07793471cea1a3c81c802311ca05c472d40ef83ea03ba178c00f0c0611d41108ef70a6e00642ae819701b6346c10882b31b4e563408182f105d728dc175850300b215ac77a83d7100d0bc668d80db032e006423a800f04220acc6d381030eb610c41108ef70a6e01ac17a8fd31d860bbc179876e856739d489387c0801f11d41108ef700d600640cb80db045208ac0f281f303f207dc2188eb11dfe3bcc049800f0f82468c16d953d1ddd003e1108ef701b6065c23a822903ea3a140f98eb1012607dc77981e5200a08acadd853700d600642ae8da72b1a040c0cc8e5b0f564104178850305663bbc3d983071e024244363908f001d11d600c81e11cb611d43c3476f9dde552c7754475832e00649a384c303c2396c0ee8eb1023a024c0e682211dee052e77e806b01b60e6c1588ef51d86113402485a720be1fbc3dd90530ec611d412a814a844300640cb822109ca4d1a293c05503c2367403a900a844300643c38e5b00aa07846d3822101de16c47f242218032036c68d85270442396a293c1970f5607842938fd303ea3e72077cf9d1b4d029e06d839a8033029c00c8ef5032e036c7ce839b1b4d029e0fa80191dea065c06d876f032a456400d8e5b014e3bf40cf8da709be0232053ce1903ea065c3b780ef032a00a446480ff1dee01ac0fa819722b2396c02094cb1d62073c0ca81190062006c01787f11de607a48318eeb062e3c3c05347f183ea0654014843f01b22ba23b7c0191dea1dbc72d819701b60e6c3c3c2211b4d1dbe36d81f501de006477a8e19032e036c68d805d0736116c3b7809d013e3bac77c8787039a089c0b6843f06d639423c3cda7007203fc2ae9297251e1e0c780908f03063bdcac691ac88b7369c01c805d0aba116c22c84571bae3be477b958d217a402a3b7c05d0db61cac0fa803507760c6c21f82c325864662077c0191dea065c06d839b01dd09d613a88e28b7703fc86180a881df006477a85bb0046386407f8d1b1b4e0aec01c960900be19143ba87811dfa3e740cf8e5b20b2402c39581cd01de10da2ddc19701b60e6c028cda709ae3bf200cce1901fe065c06d850b0032130c26284d31dee369c158808d056e3b0c00f8eef05c647546d287871e021f74184961480333864285804508ca1574028876f0b761fc404f8ef90a56113c23880230b4600a400c8197111605cc09e8e5a8fe30cb46d380650a16011407f8091032e232401b92750eea1df43bb86030f02202c8c088270ada073416d86cb0fe245c40f28ef32c5e1b422ddc0511b4e38643f585ba8edf01446d38eef1c3224dc2858783100e209c8ea907705b60b7c761876f1e01014670c88d5003e0144761850b105e0adc77791d50f061e24847880b20ee3c046d2905f1ded235670c819701b60234417c4e51dfa20bc77b48c98a7614e47808e231dfd20c64bf87e2862b142c6f642d1804605c2053c09105a255c416d8f01014e0c5484947e1804605ca2ddc77d208508860cf8efc81b7045477d80db044103e677e87e11f39036e08a8efb01b63bd407c810f1b4e52543b987ed0f461fe482f8ef70b723a14187d1571d62)))) (q (q (ReplayFast.packedGroup 6 0x189477d81271b4e040c26b855502e9049e26f9000823300ac00386030006036c08c8123024a3a1475881e7024e38643d486251df6055c0c087ad1016082c0bac02b0c4a3bec06d87a91dfa001c301810309ae05d20abc0030986137c6d3810302ad049e0918e85024a3ac422b8003024e130c26f917d1b4d049e0918e85024a3ac40f3812702323bf40018d1b03023ff43bc90011b4e412c26b8efb0a963fea17ac02b000e180c0018099292a436486d42f189aa3bf2175c4cf1df90b0e337914882eb140c28e89890ad5044677584031ddd01460288efa80c7000c0f391570f4a1ec4ab1402b83b63c6c003400f8c263bfa003c003000e130c01581111dea003c03181cd02ea140c28c8e19008a09942768da684cb412c07d91aa82eb00ac007854901b616640158d1b22f1018e007802b01b6018c28c87a880c7001c03181751b4e022c168417582223bd4003802b09c23bdc2618e190006412c3b987ed1dfa4ff477f877b0fba1dd43c0800f0a92036c0ba8ec303fa166428192d723aa577477781f91be907f636586eb0dba3bbc780830920e505d6003802b0006003c2a4806301b6016c26180230d0e1a340ba8599005e140c13e82db25ad053609180232ba9003e77c802b000e130c00180db09c213b477e8ef71b4e05340078e190f52140c87d414d82223bd400181cd1de2078470c41118056139c003402b80c600ac77a805d0222048c0d187e082233a1477d814d1dfe00ac77a80070986000c0fe8ef709d6369c9388ffd22ae3ac42f28ef921f6003c281811083fb00ac77a84dd000d06963f687a3095200440c041578a06147477c8535230905360a685f103b617a20a6cefb0a723bf430285f100563bd402e800700c63f947428157029a369c26f85c0829b130c001814c82af07bc40b414d82061dcc03f402b9df6055c77f85391dfa181400180db00563a140a681ef1d62076c0f982290bea06bc40d8da70eee52520a6cefb00563a14003800322ae05347fe8ef70ef252542728da68057018c06d81a303ea059c114802b1b4d055e2328efb000e018c00181f902ae3a140d281af2b0607340f081db1c323ac48c091e922ad0696031800708ca055c7428efb0006369ca4a87730f461fe4187415782ae059e091804f034a1f820a6c14d20bd026606d85030a161ea470c402b800607340f0915b1c31001e0988063000e3bf40118af3137a0e0c88b835f29062d42003c02b000e3bd400180db24a61d443aa8fdf1df640046d394950ee61fb43d1905f1dee16e474281f922ae08b40ed8eb08057494c391873f0ea21d541058eff1dfa001c06d8d1b0056181477d80cd20d201540f0912a8057000c77e80071dea13544d381a30b85001e0fe802b1dee018c00180db1dfa40046d384cf04ca140c0b38ffd05863bec29b8103000e423c3fb88070efa15ac82586051c323bfc0f095d703f201d411640078a0607f40158ef700ba018c00180db235a12a477c844b000e492c28d8e2b228e01e470c862b0eea02643c08eb10152455c0e68fe51d090b0e00185230a2a386400c8ef884cb00ac77b8063000653bc22c8ef9003204420fec02b1dee018c0018123024a40547428eb122ae3ff477e820b02cf1de400184cf24e2412c77d85231c31057601195d28057018c02e8457093a45240ae802b005256a433490f482bb059c0ae41d1a62626b20b3c06300ba452431e805d2292346ca3a865d03063c043918efd0d020e3c74e415d80c601748a48457093a00d4800826503063c047618efd0466115c28186331b4e00f40ae86810cde212c8f9925b1dfe3bec7d78605084505766d38ec30a06000c77795850f7a1df470c880b0a46450c77d4099824a076c7d880751d45018e09880030b46018c77d8efd02ce0b0c74282eb05e2369c04c89a702ba28742ef880d0fca1e8c3bc91572096074204cc1fd1dee16c422b80631df60bc46d381031dfa059c1618e8505d6000c06d8d1b0c0a3bfc2ab81f9297e400c1798eb122ae3ff43bc904b2ada3864761809903c216dc9f4822885e7017404d81db024a238470d42f182ce4002175c4d704150b0e0b38efd00c63bec06d82c309ae369c0d2858e85873bf40318efb03fa3bdc0b380030b723bfc30281a3134d082e8008da683fb3bf40318efb099614dc25381670006036c96c81fd1d0a170430085ff01ee0c048008da702061e3c82e81ed1d623bcc0ed8e1b08323ec20fec5b100ba4b640b38efd00c63bec06d81fd0c0a3bfc80081f90a4e068c82c85ff1c3208bc22d80f7083a0eea0fecefd00c63bec26581670b46000c4d385df034a1f949388da682cf130c77e80631df6168c00180db1a3640e48b28ef703fa40840b381550b620e6c23e8da724e23ff43f285df0c0a3bfc3d581f903b63864758801922ae3be4742809f2a3e236a0fec06322ca3bdc81c84c31dfa3bec2d1800301b61ea470c81cb1dea13ac6d3927100323ff43f28ef90bbe181477f81f90bca08a475881a322ae3a120e5d05f008a142c2e9419ba92a141422793670ee9018e2d884e700c504463d58e18811302242f0406380c6346c069406381b6018c77b854b0b62121c8658fcc81f33b0c0018da70dd63bbc077c2e304c5018e77e80030b62148c24385151c323be48008da70033133c007c4530a7a4dcc825400381b6065c0078efb01de) (q (ReplayFast.packedGroup 6 0x19bc33c85b51dea26f42d389a5137e13444d98efb0a2e3f5a0a2c0071cb63bf468d80db028a145477a85a70a2e11742a8900324b602840ae85c302de06067eb859a82eb369c07d807682df001c72d8efd1dea169c2d995270ce226f47e08c1309aa06a46d3415d800e396c00185b90bca3a1475881e70f09051622e8551028a165a0a3c0db1a36138428c845d0aa217740a2c59526fa48ba058cda7056e3bba03bcef91dfa01dc77d86051b4e135c00180071cb600ec872807880ef3bf40038e5b1b4e00ec00180db0a9201dc0588595098601e43b987ed09ce036c77e8ef527fa25dc77b40b1800e396c01d800301b6346c28185190a2a145c70c8ef509aa01e41328775039a073c3c08eb11f6246ec2208eef1de61edc3a38f0080ef180c77e80071cb6369c01d800300ee1de43f280b125223bd2058c05101b60e92053ccf300f101466d380511d86000c06d86cb0dd6161436e8eef1e02040418495850ef61f7483983371c320b6c96640518c8a001c27380b11a3614847eb404183e2397a008c0a71dde01046d381ad0022017c001864500a2422c16d82df114d029e1558011802201060038e5b028a046c74280a7035900460088da70006368a008c16f1b4e001c72d814502363a1408e8eb103f600440d68efb01fe0104050800301b657746fa80770ee61dd43f68781252e3be40ba8551118a3bda0a2c1ad03023bec0038e5b0082028400180db1dfa0b2422c82d102ba369c132904b2116140c3ba82db20a6051c0a285a306fe0c3c0b795dd062e0d7418a8f8b09450c567e086850d0e039411189b0861f191488d415d835a0b24003805302ba137c92d82c38b660b0a17ac4591c85057677d81ad1dfa0b2416880071cb60104001815d0a060bd40a387a1102a54e477f86050bbd0bd616481ad08b2057428180530b4613ac24e415d9df606b416480ff000e396c020800301521e0c3cd81470b460572168c4cb029a3bda164cefd035a3bec07f80071cb601040018ef90a0e02a43c187890f36202c0a382c91b4e0b4426585c91dee3fa415b81831dde1b3478042d1835a000c0038e5b00823bec77e8ef90a0e0b246d380530b46028467b8ef708ae137c8bf42c989ae09920d6cefb1dea06b42688efc835b3bec77a8003000e396c77e91810f061e6c07f85a722d6004418a41819df603fc0038e5b0082000c77e81811dea13442d39181062a1e0c00881ac83033bf43658efb01fe001c72d80410302115c1648ef90a0e14d405485bb0f12130c405856f0cea1814a5f8efe8593060422b8efd0d963bec0038e5b0082000c0a682c91dfe181429c85bb2ba2140c6d3805309be390a164c181029a082c6d384df044319d492d420b813e000c82585e50223044475841819df61b2c77e8ef70a6e001c72d80410006060477f85c10c0a57446d380a78352029a0c0c6cb1dfa3bdc29b80071cb60104265899b0b750576275815c82f314dc28584c50b7505d626180db029a563437583a282df369c761800328be3bba039c0070b66001c0b780590a3a1164039416f8b66492a0aed24b1c3203fc77b853701b6014c04681a90006036c74285c108160c0482e81578bca3ac20a6c4c308b2496c00380db029a055c77d83a30cd202c20abc55d0986001c02885b300a612720a6c4c324b61164003851500a216cc0298d90824f02440038e5b0006036c08d81ef20b60c048f34111800e396c0e7811d0ee61dd43d787810372001c72d81cf01b607ac0f48eff1de6154c6fb8ae90221046622c805309d2391204cc0071cb604742a18818809f4ff49fa916a8057140c283849d00b23862007d49521b221fa003c119000e16c40078e850246046477a8efd005639246d384d50131001e0078e8502323bd477e802b000e180c00187790fca16c47248da709aa178a007c00f000e049478d400f82323bd477e802b001e13540278da6801f003c7588efd0056001c301800322ae1eb47fe88150ef2177c2d181270133046477a802b000e000c06d949520963bec70c861705921ea482b95d4801f019c08c8ef50056053477f81ef23a216c404c81af1b4e003c77d853905e9003e01591d1023216c404c81af1b4e001c11183e703e6003c77b800301b6346c2a5861723ce0c040ab912b1c32412c07d877325763be422e946b0a01055e18080070c06000c02a805b1c323b0c048904b01f61dcc3ca87cd0a8e49e41108f00809f013c2d883f4829b046401585e51c363be42d8809902323bd400386030c2606bc77d88051b4d02660b8816f00b63fda007c00f023216c2007c02b001e386404c814d1d0902660bc84a724b2001a007c4a7000e026477d800f0c261702007c0991df63bf408c8ef5098e00ac00380031c92369c82587730fda4ff400740999dfa046477a84c70056001c3018537013203fc4c7856a824f055c6d341198232049a0abc1af05a1049e00385f7112d046608c81271b4d04660ab8e190232115c02e802b0006346c0ba8efb1f9a1c9c0ae81810a064f8c13182db086e57747fc809d049600d20c0c4db1f9a152c02e80db159219a42cb417582ae386408c845700ba00ac00381750a06141c77c809f0aa238ac26e91b302ba45dc6d588d882eb000c77e84d720961df440587750f0203ec00386030ad614ec29a8f011df2027c3db88c91ddd055e77e802b0006) (ReplayFast.packedGroup 6 0x25c001818305620adc7808ec31dde0c2408286cd20b6427c0f781ed1dd63bfc77985571bed011e00884e5000e396c77a8049009e3be422780191df6141477e85a709a211c43f3879d0006011c4d28bfd035214ac742811b00e645aa023c0070b69006600884e3000e00647e68053058500660278019008e3a148e98fe6808f3bf477a801109c6152c68d82b11d86011c8868e18808f001c72d811b00ce013c77c844f0092025c031876b0ec61f743d2804680c7013c77c844f0a12001c72d85a7009201dc23b811b000609540a4879700c61e7a03bc0071cb61fa43f180638fba1e8c023cf991dfe07f47f04019809e0044271854b01b6346c00c821722f63f2434f910d0a5d006600385b51cb63bf477a85a70022138c00180db011a007c8dc8679101d004677b804700220064276830e80333bdc6d382eb000e396c01d804f1df23bdc0018e8e802300440238ef709860c3cac640119df600440818105016100460238003000e396c0278ef91dee46b43fb877d295e369c0d48019039a004470c81dd1d62047477d8097029500660238ef7009e3be40038e5b0006006477d80631fce369cac6803b0206029a031c0191df6011c0fa8ef7009e3be406d8d1b0c06018c0d482b31c3203fc2838ced09860c3a031c0191df6013c77c8ef70a7a369cac6800e80330064026c04f23a50066023804f1df23bdc0038e5b00063f9c6d38efd0032133c70c91ad0c4a1fcc77a87e50b49003e0278ef9000e396c001803b0206003c03c8ef50efa202c2b585030a0e2ca470c4047809a013c77c8ef7008e1e943fd906c808f013c77c8ef71d0a0134229853d00c6001c72d811b00d6025c0018e9f1002455c9d883971dfe3ac477982b11d86011c03b84f50ffa1d9411b90b11dd501de06d809b120e013c858931280c73a1477b804f1df2001c72d80031b4e00ec03180772359018e6d382eb1ded01360038e5b1d0a013c77c8ef70a7a000c28180631dea142470c804d1b4e4c54024918f00ef1fcc3fb8ffd0efa49f4485404d800e396c08d804f1df214f4001804d1cea18340e68eb11dfa079c263916b034a1e5a031ce8500c63bec2818ef701b601dc70c80891b4e13a42e0808b8c265262044c04f1df2000c00c8efc80ef3a140318efb0a06013c77c8ef70a7a001c72d80031a3618940ee8eb103ce01dc77780891b4e00ec0808efd099e01e40d28772811313a44bc80d280ef01647e291bb0dca3f5c2c9940709d206ca031c503009e3be428385051c323bd402c8b290c1a07340318eb080e707348fa40578a96015c6c4917a80af1494144924c809f001c0888e1900ee013402780571dea147426f82f480af01cc0e6808b1d62015c77f81eb000e396c08e8efd00060d648b540738222386403b804d00ae3bfc77e80071cb6000c06d80bf0a32147477d8ef509a218142d385df0c0a14e4268804d01b602fc28180071cb6203440887a3100e3e642b58e85020a4724777404f8222386403b804d1dfa001c72d80db1dee013c05f85030a32147477d81191de9013e02b8eff1dfa3bdc0038e5b01163ac408e81111c32000c0e6804f00e63bd203bc0571dfe022c75881111c323bf427880db1a36369c03b812702023bec77785490a32051c77b84cf0112073404c86e51ab502260038e5b000618947e08ef50b4e02249fe4057800e396c0888e191dfa000c06d8d1b0192140c28c851d0a3e3bec77a8057017602f46d394950eea1eecac88ef703f205147e940bd8192044470c851d1dea146477d85031dfa001c72d80bd02323bda05ec0c90222386402b80bb0a3a146428f808b1d62117477a8efd1df61344281809301b6346c0fc8fd303523a1403381e709ca0adc6d28eef0f663c0202bc00702223864064851d0b6a3bd406d8e5b01163ac408e85030a323bec02b80bd039a000c77e916b0f3a1de4a4a8da70f421facac88ef70f2e1ebc27281b902ba079c7424057800e396c77e85a700921344001804d00ae369c76194950eea1eec829959108f2394c77b825912be05162dc81b28193032400f93f88193051477a80071cb6022c758811d0222386477e800301b6346c05f81cd22d61e5c3d78ddb2a3e06e406481e703d222fc7428ef31b4e46248854145822201cc70c411990625642045c1fb022238640ee81450222386427881191df6049c77e80071cb6000c73a851d1dea16d42d384d11436022c4a9414582323bec77e81cd09e2049c0038e5b0c0a14e4001816f02f63a12093cda7020601da08cc0db0222386428c8549118e04440ee8e1882233bf404f80030232369c0938ef7099e412c088811909e205d40fd412789e204640ba8eff1b4e3bf40ab80fb000e396c0e788a30416053477a41198232049c2718144824f04642a880071cb63bec00881cd039e3ac40b78e8503f603fc29c812682333bf40038ef703963bd408c8efb099606b20e5cef71dfa0b441878e85000e396c00185a7098e09940e582c9035a3bfc9a88fe10a8a1b74780430f9dfa001c72d800301b606a404680531dea16d4ae242d1898613b40d642c98b4e1fcc3f2860b0bbd09967cc8fff27f906b677b8efd000e396c0018efb002207340e78eb102de3a142f28eff0c0a06b20fdc5e51dfd06b6422880d0bc505be2f28fef24623f9a0aec1a91dfa001c72d800301b6346c92d808d00a6))) (q (ReplayFast.packedGroup 6 0x1dc42da411f88d60d4a08dc679177104662f6851b2aad04464b18a5d027a2a7a085ccd9096103fe0ee952e816302c4537404daa9a255a023c10b12d203fc4b9811112da159c023804c82230134391804d01fe1d4c33c933512ca25bc4b9901d1f52259a085c68f009903fe07f868b12e9011e36586f1008d03fe33a818c81f346d40ea40eb92d649244be40df80462bf206dc955159902b67ac8f55099e36fa053c8d70e9102664dd955312b5005e53a840914f9003e0078023002e026400e8373147600442f2802680230044053869f0dce14a204cc011001e1d5c01280a725b21a7c00b80ad01321b9c419409980221d5c00b800f01b6008c0128681004e17943a887591f82007451d835f0be213c433a80a30e3a1d3420283ff057a3f040ad91f9013102b607080df015a1da200bc023002d036e0118011014e16d400b80550dce518a00bc0110eae029c00780250d3e005c09740a7801e4b64053848101b612547dc93ed0022029c24980231b0e17c400784650ea203e2053c0110d3e029c0758011001e036c34087510046119433a868d094200cc1db85f101f33f0409d80a30b3e322a075c0590dce14b2053c023001e00443ab80250ea21d6400b8027003a179451d8373014e3f741ad40a78be2101405340db805e4d7200bc0110eb21cf40078017004d03265d88c8a802f4b6430084fd0bca3ee4960872b12650046007869f002e032400840d38e1e4e82064c1c301a5004634f800f002e032400885e501a71d0c3819010817b445c5c04011801e1a0400b869f25aa004434692090d3e02f443c852881931a7c96a8d86817b1a7c2c0887901d614ba00bc681002d02ce86f83fa80f31d0c38183fa802f3f0433a8017001e1a7c03c852d0166506c41940b382160d02058c89b170101e600b8078813b035499e40798b0a1a2c3468675107a521405190e70b3e01e200bc69f002e4b5401385e5116e464a04cca4b0cfa1bb4636407998da4e1c30440178d3e005c00780790e8617a427d870314760b3c04e81ff26f61a7c9cd85f280f317943a18713004d005e34f8743013a1a7c281949b0bce01e4296852f0aee16249bd8f731bea005c18086cb0cea3f3404c8d071a8234e468c8d37046a1cdc05540998132348465d8d1f1a0641b43bf91d4813302640589081198902c611a80b10f861f5c0559073199d02c63fd878120da475466340999a2e343c6868545257901e62f683f72836526c03c85850b1208b4a98822880f3506c007869f106614a407080ad0e220b4c0198496801f1a7c03c800f29360264807905723be0d3405882ff05f202cc165801726f61bba058c00f0d3e02643a1900f20ae477ca4d8079287602c416582ed0ed902c61a6870323be17c434f82fb07f602cc20289070dde15dc21080a78cea39a204cc73d001e1d5c96c80990166526c05d9300813f4ca4256408991ca0012007c0790d3e179427d800f0112027c3a140898e060d340ff83fd0802363c05985890111027e1a6800f09fa027c34f912101370bfca9b80b9059a00d2007c09b00f213f427d85e5013e1a7c017801b06f6486c0ff84011b1e2a9416580b305fe1da4007837b03fe006c017921b0eb20aa43ab822b014e4462007c01b201e1a3400740a786f607fc00d802f24361cf43ac82a904564fac87b872b0c7e054c3168a5e813701e427e84fb0bca027c91e81f9154a4a24248901310420b2c01a937b02aa1a3425a407980f2179a04cd49b0d3e14b42fd899926f5022634f82fb05fe518c166928280f3008c01340778d5e062a039c0231595019e09c81371581018e44a860e80af1c3c9ca4053859610641ff4051836a296a027c055024a077c0b6404d9f8225d2024c1f70451011e33c896e8057094400cc0bb0d5621b2008c033003e09f2007d5e110f1001e556800f17c61a2c33c8685000e314a007caad0e362ab40118b0b0862006462c800f002100663458aac80231a14629400f97c600445b2947117560dcc0074011a862096c12a8259264e187447e89010e4208c488b8451023e1d943e880111be62eaa008c6b307ce43149578c56801f2ec462b400798aa31640078a95000e2ab2007c02319d22c2a003cc550d621c749cc95088007003c008800309ba3bd2001c0071cb63bf42d380030032369c0278ef90022003c01d84c30336138477d400f8032369c0078ef505e2003c77a80190022013c77c80071cb6000c06d8efd0b6a169c4d281b30b7a00ac28180470a0a45ec77d40478ca64de2015c007001e396c77a8efd0b4e00640278ef900563bfc29f844f1b4e00ec23887e30ff213ca015c00f1dea00646d38011000e396c00185b903663bf42da85a709aa2692007c049009a011c77d804f1df200440c18f010a82115c00c8da700063bf426b80511dfe18145ff89a7001e40840154051808e3bec00c8da71dfa135c024801108ae013c77c8007000616e40d989a30b6600aa024c0191b4e011c77d8103009e3be400881831e0215040038e5b0076000c06d85031dfa135c03c877d101641dc2b58eef0c0a3bfc0fc85b90aae06cc6fa81d0808f006400880db0a96011c8bd80510b2d011e68d80db0022011c70c854b000e140c29085b31402060400c80f8808f148c02c80568033004402384df01b6014c04681a91d0a001c72d811b009e3be400c8efb0a6a) (q (ReplayFast.packedGroup 6 0x13ac1a4826a846f19ec027c04f0b650646395871107d646ba027c04f02de0644353820381e21c4493b931c809f05bc0c8804f0d421a420c8c203003a007c0b780552a4619cc31882ff0322195415a94fe840706442d880298d8603c439585c5265e115ca5f8711235e488457c802883231b0c0b780f10e561c440c885b100ba451424f8035258621b40f3c02302e905be35285b101e246bc069863f0d8605ba027c0f10e561c44027818f25b20f441dc824722e9013e1e780f10e561c442d89145235e16cc310802302ea0554a2a8ee5206e08c4874873f04864b0c12483bb05f20bf4a7f831b009e064c8cc4175805205b2078c62106e642ec1ba837725b203c47d181e704061a843529175045615cc9858971046e0e7412781f902ea1a42127c37525b2079c8ba930b046e0dcc8569473128627e4718423781e240dc0f382030d420dd496c9175045615cca3986a5046e1b14348837506ee00d425e83ab0f1508de10186a506ea0dcc85681e725b245d4a3981f91286365417b80f1206e08ac2b986a106ee00d4384872b1e2608dc8e885ed08ba443a11bc37506ee00d4384872b1baa443a101c0f12411079e078920925b20dd41bb837306d645d40f38e552aa1079e1a492d906ea08642b986a101e208241e3820307960ddc01a87090e561c442249189074e107407b84bb1f42079c34842038e121a9496c8377051e2b4a07fc4dd264503c61ba83730e7e03c42d985b10eb61854991932f08ae36747ea95230556172a078c73f01e23f542e58447049d03c639f837506e60dac388802d22ea03c48dd80ff013e56ec85687be81ff16cc1ba837323a23c242f640f186ea00b48ba82550e7e0dcc11580ff046e078410180f1032607dc8568297076508de1ba802d22ea08ac39f8373267e375411b86c90c1a080e11789f901c2080a07fc375005a45d4115873f06e61cac38880fe84ab1cfc1bb837506e61cac3888445049e00d48ba82af045603fea9192190f5603fc6ea8236849f532440e4237a82e51e476d4231a1d200d2116c1550b6200a601481910e56082a014c02903220ddc395802302e21c442e28ff904e1082e26e85c480530f340c886db0062006c01780290e5617141ec85572a0d080e85682fa820f2c541c34085820e38bc042913883fb33643a141fba14606fa02cc49b0942016427b4067929e019c501813d13d907d6017801b203246720f7d3190e9502b6056888883d7008c0bb41e781d2382c40941df827a4e3a0e8c023161d073e18182372535072e1d08b8281ff03fc0ee929c837f06b439181cb0be216fc0df90e10bcd072e0e58991035a19e435d41cb8d1606b20dfc68f035906ce01183e4835b3f044c9419b935a579434295e503361d541ef86790d1626ac331871d1471066eaf2819b0e3a23c20cdc13b132a066c3318e8712f61abc3a5942f080a102415e926513150696345866283371a2caf2418d8bae1744003418b8d0616c40b788fa81ff07cc07f40b39d9e02ca096c12d06f9022e08a808a83030f34308417b879237ba0bcc261049d05de7e08b3282eb1c9c139416f891a0b9a0aec2351ea1039e0738202810b0ba4042415b8b6226f20abc4c328d9052e0228178828b381490985ff0386014c7664061828a04ec03086850295054e76781bf1475052e1b9866f1f8230ac5d880a2824b00f446f88d080c31a140308fc10d022e8489b8ba118260d8c331837f07061b7c337850d28e2088c5ec40618d02198c7e08ba118560d8c357815314461bb40a583831826018409241538d02198c7e08c2b0d5e2e8436780e504ce19bc54587f50af9052e7e08149a97a2f620a2c13b0d0a3f045ad413b82761a2c0a28bd100ea2bd40a48b531f82308414c8b9b06c60e0c0a28bd100ea2bd47e08c210296302c09e88628297052c09d414d8b66188410e900b0b85052e0a48b53028a0f2c5e84149828a2f440a58a1f029217c403a8af5242617a45cd81b5273d052e0a28bd100ea052c57a4149829205145e8807515ea287c0a5cfc118424bac4314149829230540a2821d17a105260a490a917350526301814517a23f0461087550e1a198c3e781770c0e05244b88c0a82931734431414582922d4c33181451f52306a0a4c14d0cc6052c1b983fb057a30747e092af029230820a6d4bd1735052e2028663122a306c0a2cfc1028905262878c1a828f0f1c8ff41458cf2308209dcfc1184104be09781470cfa04ec0a28b170c3e1abc43493310d4e0f1458041478d162c7209dc13b028e2c7433e8b19028a2c5c23f8a54828f3f0433c8b1e828b3f043428b1e82773f043458b1e825f3f0458f4127a09e1b3c2828634824b0f1c337859301ca2c1a08fc349285a105c1e383e9089224643ad81dd021207cc6f7822882371a9ca8f40499f822efc3478fc1177e1a140248fc1177d012608d802315aa2edc08f8125131a012453982590cf2498c5dc412587c2047a024c6a7032e049412889192a12217c05d8048824b4b7c5dd411f8cf22ee45cc8bb7023e046c0118b91024a1a2c5de8bb90d62270c53986a7079e1c9438688b5206e16cc8c1827101aa10ec32880bb10524b1417e41258cf2049208fd1bf000d046e08f8bbf17322e943458bbd0ac62c0c08d411f97322e9408f8bb6824b1a145db868f17322ee40118ad516724c9c232846d000e) (ReplayFast.packedGroup 6 0x2320ffd01b0bd907be04980951162481c0118886811b025c04a92030119057e04b809502bd04ae049809507de0122040c097012a02043a8815f038602ec09541958cee248a0c8d4010bca4ada0afc91b2452247a095c0c30217024c04a9203119e0fbc45d40c3812e0254764408da45223ba040c70d01021d0a044c023011100be017946f0109022643b9256810b251402fd201125a1a0444c894a805f00bc02f4081804621da02fc023113a02044a2802300be21ac0498097004a070c02982191132252ca87948d0e0633ec0ff8553241d02067a388c080bf017c011889c80bf024c04880811102482c48881d700be21ba040d3f31222025c04a9065129648a44a2405f88ca025c0488095094a24b4a13849311f100be01188771275006e6708cd70d9a339a002c6750d1a1a2c0cb8005005e1a04563841b25fe0d5c3ac80812b06006c41e85b122ee553c700819500be05b418540818d1a1a2c0ad86810eb20f043e7849b137a3d8c7e083f0805f0014563841b08321a2c0178adb1fd900be0cb800525fe089410e86810c060d5c3ac84310d961a3433a802f0d3e1a8436b80c3010216cc48994f10c5e3802040ce2502e2239424d8e611cce39ac0008e63246614ec28587de805f3af4377817111ca042a00dc171011100161ab84310d96065c34586810d1a19d4040802f00360e5c002821d158e0214134830b1e6a371c1d483ad0762000c15d90071e3e08fc1224085958e0d5c3ac9065107a16d42308f5f03210016002868d0cea0e4400d4005832e1a2c3468675010200bc00d808508aa0012042c6750d1a1a2c0cb8b1512b21aa438c85db0e5d006e0cb868b010200bc00d80850e22239466c40858d161a0434692b1032e02040178675010a084418581950b66406409588390e1616f45d64085832e006c81f8ac68037065c3458081005e1a3410e815b06162b1c10e86750d1a1a041ab875900361a842ce8fc325564284a60913511ed00be33a868d0d0200bc5638085043a02340adc711137a3532046c6810d1a4ac456381f706ae11048bc869f0d42023415d8325085d0236230815b142102161ab8759122605c470094c5107a057c317402f8d1a02140178ac6810b1c440b8821d04d23532017c681010a1104350862f005e090c12091af20d502160fb90f106ae0aec1d383af0cea1a343408431096202140b881cd043a09a471a8ed71e6a0b1c7bd408585161c2c1b885b0803708040ca802f00361ffc48b408183de0a94001868d032e4d1c158868b06ae043c1cd808d003e21ec04094632a4e056c36e8e351dae3dac79a824d1ef50206158868d032e4d1c79b810f011a007416b801f073640040f7868b0d02020495882a506ae14040428fc10406081c52e8a9315621b8c2358e62840f3b1c1e181372949080e52589eb2b3a2852042d3471e6e0d5c21881cd043a44d42d8808483df065c345808105621a349a382a506ae10c4071839b03de073410e85b1137a44e20f7c0e3011a006c07a80f306ae1d64ac193e703de502c11d41ef86ae391a040c68d054a0ac433a868103de007400f863101022b1c1ab9347072e000c10183a9266e32fc69991291a11080e39585c524b64782040c2b10d1a4d1c79b835703de007416b8081077e0a941018207083a4bb2103c32b0765080e33a94c1158d07be087808c83cf1ac40f7418b808e42e40df418180c22bf20b2c0f113cd029e2d980f1005241642d881192722059401485b320b216c407881190b8a1c5402785c1217e17c49c89001045606c44dc8fc1014d05be529812e82cb278c348411988ae255a07fc5c11b02170a027c5b3009e05bc07890212002013401480ff03663f0421393891b7e3d6408c819b13b2276c26b8b048233109c9c490590d3903fe027816f0b6203c40b4804d00521c4407f954d090a1b8207fc20928b219940aa92d9006a16c4aaa933b023202ec1a780fe809f16c40aa94590cca4084014804f0432459a027c021009e115ca32870702c905be2d880f120425164332900102d2055402680290e221a0483289e323be06cc7e0821302de013c06a845728ca26e43839411126505be21393891eb236fc26b91791ead05ae05d80cd270501362d890210b6600a4391895d08ae0554a2a902328b21994078871102d61d4c8748231009e20a4961886d009a19ac0c5416b9f4603c4797897082bf1a841a887be81e319ec07840ffa19e0bfa078cfc101e21a3c2d8846505b103c634785b1091a008c0148313040e2c9a027c0351f72561a014c0290e2203c40b7804f0b621cac33d816a809f1c4439580f102de00a4027816b0b61013e014826d005203fc149804e81ff03fc7d186a701e21c449f688cd0b961b9430b92da81ff05bc101404f855e1b6a014c16f01e21cac388804f031e16c4014885d0b6603fc0c084b2805300a4027816f22ee45748ba4029809e063c81c86a70b6216cc24a8028809f05bc078872b0e2208dc02780ff82be1c2a027c04f03ce16c423e848f0b66055401a828b009e16c407f804f0b621cac105804f03ce16c4247847d048e064c124824f07760ad402781e7207216cc2d8847d091e055401a87110e5654e496194910f31093e1d090c707260aea124d0390b6254e4a0d41e78b6616c431081e6848f16cc02780f1046e05bc8d7815f2a2a36642b982490b62))))) (q (q (q (ReplayFast.packedGroup 6 0x4c0c003402f805e41d2101c02f0539032e01780ca840300bca8941ff805e47ba0fdc02f212107e6017879283eb00bc3b541ef805e1d920ebc02f0ecd06fe0179046835b00bc8244107820e35320cdc593093603941f88f60832b070c10c826727661a9497e826f016a459c323419187ba00520c5cd7708d619820c2c5c92ae904ae01c94a28217042c17082e31a51042e68282df1a0d041e0438cd881331964348409793820e348b7408d99c6325c0ce8cd0811329343578a4a802b025c04489db002a1f5458289d88113065400ac0150112268451889d90046011c4ed838b011a275451486cf2662413c4b1855d03f102369f1801593b2042c4b181070a06008c023809912b605c458a808d012e271c4e883871056094c12b86a30d0e19bc0cd89bd0146122ca8091cf0b42005423289db001e41eca6d8e728217008c0238099162a4ed408386a7011226844ec810b13aa0d2417c82bd285e0e2c35a81908217041c281802301322c544ad808d012e271c4e88047109218cc017938f070e1bb4227804b0df608e41b3848b0b921d7a083c023008e026458a8097138e27444ec89bb21de26c408389d50cda062c1c180a306be2ec2083c9bb0046011c04c895b0dd2271a04cc023008e025c4ec8099004a06fc4479207011a13c40da85ec813302244d0808d09e2026475282bd0215026604c80bb011a13c48ee84651069026604b809913b6275416d8089011a13c44e389d90046011c4dd87d508de041c085c10b283606b2085c08d09e2008c4598046820f187c0e684f10d26506c0df82c10c72144c12d90830da502664ea808913420d4404684f1138e27642d589bb01764a240c291dc811b023415e89d90132276c340810a8133023415e89d923f24abc04789d4811b02244d0808d138e025c04c8251208a041c4ea834920fe0bdc4dd87d5014246f2083c08913423a940464099811a02640448ea51341026604489a1011a27541a489d9138e008c0238ea113760e1c2488b14811b025c4ec8023008e258c0468107111e0b8404c410793b2008c083882b0d36188c04741078046011c08381fa821747e44ea41078046011c04b8099804a041a046c09713b20264012888f011a0e2c34c408d8046011c4ec8963012e009444784a5011902660118b15012e07bc41586810cde1a1c33f409783ea04ac04489a10046025c4ed8681021620ac8328f210d1a2c540b8849b07e2337204bc9d9011226843ad86af01323cbc04b89d481333b9c0fa812b0132256c01180472416075c2af89c683eb022410e89a0825702244d0821d03ea02244d08023008e04ac0ff81ad0402047c88b8986840302244d088a90256008c023882b070d07fe09580232172011a0fcc4f108ca44920fac2510217008c0238387004602244d08131043a042a0f7c023070e011a0e0c46f037b2a4431c41958d0227544dd867501461a34927819a832319d4051415f8a06029a095c0230262042e2d98b1481871bd41af86f90127119c9368934812304c400c40898122276c04989d52756258c4ec80890d4e2d02057d04f283a1d22044c0930111025e4a4904e812b0af434b4093a97a06b404889db13b23a1c4c383731762023a048c681297a06b400780898046011c2188088811f19bc051408d8d022752044c9bb13aa276404485ab138d02264ea89d906fe187c053882b13ba0e1a042cb0913fa029452e4081ab7624aa017cfc1005d017e137811e805f47ec017404da0e204ea017c02f009a215402f884d010a4834345886680bf017c8fd804d005e024c04a885307de215202fc085009a017c040808d1132022448d408da40647ec42c408180be02140408a0f128102060408085011a283c04b809523f23cbc494408d8ea21d4c48f4081810a013404087512a91020604287230e1a025c04a92011dd21a6c491861b0cee1c2c1b68877241219ac476813b13ea241202fc0852876017c026954880bf013444c91fb10c90136026894500be01360178089009a00940268023011a02044398f4710e102364588f47110d020604085f10d1602349d588ba811b523c38e808e810317a40ee85e9015e1c8c0488095011a387c21380811c3a366c2e1408d82160234061410b881a434a061c8a508122282046c091012a0232057c04d0e1a1c8c954408f8cf2248a046c3cf1c390206048809507a23872026c081011a013404781c31c26024c04a80911c1e0b3416580af0046023c91d81c31c26024c04a80911c1e0b341658ddb01864f5c9fc9212818743e40ac84ff1fe902be91d870d02fa099c27d84fd009a484c0fc892b241e1c8c8199341228e07d4091885c811b008c05780810d4e283c06181bd0fb6023c04b8091063a04ac0858e3b011a392a085c0af010213f4085412b8126025445c92070cf9042e0478a0f01860704386872322424862061c093012202547098e0f1f36535470a8e110e8e1d14061808d8d5e023446740c39172523c46540af941e02040498091012a07bc09580c31c1e53540578e108187283c0f7812b0102025c0488095037a0644710921f1c7602be0619203011b102445d4081941e020405d815f011a233c479810b0cc615840578405081a102445693531175042e0af808d012e250489d8194815f07fc0578093012e02547608eb31d760c8408592130aa60814907408d8176) (q (ReplayFast.packedGroup 6 0x1bfc3818d331946000c6a38101007e132400c87330cf61dcc6a687ed27fa353c8c583b51a86040c7558d2b1d4e0e646759059020d040e651802b1a6604044238d4881331c3c38684e1013103b601f803d1a1503a65e486af178d037e9d38cda80c33f0400a402b85420adc015834303ce19ec00c80df01d203cc25f80ed056a018206fc02b01be4b6479d40df83ce19ec00c82b7027600ac06f819707ba088c83481031a95037e0f3867b005608440fc40798e7a1c3438887410e2605c40a4402b83ce19d411287030e1a01e415a80df022e09748e1802a82070aac3248ca30006342408184cd210a351c3b9865920ce4d3c6a840df83ce19ec00c82b7056a352c06f8ca280f301e411281f7067a10b203cc2b5044a01e46a1870d1f824e2411b82490462089a124c70f0e1a0a4211bc70d0e2210345f542318cf6079a113c70f0e221c4c00c846d1a8a20e411395d3020d089e3818225216d01e67e0870d1a861c3c39e874117164e245c0807911062e22112c2270326079c3818224844f1bfc381822706360c6485a42278276079c38187110e26044c149867b27be006411882271af603dc25f82b5056e0182118c70f0e221d0408b80ed01d216342cb40ed8e021bfc076881e844b0ad431b41f98e1a0ad40ad41e79f821c3409d82b50d7e3a746a841a58262041a0c0c6b50301061e64186af190906063588c8882770adc09d414991ca07f209dc2b519461bac3468d4b0032037e26b8d4c80c3328c026cd4b099a351a015c27b1a85006600c80df0cd6037c319802b00460e5c026806115ed037e09d80190d16198c06f804d03020524a198a851682308a06fc0190046013433c8af6805705240268b5500564c6c5e9404d8056192406f86631206013415e8141030e2d5c7d48bd4809b013432489030cc6060400c86850276498ca1186d0830f037c3318187034a2f54a388b9d06e61924481871d0e961014324890300321c941cb871d079e018413f83b4834b061c32480df1206198c1cb871d0c461a5c3a4874b061a07c4030832725be2c0c36880691cfa414411841878c92037c48180230e3a19f49cb82790e950136026813b03ce21d40d2801926361a2c33181870d621b4448a86b306660894208905103f1079e09d8ce9034a008c52880190d1627a433141a5803206943aa871d07be1a2c0f3866284031ac438e874b0d9e1d240f883270da20c4410041a594ee013409d802319d22b7a0c3c61d0d621c74326854326c9060600c81a50046061c015818115be1a9c9d58a50830f060457781870d4a19f4093813a830f1b2ca7c8018830306040c3802b049200640d2818727562a1c11b8e8714c108de0c393ab150e1abc00c8725079e19e4542871d28e208dc5384249a86629da0c3c019141e1a9c33181870492301460b86791d121d82124c61f0032283c33186a70d5e09248278679180643ec84a42498032283c33181278d5e187c0934187803227c400c8a0f0cc61a9c0158187169a30147438bca830f061c00c8a0f0c3e18d491386630c3e00ac31a844308de3a1c5a7418780562d5c98d8bd48303013409d41498cf2006206fc68b0031013634280188057515400ccfc101be00ac00c8148805700ac3318b8d185600645ec8ba1030204ec0268b5b06e650bc15e915107f50606026837f0c660602026c01917b200ac3318e871855006603a8afd0032288c0c38a8b0492304c02686330286445c1278b5a849300ac0c38a8b00ea2bf400c8a23049204ec1278b5b222e4bac9248131002a09449168223180e0394aaf9324849f01d41cb8180849301d457e818728662a2a0c3cc2b0032288c015866300ea2bf40c38ba12772304c357958f00522d6a0c3c019144601d457e802b0cc61abc1279267005205ec15e8b15109d006610e8019174200941249212803300ac331807515fa006454581871856023e3fa808e830f061c5454019985601d457e836307ce00ac331821d0706428c09882510032094c95883c7009e066a129c66f1d4a1e440514187908204ea015c0df0056061c5ba802b15161a0409d8259254d061e3408a2300562a2c09d907114c6304a015c0df005630ac5d086a1214609441a6867505f2028c46b818680570dfc61586810276094c5ec802b038652342f8885b16b60dcc231402b98561a04129813b0056301c51186e9014e304a129c13b0056301c83285ab182500ae0078ba12562008c57e83630052304c85c86ed214604c40158a22849317c42ff86010492198c12a8253144509560e180530432483a129c07515fa4d9405192f3049f2d6c88b8a13026216cc609424980ea2bf4475800f0d02419460381450276304c3748a22848f03f41718334848b284c5c4424385463532109c5cf042509061118014847f428c5e3423b9786096456e405990f2016211cd4732239081e11c82070cf22f9a11bd399148108c6082853903f1081e7e08beb040e510a112c71d0d62187493188d10c9d081e1128be90d62081c1188238840f08941038be8846327c41128be9168608dc5e6823b17ce08c45f5870d047e2f9412087530d624c145ed8fc314f2008ca238ae0848308dc5e6822517d2001c11d864317cd08fe118868517d508ee33c82399f822faa11bc68f17d608c69728b42844b19d45f3868b054e2faa109c5d5000d082e1e685c6840f) (ReplayFast.packedGroup 6 0x332a01bc013005634ec6508fd90e1a00dc0268d3303620182026c02b19ae021c69e4037806e1dd43c0802b009a335c0cf8d3c809b065c015870f0e221c4c9eb8171039a013465e8039230202a469a85032a1501360cb87110e2607840b8403780561c3c3888713006e34d402691c7208601ec03f8d07197a00ec0cb8cd71a66025c9eb81710176542a026c02b09ae34f2021c01300860a8c6a5404385460a6c01581f100861c3c3868691098634cc684804d0d7e3542032c70d0e1e323438887410e2654944498d450a62107a021c1f10026197c021404d807a1c3438986cd02ee0c24387871126da1ccc12c877d191a31844058717246a15c2021c67b0546013400c40138dfe44b400984c3008602640328d1309ce13846af814900d6090c692406b9ace1bfc037806b1ae9019603280130986010c04c80fb021a139c076814f02ba01f401587ed20ce079404080fc83cb340c7a58d0481fb34dc68c8d35089a03f2040cd7101023ab468e414f8132004c021806501f6043427380ed029e057608a8df6829f053c03ec77309861ccc03e414f89ce130c3f6815d029e34b47568d2e82bb130c6868ead1a15053e3f687cd098600ac0a78d371d5a34d20a7c4c30dfe040418181cf05ba01ec1f3877b0fba0cd421884250b890436270801281f7004c270804301f61bfc2e286491f82021c021870d1d3a339c8668d5081f7192437f806ba31616fa032c01309c2019437f854d0b7d019600984e109ce026402184c30cf645a465981f101f5004e021809900561c3c38680190d2219240328ca1195e326c0358ca7098e32a42a586590cbe32cc64e8d712b2e1f0c64a87fb021a17742cb8cab0a06004c6fb8c9e80d7326c657802b19420064387870d0e221d0424d85230a06163417f8c9502160b8c8ea85750b0e055c3c1820f0f8a03dc6b8832519390196387870d01321a44324801900d6019468984d51a16045c02e95d880cb1c3c386809900561a44324806b0cbe19640218065029e045cad5805d010e000466b414f8032010c387870d01321a44324806b0cb2197c03284d503fe34746b890670ee607da032c54b00ca00ac69e8d751a4a0404184815d2b2e1f0c3e28ccb0ff604342ee95ab0b2e35b46af85030026150469881fb03ca363a035c01900561c3c388814f03f201aa0f8c2a3194502060158d371ae2347a021c0810cf6010a068c1b100d901f6261802b0e2601ec03e80d1032e067c0368cd68293130c324802b195e34f46b384e7007a04046af807b089a1dcc3f69067095615146ba865b1a4a03f611a934a808705240408649013200ac38787110032053c0218caf00d734f46b384c91abe126c2918ccb1a9a565c1518d248087006404c802b0e1e1c440fc8ca1194a32a4183806b098e329c24d85150a46140c6558c950a7a010c07e82e3141607c47f08cb083f30064015870f0e1a1c443a084d5099e356469b849b0a46140c17f8cc505c6098c0cb8156829f326c68684cf1a25052604c870f0e22138400c81491936344c26a8d0b08ae451caec414981021c3c27080190cbe19642a586490e2205240a78597093604340fc81ff8056328426a8d34829f0064040864900561c3c388814f1942350468c84d5269e34d4833852308ae451c3b98cbd10ae335a0a7c50301020064324870f0e22053c25e80870002451c0fcc1f909aa3274acb8c9480033354acb800083f33474acb8cc2829f00ac04c835500321774ad5814f1a3a135464e414f8c9208d467787c320ce1fec3b981f7194e32946598cab089e150427a8fc10e1a1c440a785a70ba2325c1c590f3034e32620fbc70d0e221354ac28d630bb617440f3c14f18d90526015808109c2196432f8649195e34f46ab8d751a4a0404183934f2b2e1f148288ccb0bba35b42a081ff040635cc2dc8cf08217006438882132b65020604086ff0e1e1c341a2869081f7329c6548c9b00de3272068c02b020203ec65e4081a5b21c34387869109c2130c04c814901da00ac39e892b0c264e3428180d11a6a34dc6508d3d03ce335c0858cbd01f6410c864808083cf067c44640d18e1e1c3434884e10132052407681e701a234320f3c099029203b4387870d0d22130c0fb810100f61dd43c0892b0c264e3428184e10e7a47540fc81e7198907e604c814901da03420fbc70f0e1a1a442708099029203b40688ca881db03b4653804b193503464958613271a140c386870f0d22130c0a480990e7a034464d8d0b1a26040403d87750f021eecac88cd3010232e4085c1f920810206309892b0056209c054810b039a0c7c04081b1057503464958613271a140c18081490be2026439e80d103ee079e0f381f98c2624ac05d8081254a3f720f3c6130be215747e0870d0e1e028c0f3860b18ed079e386871303cd07de281870d0e1e1a44261809900561d0438982ff19863254226810100f61dd43dd84731f82028c0f3d36515350346388870d0e1e1a44261802b0e82028417191d521020bfc3c18777208632bc4b0842919460f3406841498e1e1c3427386908277021c6574099855e026208bc70f0e22136c8a4409981323514651871109ce280400c8d47099e3532081c30520aa1cca04cc09919460a6c001810309c2006426a8d4c820700ac69981011aa21c3c38086ff0e1a443c6a384c31ed90266015829b0132))) (q (ReplayFast.packedGroup 6 0x16e46788309007e353415782a31a26349411a882d217e077467f403780321c3c38687110e6a033a008c0190e1e1c440088036807300643878711006f126c01b4011803200dc6b3870f0e2220e400c84cd0a06004c0158d6f1a7a145429181011ada332c01c80112aa241b40e6893080631bfc01885be806f34041ed4031808a013400c803d007600dc009870f0e22152c01885850b22126c02c84d50dfe1c4438985c3010e06ac66e93d710f5016636e86ff1aea170c0d581cb00d900c600980370076013402c86dd007a016c6ba80450a96019401886ff0b8606ac853806d8e8e355a02dc0190dfe1c3438884d5137a021c02d85c280cb19d4260405b834e337202cc05b009a00dc00986cb00561c3c38887410936148c22b85030b1a451c43c80592bb6042c66590810602527202dc04d003200ec01b855d002600ac38787111a7a133c0ff8d370936115c5008a350b0a016408540459ae600ac69f804d003200ec01b80130e1e1c4426a84cf1ac235a424d85231402140c2c28ccd008a3452026c6ff0b7e138401b403d802600dc01d803d26e101160c680ee807b00f42c0858b022a1bfc4bb85be807b1c3c3868711003201140ad8585093600f46a640458e7a1d040d181a503f9010e17185d8807b13546a2403b8dfe170c01b803b195e00ac65080130e1a1c443a08713010e325c091940520d6325417f8c9b05c625840ab858b003100ee65181a72b9e32ba01bc03b006e32ba01dc0371ade004c00d802b00261cf43a086ef006e1bfc269803b1abd00de37f8b31006e004c656873d00561d0437786ff0d1a00646ae803b830616fa01bc73d0c3200dc64c8ca30356004c3868711018d00de00984d700371a3400c40138dfe01b401d81ab0b8601b401d81ab03620f741e6819700b600ac00980451fb200dc021801b010e35bc6928cf10d9a35d49d391411aad006e0158fd919aa006c668914101bd00ee0368045009a00dc02180130e1a1c44389803d1a4600ec670817100ca07340f08d112752332201dc0370026010c01e8d23060a01b401580451fb2013438687110e2600ec03d87730ef60abc3d787dd1a2204941cb81b311ca10c421e81cd048e355466481dd19fa04740f481b880d719ec00c406580563f6438787110e2605c404b81cd03c20b6c0358cc8807b013400c867b006e016c366806d0056004c0228fd9009a0064021870d055e00f403d87730ef6419c3ee86bf1a4e345c1828235024a0e5c0d98431087a091c032801b010e35d2036c05b0056004c0228fd9009a006401b80430e1e1c4438982bb0cf601bc03687750f0201e40e6810720d607844018cbf05b65592036c013008600dc026804500b600ac15d80190cf601bc7ec873d0e821c4c821807b197e00ec03681fc80df00ac7ec873d032e01fc04084491a961b346a8918b00de179a040c77b0fba09440158fd901021c343898003060a0cd405480bb054e2bb205dc70f0e1a1cc4a198bf481531c3404ccfc1014502063b9906704a21c3419780030102028c972828681030a9c38786ff0e061c34389843524c6101459383b524922e0203ecfc117f50196388871302e241640f08cb70312330202dc05b0056004c0228fd9009a006401b804300fa19ec032803d00f64db43bd83070fba10d419d403d8e2600ec01c803d19a6034465c40658e1e1c3438982db01023f046468a9b00c90206386871302ee1c3c6818259191a0a9c642407d855e016a035c039250a410a032c70d0e2605dc3878c8d00ca01aca23810280d700ec73d40658e1e1c349318c8c80b71c3438981770056004c0228fd9009a00dc021870f0576000c182805b032e01fc3bd87dd066e0b6c7e08c8d00ca08cca23960e80b71cf43a0805b03fa3f048d8405b8e1e1c44389805b02e605c440181e105b604ac65f40458276325c02281b11945011609d8c9700d6329c0098cad0e221c4c0b88045196614ec040850b013101160268013195a010c0358ca700fa04ec64b87110e2605c40228cb11946006437f87030e1a02a465782750cf616e410e918b077a457a054c013195a01ac653807d0276325c388871302e20734654814b0133078464a4081994604ec64b807d006e010c64e8305002632b4082804d0e1e1c44a82856d05b6201c40480970f8a1f7464d833911a210c41cb915e808b073429c81e1192a142c02285ba80fb013400c8037002632b433d86cd0d7e32ca037c02b0e7a4a1c224406ba226010c026801900560aec26e806b195e0064389808701a2325a035ccaf0086326c64e80370dfe325412f88d1072e516cae7404d806e010c009870f0e1a130c0268cad193a01ac653806f19361a4411a864919de565c3e58c950fee56ac35e8ca9195614dc094406f809a444a035c013009a32b42688cae809b004c026806b1aba35ba035c013009a130c03582af1a9501ae387870d00261a44324806b1aca010c69180371a2235c4acb87cb19921fdc35e959b1ad501ae38787110936004c0218d23006e1d0422b95ab10f256646648d110c92565a026c4c3006e010c387871109a613340268d1d1a3e126cad58a010306140c65d8d031a4e0c243669080809b1334269804d055e35143888a011a8d013601b84d709861c3c38686911a26192426684d709a6130c6b887c30f02357c38787110936140c8ea8d672b56) (q (ReplayFast.packedGroup 6 0x3f0443e41cb9f8225320dccfc1172d06de7e08bee83573f0461b41a79f822d8a0d2cfc11525067e7e08b0883333f0462741959f822f820c8cfc118a106367e088f483133f0451541879f8229320c2cfc113d5060e7e08aec83033f0456e41799f822b320b3cfc1192505767e08b8882b73f045a541579f822dba0a9cfc1153d053e7e08ab882973f0455441499f8229f20a2cfc116f104ee7e08ba8826f3f0453a41339f822f22095cfc1167d04a67e08bb482473f04461411f9f8222f208ecfc114dd045e7e08a18821b3f0450a41079f822972078cfc113f903467e08a0881473f04637402b9f82243200ac9511f8200ac086811d0252028c00a8a4b026e445c09140a39f8204a408e8a4b022e016c08680a318da034462780f10dd219f2078c36d07a903467e080a318da04a408b805b021a00ac35380d118fe041c08f847a81473f04086802b128e419464980f1189e034481c8c7f0032190c0518179265103c67e092410cfa00ac83281970252045c02d810d023e088c5c48c7f06c204ac0788fc11926159408b805b00560b6c218801908d6190c89986d5260a13e418494a109b104ae1c28131289216d2094cfc10252094408b944b00b504a608e825112a204967e08c6d15b2292a091c11f171104767e0810d0056251c0a24117821a00ac0ca810d022e3f04525802b00460d2402f92fd04de3a94337867d171239d47db92eb03220aea08bcfc10056043408e867d0246045c9ab41239f82099c09895950e590476099848900e9045e015805f021b3f0408681170046047433e4117842a3f040868c6d178e00548768950821b3f040158bc7005240945c4402b9f82008c33e8ab70056016c12c8117047d00ae015821d021900ae3408fc118fe324c33780a30c8600aa086cfc1022e008c33e810d023b1cb485c8bc6821b1a047e0810d1496045c55b8c9327c6313c052822318fe47f42789414821b3f045258117178e008c33e83630219045e0118fc1022e292c4308b890cfa085400a9419222e157c63641179f82045c63f8861171219f47e092eb0481045e43089511f82180c0128a4b022e31b47e08244822f3f045c483610c0600945258ab7022e324c2d98131070a096402d93e3189e4afc2d841179f8228c4627855f28550436428801482173f04a5e8bc6820f00649c3957482073f045c486af171504067e08ab90d5e2ada07ed381132d015602a817681f706040c340ef86e601b2076c1850031037e2348018815311b4035405b8152016c5228bc301be44dc06f80a917864ee463140a9804602a2064d151234d02f6a04868d07e102a602d80ed17ea291459380a9002a04dc88b9031170102a602d8a45164e03b45fa80a918c6050c0bd80bc81532c9c2d9862102620544497911707062e041af80a90191039e07080e68193032405140ed81be03bc02d8a4501da445c01d8b8081db016c07640efa97a2f0a02dc05b01fa2fd202dc0ef043a016a077c023042a0054593804f18c604f407781c301f3484ca0d80530432102a02dc05b004a2f0a02dcc7700b640945c0405b80b6275407c80fb0b65016e55883e71d8a2c9c1b190a3042a2fd4493805b086503f621a84050862249c2068e6f170103ee098816921722c9a07ccc630046513c59340efa1722f0a076ca450262050c2d98c6281bf008c59340d18d4e01e2067c2ad09de0062048d0a321720944048400180020bca063c0010bf903160008d96817700049a140a98002488204bc001115d02360008d8c811700043e740878002543a040c001290d01fe000933680f70004512407980023f42037c0010e8501b6000870a80cb1afc7e081b3053d016e16e947680b300044f2843680ab1abc33e40518bae0062026c0b70a59006e235801a808b1bd43a540438ac6006201fc46d003500f62368018807710d402881d2806f10d401b85671aa500e61fd83ff06be06d407c8380806f1a3c00c403180023f0a015c6870031004e237863880230d2c314862b0932054a000c0010e2200ac0b3800100260042015c0010572041a008c0110002400408340138dfe13942e2401185720002004c4d100310006000868d0025000601580010012006400884cf09ae004c01c85851ac900ae004801900220004009802b0c2600c2015c02b0e7a1d0401b40018012006400884cf0062004c01586ff0e7a1d0401d85c5000200de37781831ab90006018808b0012006400886ff0e2200c4267803b0b8a153404384d5005600dc66e8cd70a46458450095070c920004aed4037801200640088031099e00ec26a86ff0e221c342e280870e1e03143898af3137a39ec4cb8037022e06c46a2403b810e1c4438689bd0b72337c0d38d468023004401886130012021c64b8ca30e1a1c440d889bc806f00ac3a08055127d00460048019002600ac39e87410dde32b426584d11952060c6534009995e00c4015870f0e2200440048d3d1abe126cad584570b72140c665914710f233c467180431a2500260158d3d0022004c1108031002200642698d6f002600dc2dc8cf10dba35d418485890a06040401f86cb0e221c4c6b6844f007610c400494bf21aa065c0cc93d7011900262a080310aae004c36586490cbe06dc6928693001234c446e8d56807700c4008801909a635bc00980370dba35d46b68541089e11943a0852f0202) (ReplayFast.packedGroup 6 0xc6ca7342898b2604647bb82691edd0a1e3448751107a25c210dd2d9043509fe513861d0c3e16cc0608131005219e433e8e7b1565086eabe84dd0ded08664f880c084170054998805a840b0f1c00241e39082016a0dec1bd0131070e0ef8060837b0054141814080231c240084173842a01820a3c12f2502035a00dc01b037904460118182812b003c04a808b028e04741b980150046041c5d88099041655cc030811102a605669c9867b04b5051e00780952636052207cc05b0cde1a1c04c8043160502ee0078b74812b0874045c00f004901be03e931b121d003e0e1800e80a70264141903c801f17a4007821d004201bc10d805280df0ffc16589390bf217a2029c00f043a014c2fc88dd0409014e0a3800f80de1a9c045800f0eba111c2e5805280df025402d80150c3e070c03781650bda13c4503406f838603e40e180210eba01bc05d83ff1d5e0ff416582ef06f6078c2f685e927f2154c00f90f9009e05ca05dc1c3040a0b3417783f303c6389c2f6801509e244ec04c872901764fe428094d128e605647fa4205802a070c20087070e120dcc2f685e909e25004102914122760c9433380988413008c02b40538412070c02982190d6e03dc27d8924840b10041ff820524d50256340809524263cbc30a875c841f19bc1414095846e1a043248283002a188c04a8ea482e306dc98d8144828f00c40e186150bd10296137946f008a08740a38171041e09fc05281d884ff09bc430828682570f1c095420fa8de08742fb8023010905c6a37821d0bee008c042946f008a05c413f828882e351bc10e8023008a17dc030826f078e001414882830d7e39ac107817085232184011826f070e42e409b866f044d0a261378290814b445c08e80a5034d051ea37802301e201141378147021a2184144414784de42e2022d46f0eb60a740a38417080a008c02b808704de42e41c180e900890a76a37802300ae021c137829ba22e0e0c0958297921e1be41af86f501260052081c1031b261d22148c387115202c2146c0550e910a2688b80d0850f42e409b813b2856043213fc26f222d09f601e805a825704ac1c1427ba172048a13cd365121d09d6993805a80d701ac22f426fa8de008c2af821d04dd09ce0bb8043033d09c61e38178829b1234acf40ef8e5603ba042c26d0306015c078814d010a076409885b304df088c472414d84da060c918826d0306088c3ad857f04de37ec1ca8729029909be07888e52879029e02a80a684db52f40c0826d1b0e07aa136c0572756041a00cc4c5003109ae2b4801884d3132c00c4265899a0062131c4cf00310986269801884bb135400c425b8ba2006211cc56700310896263801882eb135c00c40e78b920062057d30b0471027e342822480ff01740ba402d805a027a00ec01d01cd0016011800480d718cc1b7405780ae05dc03f818100ae05dc04394bd0305015e02b805b0d96005402a806b01321c74057406b80d61b2c02a805700b6005482784f1260a4cc4582819f08ca157489242578cf60262038d26f02f1015e34081770cde015c00a8099033e01c40978abf23a5095692591d680af0054340825500ae060c133817704ae3a1c0bc929301e22394a5e803b0301095e133956684ab1a040bb801504aa08940c142558d0210c43ae912e841f1cac0a640a7841e00540538015041e19bc120410b8cde016a053c0550282026203fc07f0d02016c00a800f014e042c2d580d680ff506c00a84f1227601fa129d117034d092688b819e827304c409c932d00c1029e0538248849f494400c40a78312029c0d38a05142606aa053c373014e016c00a8125a72e273404c40a78312029c93382bd002a0494043943f0321049600a861f034a09641c38ad90c7204c4aaf81aa814f062405381ab14d206d49a984050249029e3198a63014e0692124c023033d091e0ab84130251091601f93268487493c00c4241a85e016a095c36306c204aa11dc1790302041c8a5818283f7445c08e4199833e09640d241678ac200620b2c4050cea0264964801482bf1a0402d415d886a081a092c4350329046e24d8f6282171a04060c0151442016a04fc033013d01fe33a8098802b030400a868102cd005608580c10d4a01fc00a86cb02ca0a32060c015018201fc08d8199021600c40b2875c8183046c0cc810b00fe0304014815c8237042c03f801502bd042e0858167213600549d587a68217426c011823f0cf9030600a87a710b617c400785e911d24eea03fcc7502164ef403f823b02b901fe011867d0482426c63a801502164ef43d386ed06be049412881fb03a6030403f81b50235090663a801502161e9c9de80230cfa41c4120805a8217090c00a810b0f4d090e121815d002a4c6c3d342439cde101400a84350f4d090634093ab02cd08fe340943300b508ee5098950846f19bc04c423387120182118cfc1147d079e7e081e680b73f0402d40bd9f8202f2074cfc101d1089e7e0823a811f3f0404742259f82094a042cfc10109066e7e0819a81b73f0406d40899f8202220b7cfc102dd02c67e080b082233f0408840179f82005a110cfc112a9084e7e0858284233f04360420f9f824caa101cfc10e7507fe7e08a9a83fb3f0438241fb9f821cb20fccfc1123907de7e090fc81cb3f0407241f19f82107a0f2cfc12a3907867e0889e83bb)))) (q (q (ReplayFast.packedGroup 6 0x23402b800102ca440c01381712a32001c1b99353272e1ba4a0483fb0392071c04c8ae308ca0b2c3e480c6804f003c02b8165004e045c172931b289e08cc0684027801e016c00a80570c3e059402c80652636182430785f1004e00aa032c20703ca4e4a02cc015001e023402b8059040e07945e785cd00c201942cf8099097255f488b815a80cb17c4013c02714d206d42f74059802a015c30f931b00b217c401385ef036a29a48808157244a018202cc1650b3e182c04c802b007719ec073402b80ae0b6c015815706e64d4c01d8439086a0fec0da813f060e104415e81d522121a6a014c00100b20054011802880c740f43a580990de602a42d6405980b20054016805b001e0dcc30f846701260af437a840107f606d4202815d086a045c37680570272074a02cc00f030e01f4037802300ae00040fc803a805b01641044029805200b202cc68106fe005402c8373024901660148015000200b605182071d0e055a014c00f00ae02740a19117052e0e0a00dc045002702ec0008029005a016400d80130d3e01e4031868100ca016a031c68100b6000408e80d120e2055a009c0590d02016c016802906fe0004009806300ca036c0ab80b108de0e1437c863880cb0d8498d837f0292079497d406386fe069c0cc92488027016400d802d00520dfc13780810d020004009818502a6284c08e401380b6000412c80630df20d84009815680c7016c12c826f0709006e02c802d005200040318065017a1a0402d80750182054c12c801a818311bc0e0825903fa052c346824e80eb0dfc03a8248817b016403d806280cb03440ab806500f6069a032c6b90239018e000802906fe00b403180db01a2056c288811c80c70164014800106c2018c0fe942902bd018e88b802880b30164016890f000200a40fc9116805b0164014837f000200b40fe823f042500b6395889106e601640148001005a052403280bd00c6454491540bd800200a402c872b112200b40a98185029e1a0487180bc80cb054c0a783cd00c24e4c346825a80c701840a981dd029625840d08063086a10e430793ff03da103c29c81be805b016401480650d0200b2032c1870a2201f202cc0c100b201941b986cb00520dfc00a80c91cf6016c10783871556213a064c00111ca07940c783cd298635f2060c86100c90276068931b022d01c61ee80a480cb01c40328014810b19bc34380e5009d0166365810100b101c6038801480eb06ac0a1818880e300a4000837f01b61abc93785f100e202642f384f1209e042a038d31f09e252149b2406581860e0c0144059802a00a4000815303fa016404c81fb030a07741f386ed271e0e1c0a0836506ce012c15e931f24ce113c0a481ef0fa243140e7830d08650166000802903fa054c02c811d06e60a4c9ef815900c10166000802903fa445a014c023005100d62f885ea805300a433a800101ae0264340824500b500a60bb802901e200d4137808503a617c40da942d00e2005201ac029025e00d42f8817700b2183c11c8a4f002a179c9df809880b317c4000817701ae039c3028a4f009f2c0c04c40358002035c3049281051a05ec38f81788053060c13685f110b605e41b980c9000209b42f880d700c24ffc2fb812e804350c402d401d829e08e40a540118536015a000c5b10042119410585b30b62191434093e3003a0d7c010800100b204c4008951b0be20e0c011817910b6060a00ec059005200747f08fce803b008402c8627013204c4014801d006a058c1398029013a008400885f1222e09e201ac04f000200842d88059026200a4008929d004603fc13985f1222e040a00ec00100b200a40108011003a01840d980ee803b008431381b10231000602c801d2a3600a42d884850e0e535c000848529690076010802900b20194030822301ca164c2d8848502a205840278075041a087c06980d501824b6407b8035003a478ca5a40c18ab6155c14180c081ab00a404ecff10bcd01d6014900080cb065c0528021005201d40728131002205bc028860e809f00840278011002a0354032868102d204c404e823a82330a0c5834065804200a4340806525b2551407285932042018402c85b101de1904222920881df3a5c7ba819d20023712032d021014a0084810868101aa0044337806481ab008405d40c19f4e37941318fb28103094c0cf407f8cde01b615e81bc80b3004482c402d9cf6016a014c67b0d0e16c4010809908ca09d4010c5b30d0a1c8c008868f004225742d881190b620044391802112ba1a3c01485c322b203cc33c9160805303540088723004225743478920804319e4810868f00461c8c010802d0346535a010c68f0d0a1c8c2d881192871004602c868500b20044912957d0aae16c4246866f22c1004602c85b10926123403080110e5600a405283c7040a4edc010814d01ca3c74108828f0c7a0202010c2d504960b5a008c6210b6608b40368059004605b4014807f01de0084008407f80b2008c09885b1090a01fc90a409da17204dc0dc93ab026501fe13d81e080db16cc03f8059031e3adc395806d06be04c401186f70706078203fc68700b3008c06085b1043601644f8945521d101662d980c10b62086c03f802900ba055410c802504fe51543958059050e1a3c1e786790d7e03ec7bd8289090202747ea88e70516064c72894a90856) (q (ReplayFast.packedGroup 6 0x512005c013000a00540618203281e002a00fc2db0026007c013c0110252003c56c810c803f004400e8049000a0dfc1138687004d007600e801680230d8c0088383001e005c13782308023003c1bf801111ca42e2008c3e7003e00441238157006a42aa008c005002200a40a9401f8022001400793b9030a007c014d0b9214604c412c94e500b6009e11c802a803f003c00893b907ce007c00a4011800a0044353802700b600a433d80990d5a0052014c05b000a1b2c11c80ed03ce1b3a013c0050cde1a1c04c82391605004600286030d96021402d801705b60014218801103560634076820104ad0046002805b0aca1b3c00286cb0506079c33d80ec801f001400b8011043a003c0138049024604a4014826725fa008405a802d0c0e17c42f394d10d0e0952016c5cd02e500a6008800f004e04a400b821d0092001402d80290276008458180990076181c2f8931708de208a014c011001e009c094801706924a241288215288a0182013c0110122005c10e8215000a1b2c03090ed000e079c3b081aa8023005c008801d84460292008c011005600540148027000a1b2c008808f003900ae337804f000900a60138005011604a402480e70472183a013c6870021008602485650275004601080bb00b6096409b8153002e43b40b94005802e004404380270052022c002802b02a60194094402b800a00ac0148017027a05ca002c005002e008c13880270052022c0118181002e0044043803f020d00ae0088023004e00a40458005002e021c0168107030200ac1e4803f02f100ae0118011004e00b406b8017028e16bc90e807b03ee016a014c023002e00140158023002e00440438027000a004c0168181020e03c4097803f02f20f240a381d30052182201fc41300b100b60088017010e004c095800480570f744724027800a01c400b40058022005c00280610d1a1a0401580270446016c01e8023002e004404380fd15e500ae0088017010e008c02d80d72866054a013c0110d1a1a04015805a803f03440c2930d0219004600f80130086243c05d81cb00160944011801102ed007e0f58133014600b40998027003e02440f5401f803e016c099802302ee07fc851401f804e099c3378099003e005201ad0a9005306d4a3040278322028c00a802700b63a84014802303fd00a601180290146009c02d81f1002e05dc0ef804500c219ec1ee819a8053064400a80a3004e016c750825103e2005c04c828300a605040118349080a0af40bb9537254a070a013c015002e009c03f8ea4804f08dc00fc14f1bd20afc01a4017804e007c0f5803f002e009c00f81f9217200a4099403f804e005c00f81eb03f242e401ac013026500ae01e85a8803f005c00f80230306079401f90b90371007e0138017003e00fc01a802b00460152015c02b08121d3c2f8802304d900d600a80350d5e050c1c380570812103c08f86ed281204d4ac0884f0df2012c34a844f150207d43da87d324f21bd490591b70e91015e3a586f50dd900d600a810d011210248598a830e9e06d42788034803f009c00f8129297a081a01fc027003f00a400940178046005402f8057012a005c00f94bd0275007e00f805b024e00fa00fc03f0d5e017c02b8095002e007c0cf813b034a0d8c3529477057a4fdc368401f8d5e007c367405f80ae025400b803f040e06540dc8023030643b4030801527e2085c0db405785b6004c02b8017032a00fc08881b92146096407c4057802a23fc01f40178046017c00b809100ad005e00a805f007e005c03180690c3e042a034c05f007e1abc9714063802a1fd404c4017802a009c080803f0176005c54184f1290a1d3a02fc0bb004e00fc02f8137017603a44e181b880bf099c02d803f00ee005201fc02700fa02eca5e81328057008c0c04027804e1a041054027804600fc0c180690292009c0dc802b007e01a40a4820700be018c0ca4069807e008c0c18069017601940dc4069804600fc0c182db040e045c9dc80130371019634081e280c711bc0af405f88ca099c1a3827c807f00fc02f94bd002604a202fc027007e52f4094403f8d0200fc02d405986d24b1c00a4043803600a2016d3b9030d00ae0f290b8803f1a1c021401ba5e60a6404392670506005415e805f0481004610993d48017002c0e38e58801700440708027067e0b2c83f800f05ee02fc00f841905f20fa478c80f5016601c40054011804e006c0118027002200ac1a4800b86e6009c0168379001e018c39f800b2aaa04b402c406385f20fe4aaa4059a54a08a2015c063003e00440078059001603dc05f84ff00560bda005c027002a002c02d806502120bda032c2bd07f24f0a031c349004d016600880270d4e00b427e85ed07f20d2417c402d80621a9c1bd8fb9013602e41a782fd09f600ae1fc85ec80171c2411e837906f63a9497e83f9001617b2008c0230056003c0138087002a2ec404c800104264bcc008402b804e015c0438015001e1abc015802d00b6187c3578027001e50bc15e809324ce0fec38f8405000208840318156805b453433686cf08ca08e4072951909265024003402b802a009c043843105b600ac02d86a5002a1abc368832d00da0be2015c0990c461abc4698e0725be0a04368909500d20c1416281050a6e1f640d687c5082a39f2013c023005a016c00a800f0052) (ReplayFast.packedGroup 6 0x54007800b004e0024003800524b60062003c013000200b40018007001200340488015001e004404c8f58800f037c0b38006802300f400f400588ca14a40be807f006a3e5a001c02d001a0244009800b005e000c00280271fc2152c7ae803f002100161348f5d0ab2155c765400380260004016802f001a01d404880150006001401380a304d205d48a480830065001600680f5001e005400980012b860a5424d802d0122153c2a58523015a01ec0024003801a03d4007801500260004ae18295000600b40178037004e019c896403f80f6170201bc00d002a004c000807504d205d40199001056201ec04184b722aa112c74a8e6501963b4a019cdc30aa200da017c00d005a01d40cb808d0122000407a8013002a003c7b18f592b86126c14a80030622021c39f802f0352371c019802700423dac2a8804d229100ce0098001002a126c006853300163f842918f79008238d2017c0670002004c00a8e991d0208d476b80c514024342010c26904ca371a006c0130016003401693a2802308941318dc0801b008400681970026003c0138033021e06a415b82b1054a000c0178ed71d3208d404280871d021cfc0088f58805f009c016802f0e7e01ba017c02f0016003c35f402f802609a4004800f00660a9400182b1056e00340d781a90106043c0108197002a0044017800122aa13047318f531d263b4422580ca805f028c18880a31d2a3dbc7328f31073207b429d802e802301846fb801105f20092010c00d00260054007800b004601c4949873f2746009c019810f00f606bc15b82b1054a0ecc2028df722d216cc17c843500ca008400480e70c76016a010d19b294e0112006c013001e002c0008067005a01bc9d1873f00fa009c006843b00420a94019c0331b8e09841328f6322c23daa019c00902ea09a46e091611b85008604f801300760284040807b007e0aec05080590026002c019802102fe0f4a01dc3b907660dcc044403380b2004c00a803f00f6028415d8dc702fe098408d400d8026002c01693a3004e027c02c800f013a000400a8077001a0a5401d90590115003601984c1001901de004802100ee272c99389c880ef08e407389c4807700ec4428059039a01dc7ac8079013608e44c2407780063d6475c8f7b1d32221418881e9024214ec32b81d707ce09ac047403b80ee00ea03cc1f303b601e4185402f820a00ba051cf5504d23d62006c0a3019e0ac400a80cf0572009c152800b0d7e006400682691eb9006635f8019001200d47d540a3802a570a040c001022a043c0718033002a570c067800f098101fe03f803d010100460089186814300440574005a6c2001204fc01126150276008883e8137004441d40998022210a04ac0111301024e3c680048123004406c408f80220712046c01126c5022e0089298811300448574087a5d20012042c4af000902060088b3a80ff004406e407d802243a203dc011206901e6008953e80ef004493f4075802251ca038d335000901be929800480db1ce4002406b8ea60012034c7250009019e391800480cb0044103406380222f7a030c011084d017e0088bf280b700445f64059802208aa02bc011133d01560088ae680a70044575405180222b92027c0111339012e0088b48809300445a34045802229ea021c3e3000900fe0088113015d00ee00891ca8073004455d8abc8037006c4f9402b807a4c9a013c0050d1e001433c8f75004e496c0158dc504ba3d848b080378aae179a015c005004e0004015868b01061a1401c9155007600dc7b0403b8ab21b1a01cc00501ea45843428f610d7e00de7bb803581f600f42034027800a3dd40158f6904c608946e28f61056e3ccc01a8685054a0ac459780031daa3dc401380371eae0ca41908f771e3a569c3258824804f00447ba82631b8a00ac013839703524a346d740279eea098c6e282b71e66000c01588d10f8e3ff401381a9035e3a5c74f8e66806f114c0d481af1d2e032c7334035800a3dd41318dc50d160adc7198f3305623b541528003046a097c0558b06805700147ba800f00563da413182251b8a3d849a38277056e38cc34582a5056206ec79980031daa09347bb402b800a004401580351b8a4d1c7729001106d00d60028011001e3dd412e8f6122c2038c0798ee5045d00b67728004805700440028ee5045500a6018806a804f001400980011dca3dd4010c25b00a2001a00dc0050042006c00a8b67079e1a2c772868f18c2001c11c8b0518bd008600d8021002a00440028207081a19e448a8c5c8043001434580050d0a318200dc023000a006c0038ee5079e0044103802126362b02010c011000a006c00382070cf21a2c25794332636019c5b48b6d248a187458181d90dfa425200fc011040e4c6c5b4824316b900761e780048037008c0058011040e007498d801a803b180c00e80050022081ca5e8435176610141b983cf245608aa00ec011000a00dc103401b8022081c5b68ac1275652f421a8a6508722cdc202832d00720af4a1f8b6a802f004c01e40158d0a0012009c68f00090046a2a8004801f19e4002400b8d160016000802300160014365800f0026029a007c2090017005c00f8011001604dc00e8005025200541a4809f00b6009ca1f8251057a0bdc83f80a1027600848de400b802e004c00d801d001e002c00395191426))) (q (ReplayFast.packedGroup 5 0x160078001004a0194001800900e200440259419009d000e0008015001a002401280130016000c0028b7f16da187401e92f711562d840188a6c800b000c0058025002a0024002800700be511c0188044800b00040048005000600640058013002a005c6308c47027a037c2d740178002000c005861d000e019497b8062800f009c9e540058006002c00d4003800a000c009801c800b00040018013004a00540068011001203ac4df8259264e00a44af4003800600140008065002600540068649003e005a002c019289a0022001c003000a00240138015004a00844e1800d2796001a010c001002a003403294190091006600580130032096c00d80130032096c00ec015001a004401580951229006e00680110066261200cc00100160034324806500322db420393ca803300040328003002a003400280179f522d9a004c00f0032000400b801300220054005804704b62c34589932700122c0a00cc001002e004c0e8801104b6011a00bc01700360034005800f004200e40308f3f0032007452c83311655007600d800d007200da00cc01b001a00e400c80611e0a007476f823500423cfc18280031b9e003c00582db234a1ee48338285004e1afc7cb401b8016003c00a800d002e006c562802d1f522c8200dc00f001a006c01a8b2b005e00de013903c803700040128013007a062c04b801a806b000400e80190042000c00a8017004a004c01a849b012e16a400d40359e8a37647868ee306620c1411a91a50f72419c9938284802f005c097806b0016014c0078055160629ac9b24017800200540288065002e00040328011008e173400a85a900a100ce98d8056805f01cc2068052804f003401386b50d62002c5c34027804e1ad44a8402d802a002c5924027a63600b401386b1002600f4019825b005d00ce2d7813d005f00440058056805b00040324027802a4c6c358800b00bd000e15c8002804b01b40014021856a000a00ec2af0005006615180028023010c001400d803a000a003c03114cd001630e8b03264e15742329095094e033a001c0150016004c00680f50002000c03880930e7e01d40028011000e0064010803302ea3dac8a4805d29c5006600980030016003404980271fc2489403a4007811a038c003816b004e3f842a480cd016e4d142f54011801a03d40018093000a000400980150016164c24d8027000f001c00481751b81001e7b182611b8d001603482a500f600ea001c00f00161afc0018465001a00b404680910002004c00a800f001600142a4854b0b2653dc01a8025000e01fc1128f8c800f00d4012807f1f2d0016001800d005a023404880010026) (q (ReplayFast.packedGroup 1 0x8c00a800f000e000c002800d26360002003c00d00220024001800713a650645bd400780220024001803d000e077c4c14007a6360012000c00116d1) (ReplayFast.packedGroup 0 0x26)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39357 : (runProg 6 (evenMask 217) (s39357,get4 s39357 0) p39357).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1.H4 := by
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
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
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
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
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4233 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h61 h63 h64 h80 h84 h94 h107 h108 h109 h110 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u43 := (R u107 Z2189 107)
  have u45 := (R u109 Z2295 109)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u105 := (R u121 (R u109 (R u107 Z2121 107) 109) 121)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3653 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s39357 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3670,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u71 Z748 71),Z4953,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5657,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u109 (R u107 Z2440 107) 109),Z6896,(R u109 (R u107 Z2440 107) 109),(R u109 (R u107 Z2440 107) 109)⟩⟩,⟨⟨(R u84 Z179 84),Z4247,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z935,Z5251,Z935,Z935⟩,⟨Z1743,Z5850,Z1743,Z1743⟩,⟨(R u116 (R u84 Z2705 84) 116),Z7208,(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩⟩,⟨⟨(R u7 Z340 7),Z4563,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1129,Z5366,Z1129,Z1129⟩,⟨(R Z1920 u117 117),Z6290,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2951 121),(R Z7596 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R Z515 u43 43),Z4807,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z5497,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2068,Z6726,Z2068,Z2068⟩,⟨Z3373,Z7771,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3823,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u80 Z802 80),(R Z4998 u117 117),(R u80 Z802 80),(R u80 Z802 80)⟩,⟨Z1590,Z5696,Z1590,Z1590⟩,⟨(R u57 Z2515 57),Z6976,(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨Z247,Z4315,Z247,Z247⟩,⟨(R u116 (R u84 Z1003 84) 116),Z5292,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1762,Z5986,Z1762,Z1762⟩,⟨(R u126 Z2813 126),Z7273,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u1 Z398 1),Z4666,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1169 71),Z5403,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1962,Z6426,Z1962,Z1962⟩,⟨(R u57 Z3033 57),(R Z7651 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R (R (R Z569 u16 16) u28 28) u140 140),Z4836,(R (R (R Z569 u16 16) u28 28) u140 140),(R (R (R Z569 u16 16) u28 28) u140 140)⟩,⟨Z1373,Z5530,Z1373,Z1373⟩,⟨(R u57 Z2093 57),Z6761,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3420,(R Z7812 u108 108),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4012,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z845 65),Z5042,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u80 Z1642 80),Z5736,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u116 Z2598 116),Z7008,(R u116 Z2598 116),(R u116 Z2598 116)⟩⟩,⟨⟨Z296,Z4415,Z296,Z296⟩,⟨Z1038,Z5317,Z1038,Z1038⟩,⟨Z1814,Z6066,Z1814,Z1814⟩,⟨(R (R Z2873 u117 117) u127 127),Z7383,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨Z458,(R Z4711 u117 117),Z458,Z458⟩,⟨Z1212,Z5431,Z1212,Z1212⟩,⟨(R u7 Z1993 7),Z6530,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z3204 126),Z7704,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u109 Z632 109),Z4863,(R u109 Z632 109),(R u109 Z632 109)⟩,⟨(R u84 Z1422 84),Z5574,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R u107 (R Z2237 u105 105) 107) u108 108),(R Z6840 u28 28),(R (R u107 (R Z2237 u105 105) 107) u108 108),(R (R u107 (R Z2237 u105 105) 107) u108 108)⟩,Z3498⟩⟩,⟨⟨⟨Z87,Z4098,Z87,Z87⟩,⟨(R u84 Z891 84),Z5210,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u65 Z1704 65),Z5776,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2652,(R Z7118 u28 28),Z2652,Z2652⟩⟩,⟨⟨(R u71 Z321 71),(R Z4498 u117 117),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1082,Z5342,Z1082,Z1082⟩,⟨(R u116 Z1850 116),Z6150,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨Z2914,Z7538,Z2914,Z2914⟩⟩,⟨⟨Z481,Z4777,Z481,Z481⟩,⟨(R u57 Z1239 57),Z5461,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2041,Z6618,Z2041,Z2041⟩,⟨Z3318,(R Z7743 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u80 Z689 80),Z4927,(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1439,Z5606,Z1439,Z1439⟩,⟨(R Z2266 u43 43),(R Z6870 u108 108),(R Z2266 u43 43),(R Z2266 u43 43)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3694,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u80 Z787 80),Z4964,(R u80 Z787 80),(R u80 Z787 80)⟩,⟨(R u63 Z1557 63),Z5665,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R (R (R (R Z2477 u16 16) u46 46) u64 64) u176 176),(R Z6907 u28 28),(R (R (R (R Z2477 u16 16) u46 46) u64 64) u176 176),(R (R (R (R Z2477 u16 16) u46 46) u64 64) u176 176)⟩⟩,⟨⟨(R u84 Z186 84),Z4266,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z943,Z5255,Z943,Z943⟩,⟨Z1750,(R Z5857 u117 117),Z1750,Z1750⟩,⟨(R u116 Z2709 116),(R Z7223 u108 108),(R u116 Z2709 116),(R u116 Z2709 116)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z4575 u117 117),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R u7 Z1139 7),Z5371,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1931,(R Z6362 u28 28),Z1931,Z1931⟩,⟨(R u121 Z2962 121),Z7605,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z522,Z4813,Z522,Z522⟩,⟨Z1317,(R Z5504 u117 117),Z1317,Z1317⟩,⟨Z2072,Z6735,Z2072,Z2072⟩,⟨Z3380,(R Z7778 u108 108),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3866,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u80 Z806 80),(R Z5008 u117 117),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R Z1602 u127 127),(R Z5702 u117 117),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R u121 Z2541 121),Z6987,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z269,Z4342,Z269,Z269⟩,⟨(R u84 Z1008 84),Z5296,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R Z1787 u43 43),Z6002,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R Z2821 u117 117),(R Z7283 u108 108),(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨(R u65 Z424 65),Z4683,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1175 71),(R Z5408 u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z1971 u110 110),Z6450,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u121 Z3059 121),Z7659,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u80 Z577 80),Z4843,(R u80 Z577 80),(R u80 Z577 80)⟩,⟨Z1379,Z5540,Z1379,Z1379⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z6810,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨Z3427,(R Z7827 u108 108),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4041,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u65 Z853 65),Z5049,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1654 u94 94),Z5741,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2613,Z7019,Z2613,Z2613⟩⟩,⟨⟨(R u7 Z304 7),Z4450,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1050,(R Z5323 u117 117),Z1050,Z1050⟩,⟨Z1822,Z6082,Z1822,Z1822⟩,⟨(R (R Z2877 u117 117) u127 127),Z7505,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z464,Z4722,Z464,Z464⟩,⟨(R u84 Z1219 84),Z5438,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u71 Z2007 71),(R Z6546 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),(R Z7714 u108 108),(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R u109 Z644 109),Z4883,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨Z1426,Z5584,Z1426,Z1426⟩,⟨Z2253,Z6848,Z2253,Z2253⟩,Z3505⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4114,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z899,Z5217,Z899,Z899⟩,⟨Z1723,Z5781,Z1723,Z1723⟩,⟨(R u116 Z2693 116),(R (R Z7133 u28 28) u108 108),(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R u71 Z326 71),Z4506,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1103,(R Z5348 u117 117),Z1103,Z1103⟩,⟨Z1857,Z6178,Z1857,Z1857⟩,⟨(R u116 Z2922 116),(R Z7557 u108 108),(R u116 Z2922 116),(R u116 Z2922 116)⟩⟩,⟨⟨Z485,Z4787,Z485,Z485⟩,⟨(R u57 Z1248 57),Z5468,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2048,Z6642,Z2048,Z2048⟩,⟨Z3323,(R Z7749 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u7 Z719 7),(R Z4933 u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1461,Z5614,Z1461,Z1461⟩,⟨(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125),Z6882,(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3727,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u80 Z794 80),(R Z4975 u117 117),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨(R u63 Z1563 63),Z5669,(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨Z2488,Z6923,Z2488,Z2488⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4286,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z950 84),Z5263,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1754,Z5866,Z1754,Z1754⟩,⟨(R u116 Z2713 116),(R Z7248 u28 28),(R u116 Z2713 116),(R u116 Z2713 116)⟩⟩,⟨⟨(R u71 Z367 71),Z4583,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1146 7),(R Z5378 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z6382,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7614 u108 108),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u107 Z535 107),Z4823,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R Z1337 u94 94),Z5514,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2076,(R Z6744 u108 108),Z2076,Z2076⟩,⟨Z3386,Z7786,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3927,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u80 Z810 80),(R Z5017 u117 117),(R u80 Z810 80),(R u80 Z810 80)⟩,⟨Z1606,Z5712,Z1606,Z1606⟩,⟨(R Z2556 u117 117),(R Z6995 u28 28),(R Z2556 u117 117),(R Z2556 u117 117)⟩⟩,⟨⟨Z288,Z4371,Z288,Z288⟩,⟨(R u116 (R u84 Z1012 84) 116),Z5301,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R Z1791 u43 43),Z6018,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u63 Z2830 63),(R Z7322 u28 28),(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨Z440,(R Z4694 u117 117),Z440,Z440⟩,⟨Z1197,(R Z5413 u117 117),Z1197,Z1197⟩,⟨(R Z1976 u110 110),(R Z6478 u108 108),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188),(R Z7690 u28 28),(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188),(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u80 Z584 80),Z4847,(R u80 Z584 80),(R u80 Z584 80)⟩,⟨Z1386,(R Z5547 u117 117),Z1386,Z1386⟩,⟨(R (R (R Z2183 u105 105) u108 108) u110 110),Z6821,(R (R (R Z2183 u105 105) u108 108) u110 110),(R (R (R Z2183 u105 105) u108 108) u110 110)⟩,⟨Z3443,(R Z7843 u108 108),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4060,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z864,Z5196,Z864,Z864⟩,⟨(R u1 Z1668 1),Z5750,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u116 Z2640 116),(R Z7043 u28 28),(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨(R u7 Z312 7),Z4462,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1070,Z5328,Z1070,Z1070⟩,⟨Z1829,Z6102,Z1829,Z1829⟩,⟨(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R Z7523 u28 28),(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z470,Z4739,Z470,Z470⟩,⟨Z1223,Z5447,Z1223,Z1223⟩,⟨(R u71 Z2016 71),(R Z6566 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z3301 126),(R Z7729 u108 108),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R (R (R Z673 u16 16) u30 30) u142 142),Z4887,(R (R (R Z673 u16 16) u30 30) u142 142),(R (R (R Z673 u16 16) u30 30) u142 142)⟩,⟨Z1430,Z5592,Z1430,Z1430⟩,⟨Z2257,Z6853,Z2257,Z2257⟩,Z3521⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4191,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z904 84),Z5223,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1734,Z5838,Z1734,Z1734⟩,⟨(R u116 Z2697 116),Z7153,(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R u71 Z330 71),Z4542,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1114,Z5353,Z1114,Z1114⟩,⟨Z1871,(R Z6218 u108 108),Z1871,Z1871⟩,⟨(R u57 Z2939 57),Z7581,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z489,(R Z4795 u117 117),Z489,Z489⟩,⟨(R u121 Z1271 121),Z5488,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2055,Z6686,Z2055,Z2055⟩,⟨Z3328,(R Z7754 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u7 Z725 7),Z4941,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R Z5639 u117 117),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨Z2401,Z6888,Z2401,Z2401⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3752,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u80 Z798 80),Z4989,(R u80 Z798 80),(R u80 Z798 80)⟩,⟨Z1581,Z5691,Z1581,Z1581⟩,⟨(R (R Z2501 u108 108) u110 110),(R Z6961 u28 28),(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4303,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z998 84),Z5272,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1758,Z5962,Z1758,Z1758⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R Z7253 u28 28) u108 108),(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z387,(R Z4658 u117 117),Z387,Z387⟩,⟨(R u71 Z1161 71),Z5398,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1954,Z6406,Z1954,Z1954⟩,⟨(R u57 Z3020 57),Z7636,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z548,Z4831,Z548,Z548⟩,⟨Z1358,Z5525,Z1358,Z1358⟩,⟨Z2080,(R Z6754 u28 28),Z2080,Z2080⟩,⟨Z3413,Z7798,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3986,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u1 Z819 1),Z5037,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160),Z5732,(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160),(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z7001,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩⟩,⟨⟨Z292,(R Z4407 u117 117),Z292,Z292⟩,⟨(R u116 (R u84 Z1016 84) 116),Z5310,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R u107 Z1799 107),Z6046,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u63 Z2840 63),(R (R Z7358 u28 28) u108 108),(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨Z453,Z4702,Z453,Z453⟩,⟨(R Z1207 u20 20),Z5424,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u7 Z1986 7),Z6510,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u116 Z3115 116),Z7697,(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨(R Z621 u45 45),Z4856,(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1391,Z5567,Z1391,Z1391⟩,⟨(R u107 Z2233 107),Z6831,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4079,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z882,Z5203,Z882,Z882⟩,⟨(R u65 Z1692 65),Z5771,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 Z2645 116),Z7084,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R u7 Z317 7),Z4486,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1075 u117 117),(R Z5336 u117 117),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R (R Z1841 u52 52) u164 164),(R Z6130 u28 28),(R (R Z1841 u52 52) u164 164),(R (R Z1841 u52 52) u164 164)⟩,⟨Z2907,Z7531,Z2907,Z2907⟩⟩,⟨⟨Z477,Z4746,Z477,Z477⟩,⟨(R u84 Z1227 84),Z5451,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u71 Z2022 71),Z6602,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z3305 126),(R (R Z7737 u28 28) u108 108),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R (R (R (R Z678 u16 16) u30 30) u46 46) u142 142),(R Z4899 u117 117),(R (R (R (R Z678 u16 16) u30 30) u46 46) u142 142),(R (R (R (R Z678 u16 16) u30 30) u46 46) u142 142)⟩,⟨(R u84 Z1434 84),Z5596,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2261,(R Z6859 u108 108),Z2261,Z2261⟩,Z3547⟩⟩,⟨⟨⟨Z163,Z4233,Z163,Z163⟩,⟨Z909,Z5237,Z909,Z909⟩,⟨Z1738,(R Z5843 u117 117),Z1738,Z1738⟩,⟨(R u116 (R u84 Z2701 84) 116),(R Z7159 u108 108),(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩⟩,⟨⟨Z334,Z4547,Z334,Z334⟩,⟨(R Z1124 u94 94),(R Z5359 u117 117),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z1897 u45 45),Z6266,(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨(R u57 Z2946 57),(R Z7591 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z493,Z4800,Z493,Z493⟩,⟨(R u121 Z1279 121),Z5492,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2061,Z6714,Z2061,Z2061⟩,⟨Z3355,(R (R Z7763 u28 28) u108 108),Z3355,Z3355⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z4948 u117 117),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1490,(R Z5648 u117 117),Z1490,Z1490⟩,⟨(R u109 Z2429 109),Z6892,(R u109 Z2429 109),(R u109 Z2429 109)⟩,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3689,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z749 71),Z4956,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1499 u125 125),Z5658,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2454,(R Z6897 u108 108),Z2454,Z2454⟩⟩,⟨⟨(R u84 Z181 84),Z4248,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R Z938 u20 20),Z5252,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1744,(R Z5853 u117 117),Z1744,Z1744⟩,⟨(R u116 Z2706 116),(R Z7211 u108 108),(R u116 Z2706 116),(R u116 Z2706 116)⟩⟩,⟨⟨(R u7 Z341 7),Z4566,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1132 7),Z5367,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1924,Z6350,Z1924,Z1924⟩,⟨(R u121 Z2953 121),Z7597,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R Z517 u43 43),Z4808,(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z5499 u117 117),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2069,(R Z6727 u108 108),Z2069,Z2069⟩,⟨Z3375,(R Z7772 u108 108),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3824,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u80 Z803 80),Z5000,(R u80 Z803 80),(R u80 Z803 80)⟩,⟨Z1591,(R Z5698 u117 117),Z1591,Z1591⟩,⟨(R u57 Z2518 57),(R Z6978 u108 108),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z265,Z4318,Z265,Z265⟩,⟨(R u116 (R u84 Z1005 84) 116),Z5293,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1763,(R Z5990 u28 28),Z1763,Z1763⟩,⟨(R u126 Z2815 126),(R Z7274 u108 108),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u65 Z415 65),Z4675,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1171 71),(R Z5404 u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1963,Z6430,Z1963,Z1963⟩,⟨(R u121 (R u107 Z3047 107) 121),Z7652,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u80 Z573 80),Z4838,(R u80 Z573 80),(R u80 Z573 80)⟩,⟨Z1375,Z5532,Z1375,Z1375⟩,⟨Z2136,(R Z6775 u108 108),Z2136,Z2136⟩,⟨Z3422,(R Z7823 u108 108),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4030,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u65 Z847 65),(R Z5043 u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u80 Z1649 80),Z5738,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u116 Z2599 116),Z7016,(R u116 Z2599 116),(R u116 Z2599 116)⟩⟩,⟨⟨Z297,Z4416,Z297,Z297⟩,⟨Z1044,Z5320,Z1044,Z1044⟩,⟨Z1818,Z6070,Z1818,Z1818⟩,⟨(R Z2874 u117 117),(R Z7491 u28 28),(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨Z459,(R Z4714 u117 117),Z459,Z459⟩,⟨(R u84 Z1213 84),Z5433,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u7 Z1995 7),(R Z6534 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126),Z7707,(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126)⟩⟩,⟨⟨(R u109 Z635 109),(R Z4864 u117 117),(R u109 Z635 109),(R u109 Z635 109)⟩,⟨Z1423,Z5575,Z1423,Z1423⟩,⟨(R (R u107 (R Z2238 u105 105) 107) u108 108),(R Z6841 u28 28),(R (R u107 (R Z2238 u105 105) 107) u108 108),(R (R u107 (R Z2238 u105 105) 107) u108 108)⟩,Z3500⟩⟩,⟨⟨⟨Z88,(R Z4106 u117 117),Z88,Z88⟩,⟨(R u84 Z892 84),Z5211,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R Z1706 u105 105),Z5777,(R Z1706 u105 105),(R Z1706 u105 105)⟩,⟨Z2657,(R Z7129 u28 28),Z2657,Z2657⟩⟩,⟨⟨(R u71 Z322 71),(R Z4500 u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1088,Z5345,Z1088,Z1088⟩,⟨Z1851,(R Z6154 u108 108),Z1851,Z1851⟩,⟨(R u116 Z2916 116),(R Z7542 u108 108),(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨Z482,Z4782,Z482,Z482⟩,⟨(R u57 Z1242 57),Z5462,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2042,Z6626,Z2042,Z2042⟩,⟨Z3319,(R (R Z7744 u28 28) u108 108),Z3319,Z3319⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z4930,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u84 Z1440 84),Z5610,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R Z2267 u43 43),(R Z6874 u108 108),(R Z2267 u43 43),(R Z2267 u43 43)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3696,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u80 Z788 80),Z4966,(R u80 Z788 80),(R u80 Z788 80)⟩,⟨Z1559,Z5666,Z1559,Z1559⟩,⟨(R (R (R (R Z2478 u16 16) u46 46) u64 64) u176 176),Z6910,(R (R (R (R Z2478 u16 16) u46 46) u64 64) u176 176),(R (R (R (R Z2478 u16 16) u46 46) u64 64) u176 176)⟩⟩,⟨⟨(R u84 Z187 84),Z4272,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u84 Z945 84),Z5256,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1751,(R Z5858 u117 117),Z1751,Z1751⟩,⟨(R u116 (R u84 Z2710 84) 116),(R Z7234 u108 108),(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩⟩,⟨⟨(R u71 Z363 71),Z4578,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1141 7),Z5375,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1937,Z6370,Z1937,Z1937⟩,⟨(R (R u121 (R Z2964 u105 105) 121) u125 125),Z7607,(R (R u121 (R Z2964 u105 105) 121) u125 125),(R (R u121 (R Z2964 u105 105) 121) u125 125)⟩⟩,⟨⟨(R u107 Z523 107),Z4814,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1322,Z5506,Z1322,Z1322⟩,⟨Z2073,(R Z6738 u28 28),Z2073,Z2073⟩,⟨Z3382,Z7779,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3868,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u80 Z807 80),Z5010,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R Z1603 u127 127),(R Z5703 u117 117),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u121 Z2542 121),(R Z6988 u108 108),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z270,Z4350,Z270,Z270⟩,⟨(R u116 (R u84 Z1009 84) 116),Z5298,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1788,Z6006,Z1788,Z1788⟩,⟨Z2825,(R Z7287 u108 108),Z2825,Z2825⟩⟩,⟨⟨(R u65 Z427 65),Z4686,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1177,Z5409,Z1177,Z1177⟩,⟨(R Z1972 u110 110),(R Z6454 u28 28),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z7663 u108 108),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u80 Z578 80),Z4844,(R u80 Z578 80),(R u80 Z578 80)⟩,⟨Z1381,Z5544,Z1381,Z1381⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z6811,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨Z3428,(R Z7829 u108 108),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4042,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u65 Z854 65),(R Z5052 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1659,(R Z5743 u117 117),Z1659,Z1659⟩,⟨Z2632,Z7026,Z2632,Z2632⟩⟩,⟨⟨(R u7 Z306 7),(R Z4455 u117 117),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1051,Z5324,Z1051,Z1051⟩,⟨Z1823,(R Z6086 u108 108),Z1823,Z1823⟩,⟨Z2878,(R Z7508 u108 108),Z2878,Z2878⟩⟩,⟨⟨Z465,Z4723,Z465,Z465⟩,⟨(R u84 Z1220 84),Z5441,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u71 Z2010 71),(R Z6550 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),Z7715,(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨Z646,Z4884,Z646,Z646⟩,⟨Z1427,Z5587,Z1427,Z1427⟩,⟨Z2254,Z6849,Z2254,Z2254⟩,Z3506⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4115,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z901 84),(R Z5218 u117 117),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1724,(R Z5783 u117 117),Z1724,Z1724⟩,⟨(R u116 Z2694 116),(R Z7136 u28 28),(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u71 Z327 71),Z4508,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1105,Z5349,Z1105,Z1105⟩,⟨(R u116 Z1860 116),(R Z6194 u28 28),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u116 Z2923 116),(R Z7568 u28 28),(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨Z486,Z4789,Z486,Z486⟩,⟨(R u121 Z1265 121),(R Z5469 u117 117),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2052,Z6654,Z2052,Z2052⟩,⟨Z3325,(R (R Z7750 u28 28) u108 108),Z3325,Z3325⟩⟩,⟨⟨(R u7 Z720 7),Z4935,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z5615,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R (R (R u109 Z2345 109) u110 110) u125 125),Z6884,(R (R (R u109 Z2345 109) u110 110) u125 125),(R (R (R u109 Z2345 109) u110 110) u125 125)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3729,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u80 Z795 80),Z4976,(R u80 Z795 80),(R u80 Z795 80)⟩,⟨(R u63 Z1566 63),Z5670,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u80 Z2489 80),Z6926,(R u80 Z2489 80),(R u80 Z2489 80)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4291,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z952 84),Z5266,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1755,(R Z5869 u117 117),Z1755,Z1755⟩,⟨Z2735,(R Z7249 u28 28),Z2735,Z2735⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z4584,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R u7 Z1148 7),Z5379,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),(R Z6386 u108 108),(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7615,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u107 Z538 107),Z4824,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R Z1339 u94 94),Z5515,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2077,Z6745,Z2077,Z2077⟩,⟨Z3388,(R Z7787 u108 108),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3974,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z811,Z5018,Z811,Z811⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z5713 u117 117),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2560,(R Z6996 u28 28),Z2560,Z2560⟩⟩,⟨⟨Z289,Z4374,Z289,Z289⟩,⟨(R u84 Z1013 84),(R Z5303 u117 117),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u107 Z1793 107),Z6026,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2832,Z7338,Z2832,Z2832⟩⟩,⟨⟨Z443,(R Z4695 u117 117),Z443,Z443⟩,⟨Z1202,Z5415,Z1202,Z1202⟩,⟨Z1977,(R Z6494 u28 28),Z1977,Z1977⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R Z7692 u28 28),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R Z596 u108 108),Z4849,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1388,Z5548,Z1388,Z1388⟩,⟨(R (R (R Z2185 u105 105) u108 108) u110 110),Z6824,(R (R (R Z2185 u105 105) u108 108) u110 110),(R (R (R Z2185 u105 105) u108 108) u110 110)⟩,⟨Z3445,(R Z7845 u108 108),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4067,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z869,Z5197,Z869,Z869⟩,⟨(R u1 Z1672 1),Z5768,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 Z2642 116),Z7047,(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨(R u7 Z314 7),Z4472,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1072 u117 117),Z5330,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1831,Z6114,Z1831,Z1831⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),(R Z7524 u28 28),(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z472,Z4741,Z472,Z472⟩,⟨Z1224,Z5448,Z1224,Z1224⟩,⟨(R u71 Z2018 71),Z6570,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z3302 126),(R Z7733 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R (R (R (R Z675 u16 16) u30 30) u46 46) u142 142),Z4889,(R (R (R (R Z675 u16 16) u30 30) u46 46) u142 142),(R (R (R (R Z675 u16 16) u30 30) u46 46) u142 142)⟩,⟨(R u84 Z1431 84),Z5593,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2258,Z6855,Z2258,Z2258⟩,Z3524⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4199,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z905 84),Z5228,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1735,(R Z5839 u117 117),Z1735,Z1735⟩,⟨(R u116 Z2698 116),(R Z7154 u108 108),(R u116 Z2698 116),(R u116 Z2698 116)⟩⟩,⟨⟨(R u71 Z331 71),Z4543,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1118,Z5356,Z1118,Z1118⟩,⟨(R Z1893 u45 45),Z6242,(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R u57 Z2940 57),(R Z7588 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z490,Z4796,Z490,Z490⟩,⟨(R u121 Z1274 121),Z5489,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2057,(R Z6690 u108 108),Z2057,Z2057⟩,⟨Z3351,(R (R Z7755 u28 28) u108 108),Z3351,Z3351⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z4942,(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1484,Z5640,Z1484,Z1484⟩,⟨(R u63 Z2411 63),Z6889,(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3753,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u80 Z799 80),Z4992,(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1582,Z5693,Z1582,Z1582⟩,⟨Z2507,Z6964,Z2507,Z2507⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4306,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R Z5273 u117 117),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1759,Z5974,Z1759,Z1759⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z7256 u28 28),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4659 u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1163 71),(R Z5399 u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1956,(R Z6410 u28 28),Z1956,Z1956⟩,⟨(R u57 Z3022 57),(R Z7639 u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z550,Z4832,Z550,Z550⟩,⟨Z1361,Z5526,Z1361,Z1361⟩,⟨Z2081,Z6756,Z2081,Z2081⟩,⟨Z3415,(R Z7799 u108 108),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3988,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u1 Z823 1),(R Z5038 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1637,Z5733,Z1637,Z1637⟩,⟨(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),Z7003,(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178)⟩⟩,⟨⟨Z293,Z4411,Z293,Z293⟩,⟨(R u84 Z1017 84),Z5313,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u107 Z1802 107),Z6050,(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨Z2848,Z7365,Z2848,Z2848⟩⟩,⟨⟨Z454,Z4703,Z454,Z454⟩,⟨(R Z1208 u20 20),Z5425,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R u7 Z1987 7),Z6514,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z3120 u108 108),Z7698,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R Z625 u45 45),Z4857,(R Z625 u45 45),(R Z625 u45 45)⟩,⟨Z1392,(R Z5568 u117 117),Z1392,Z1392⟩,⟨(R u107 Z2234 107),Z6834,(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4082,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z884,(R Z5204 u117 117),Z884,Z884⟩,⟨(R u65 Z1695 65),Z5772,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 Z2646 116),(R Z7097 u28 28),(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R u71 Z318 71),Z4490,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1076,Z5337,Z1076,Z1076⟩,⟨Z1845,Z6134,Z1845,Z1845⟩,⟨(R u116 Z2909 116),Z7532,(R u116 Z2909 116),(R u116 Z2909 116)⟩⟩,⟨⟨Z478,Z4749,Z478,Z478⟩,⟨Z1228,Z5452,Z1228,Z1228⟩,⟨(R u71 Z2023 71),Z6606,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3306 126),(R Z7740 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u80 Z679 80),Z4901,(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R u84 Z1435 84),Z5598,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2262,Z6864,Z2262,Z2262⟩,Z3548⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4239 u117 117),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z910,Z5244,Z910,Z910⟩,⟨Z1739,Z5845,Z1739,Z1739⟩,⟨(R u116 (R u84 Z2702 84) 116),(R Z7163 u108 108),(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩⟩,⟨⟨(R u7 Z335 7),Z4548,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1126 u94 94),Z5360,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u109 Z1899 109),Z6270,(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨(R u57 Z2947 57),(R Z7592 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z499,Z4801,Z499,Z499⟩,⟨(R u121 Z1280 121),Z5494,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2062,Z6719,Z2062,Z2062⟩,⟨Z3357,(R (R Z7765 u28 28) u108 108),Z3357,Z3357⟩⟩,⟨⟨(R u71 Z742 71),Z4949,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1495 u94 94) u125 125),Z5650,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u107 Z2432 107),Z6893,(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3690,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u71 Z751 71),Z4959,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1553,(R Z5659 u117 117),Z1553,Z1553⟩,⟨Z2459,Z6898,Z2459,Z2459⟩⟩,⟨⟨(R u84 Z183 84),Z4262,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R Z940 u20 20),Z5253,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1746,Z5854,Z1746,Z1746⟩,⟨(R u116 (R u84 Z2707 84) 116),(R Z7217 u28 28),(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩⟩,⟨⟨(R u7 Z344 7),Z4567,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1135 7),Z5368,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1925,Z6354,Z1925,Z1925⟩,⟨(R u121 Z2955 121),(R Z7601 u108 108),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z518 u43 43),Z4810,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z5501,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨Z2070,Z6730,Z2070,Z2070⟩,⟨Z3376,Z7775,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3825,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u80 Z804 80),Z5006,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1600,Z5699,Z1600,Z1600⟩,⟨(R u57 Z2521 57),(R Z6982 u28 28),(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨Z267,Z4319,Z267,Z267⟩,⟨(R u116 (R u84 Z1006 84) 116),(R Z5294 u117 117),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1764,Z5994,Z1764,Z1764⟩,⟨(R u126 Z2816 126),Z7275,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4679 u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1172 71),Z5405,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1966,(R Z6434 u108 108),Z1966,Z1966⟩,⟨(R u121 Z3048 121),Z7655,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z574,Z4839,Z574,Z574⟩,⟨Z1377,Z5535,Z1377,Z1377⟩,⟨Z2140,(R Z6802 u108 108),Z2140,Z2140⟩,⟨Z3424,Z7824,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4034 u117 117),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u65 Z849 65),Z5045,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u80 Z1651 80),(R Z5739 u117 117),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u116 Z2602 116),Z7017,(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨Z298,Z4422,Z298,Z298⟩,⟨Z1046,Z5321,Z1046,Z1046⟩,⟨Z1819,Z6074,Z1819,Z1819⟩,⟨(R (R Z2875 u117 117) u127 127),Z7494,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨Z461,(R Z4715 u117 117),Z461,Z461⟩,⟨(R u84 Z1215 84),Z5436,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u7 Z1996 7),(R Z6538 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u63 Z3229 63),(R Z7708 u108 108),(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨(R u109 Z638 109),Z4865,(R u109 Z638 109),(R u109 Z638 109)⟩,⟨Z1424,Z5579,Z1424,Z1424⟩,⟨(R (R u107 (R Z2239 u105 105) 107) u108 108),(R Z6843 u28 28),(R (R u107 (R Z2239 u105 105) 107) u108 108),(R (R u107 (R Z2239 u105 105) 107) u108 108)⟩,Z3501⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4107 u117 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z894 84),Z5212,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1712,(R Z5779 u117 117),Z1712,Z1712⟩,⟨Z2658,(R Z7130 u28 28),Z2658,Z2658⟩⟩,⟨⟨(R u71 Z324 71),Z4502,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5346,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R u116 Z1854 116),Z6158,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2920,Z7547,Z2920,Z2920⟩⟩,⟨⟨Z483,Z4784,Z483,Z483⟩,⟨(R u57 Z1244 57),Z5466,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2044,Z6634,Z2044,Z2044⟩,⟨Z3321,(R Z7745 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z705,Z4931,Z705,Z705⟩,⟨Z1443,Z5611,Z1443,Z1443⟩,⟨(R u109 Z2336 109),Z6877,(R u109 Z2336 109),(R u109 Z2336 109)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3725,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u80 Z790 80),Z4972,(R u80 Z790 80),(R u80 Z790 80)⟩,⟨(R u63 Z1560 63),Z5667,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R (R (R Z2479 u16 16) u64 64) u176 176),(R Z6913 u108 108),(R (R (R Z2479 u16 16) u64 64) u176 176),(R (R (R Z2479 u16 16) u64 64) u176 176)⟩⟩,⟨⟨Z189,Z4274,Z189,Z189⟩,⟨(R u84 Z947 84),Z5258,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1752,Z5860,Z1752,Z1752⟩,⟨(R u116 (R u84 Z2711 84) 116),Z7241,(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩⟩,⟨⟨(R u71 Z364 71),Z4581,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1143 7),Z5376,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z6374,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7608 u108 108),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u107 Z526 107),Z4819,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1328,Z5509,Z1328,Z1328⟩,⟨Z2074,Z6741,Z2074,Z2074⟩,⟨Z3384,Z7781,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3895,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u80 Z808 80),Z5015,(R u80 Z808 80),(R u80 Z808 80)⟩,⟨(R Z1604 u127 127),Z5705,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u121 Z2547 121),(R Z6992 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z286,Z4359,Z286,Z286⟩,⟨(R u84 Z1010 84),(R Z5299 u117 117),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R Z1789 u43 43),Z6010,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2826,(R Z7289 u108 108),Z2826,Z2826⟩⟩,⟨⟨(R u65 Z430 65),Z4687,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1182,Z5410,Z1182,Z1182⟩,⟨(R Z1974 u110 110),Z6462,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z3071,(R Z7678 u108 108),Z3071,Z3071⟩⟩,⟨⟨Z580,(R Z4845 u117 117),Z580,Z580⟩,⟨Z1384,Z5545,Z1384,Z1384⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z6813,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨Z3430,(R Z7833 u108 108),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4055,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u65 Z856 65),Z5054,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u1 Z1663 1),Z5745,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2634 u52 52) u179 179),(R Z7027 u108 108),(R (R Z2634 u52 52) u179 179),(R (R Z2634 u52 52) u179 179)⟩⟩,⟨⟨(R u7 Z308 7),Z4458,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1054,Z5325,Z1054,Z1054⟩,⟨Z1825,Z6090,Z1825,Z1825⟩,⟨Z2888,Z7515,Z2888,Z2888⟩⟩,⟨⟨Z466,Z4724,Z466,Z466⟩,⟨(R u84 Z1221 84),Z5443,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u71 Z2012 71),(R (R Z6554 u28 28) u108 108),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191),(R Z7723 u108 108),(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨Z652,(R Z4885 u117 117),Z652,Z652⟩,⟨(R u84 Z1428 84),Z5588,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2255,Z6851,Z2255,Z2255⟩,Z3517⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4189,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z902 84),Z5219,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1726,(R Z5784 u117 117),Z1726,Z1726⟩,⟨(R u116 Z2695 116),Z7137,(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨(R u71 Z328 71),Z4531,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1108,Z5350,Z1108,Z1108⟩,⟨(R u116 Z1863 116),Z6202,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨Z2924,Z7577,Z2924,Z2924⟩⟩,⟨⟨Z487,Z4792,Z487,Z487⟩,⟨(R u121 Z1268 121),Z5470,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2053,(R Z6658 u108 108),Z2053,Z2053⟩,⟨Z3326,(R Z7751 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u7 Z722 7),Z4937,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z5632,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125),Z6885,(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3732,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u80 Z796 80),Z4977,(R u80 Z796 80),(R u80 Z796 80)⟩,⟨(R u63 Z1572 63),Z5687,(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨(R u80 Z2490 80),Z6931,(R u80 Z2490 80),(R u80 Z2490 80)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4294,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z969,Z5270,Z969,Z969⟩,⟨Z1756,Z5954,Z1756,Z1756⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z7250 u28 28),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z4650,(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R u7 Z1149 7),Z5380,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1951,Z6390,Z1951,Z1951⟩,⟨Z3018,(R Z7623 u108 108),Z3018,Z3018⟩⟩,⟨⟨Z540,Z4826,Z540,Z540⟩,⟨(R Z1340 u94 94),Z5516,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2078,Z6747,Z2078,Z2078⟩,⟨Z3390,Z7790,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3976,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u1 Z814 1),Z5019,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160),Z5714,(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160),(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R (R Z6997 u28 28) u108 108),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178)⟩⟩,⟨⟨Z290,Z4396,Z290,Z290⟩,⟨(R u116 (R u84 Z1014 84) 116),Z5305,(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1794,Z6030,Z1794,Z1794⟩,⟨(R u63 Z2836 63),Z7346,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨Z446,Z4699,Z446,Z446⟩,⟨(R Z1203 u20 20),Z5419,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u7 Z1981 7),Z6502,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188),(R (R Z7693 u28 28) u108 108),(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188),(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z599,Z4852,Z599,Z599⟩,⟨Z1389,Z5549,Z1389,Z1389⟩,⟨(R (R Z2187 u105 105) u110 110),(R Z6825 u108 108),(R (R Z2187 u105 105) u110 110),(R (R Z2187 u105 105) u110 110)⟩,Z3446⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4071,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z873,Z5201,Z873,Z873⟩,⟨(R Z1680 u161 161),Z5769,(R Z1680 u161 161),(R Z1680 u161 161)⟩,⟨(R u116 Z2643 116),Z7052,(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨(R u7 Z315 7),Z4474,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1073 u117 117),Z5333,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1833,Z6118,Z1833,Z1833⟩,⟨(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),(R Z7526 u28 28),(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z473,Z4744,Z473,Z473⟩,⟨(R u84 Z1225 84),Z5449,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u71 Z2019 71),Z6582,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3303 126),(R Z7734 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R (R (R (R Z676 u16 16) u30 30) u46 46) u142 142),Z4892,(R (R (R (R Z676 u16 16) u30 30) u46 46) u142 142),(R (R (R (R Z676 u16 16) u30 30) u46 46) u142 142)⟩,⟨Z1432,(R Z5594 u117 117),Z1432,Z1432⟩,⟨Z2259,Z6856,Z2259,Z2259⟩,Z3545⟩⟩,⟨⟨⟨Z156,Z4205,Z156,Z156⟩,⟨(R u84 Z906 84),Z5233,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1736,Z5840,Z1736,Z1736⟩,⟨(R u116 (R u84 Z2699 84) 116),Z7155,(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩⟩,⟨⟨(R u71 Z332 71),Z4545,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1121,Z5357,Z1121,Z1121⟩,⟨Z1894,(R Z6254 u28 28),Z1894,Z1894⟩,⟨(R u57 Z2941 57),(R Z7589 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z491,Z4797,Z491,Z491⟩,⟨(R u121 Z1276 121),(R Z5490 u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2058,(R Z6698 u108 108),Z2058,Z2058⟩,⟨Z3352,(R (R Z7759 u28 28) u108 108),Z3352,Z3352⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z4946,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1485,Z5641,Z1485,Z1485⟩,⟨(R (R Z2423 u43 43) u45 45),Z6890,(R (R Z2423 u43 43) u45 45),(R (R Z2423 u43 43) u45 45)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3756,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u80 Z800 80),Z4995,(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1584,(R Z5694 u117 117),Z1584,Z1584⟩,⟨(R u57 Z2509 57),(R Z6972 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4307,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z1001 84),Z5274,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1760,Z5978,Z1760,Z1760⟩,⟨(R u126 Z2809 126),Z7265,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u1 Z392 1),Z4662,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1165 71),Z5400,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1957,Z6418,Z1957,Z1957⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7647 u28 28),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z555,Z4833,Z555,Z555⟩,⟨Z1370,(R Z5528 u117 117),Z1370,Z1370⟩,⟨Z2082,Z6759,Z2082,Z2082⟩,⟨Z3417,Z7800,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4002,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z840 65),Z5039,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u80 Z1638 80),(R Z5734 u117 117),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u116 Z2589 116),Z7004,(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨Z294,Z4413,Z294,Z294⟩,⟨Z1023,Z5314,Z1023,Z1023⟩,⟨(R u107 Z1805 107),Z6058,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2858,Z7370,Z2858,Z2858⟩⟩,⟨⟨Z456,Z4704,Z456,Z456⟩,⟨(R u84 Z1209 84),Z5426,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u7 Z1990 7),(R Z6518 u108 108),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z3200 126),Z7700,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u109 Z629 109),Z4861,(R u109 Z629 109),(R u109 Z629 109)⟩,⟨Z1393,Z5569,Z1393,Z1393⟩,⟨(R u107 Z2235 107),(R Z6835 u108 108),(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4084,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z885 u20 20),Z5206,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u65 Z1698 65),Z5774,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 Z2647 116),Z7107,(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R u71 Z319 71),Z4492,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1077,Z5338,Z1077,Z1077⟩,⟨(R u116 Z1847 116),Z6138,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u116 Z2910 116),Z7534,(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨Z479,Z4772,Z479,Z479⟩,⟨Z1232,Z5454,Z1232,Z1232⟩,⟨Z2030,Z6610,Z2030,Z2030⟩,⟨(R Z3315 u127 127),(R Z7741 u28 28),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R u80 Z680 80),Z4921,(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R u84 Z1437 84),Z5602,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R Z2263 u43 43),(R Z6865 u108 108),(R Z2263 u43 43),(R Z2263 u43 43)⟩,Z3550⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4245,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z915,Z5245,Z915,Z915⟩,⟨Z1740,(R Z5847 u117 117),Z1740,Z1740⟩,⟨(R u116 Z2703 116),(R Z7167 u108 108),(R u116 Z2703 116),(R u116 Z2703 116)⟩⟩,⟨⟨(R u7 Z337 7),Z4561,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1127 u94 94),Z5361,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u109 Z1902 109),Z6274,(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R Z7593 u28 28) u108 108),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨Z505,Z4803,Z505,Z505⟩,⟨Z1282,(R Z5495 u117 117),Z1282,Z1282⟩,⟨Z2064,Z6720,Z2064,Z2064⟩,⟨Z3359,Z7769,Z3359,Z3359⟩⟩,⟨⟨(R u71 Z745 71),Z4950,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1496 u94 94) u125 125),Z5653,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u107 Z2434 107),Z6894,(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3691,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u80 Z785 80),Z4960,(R u80 Z785 80),(R u80 Z785 80)⟩,⟨Z1554,Z5661,Z1554,Z1554⟩,⟨(R (R (R Z2475 u46 46) u64 64) u176 176),Z6900,(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R (R Z2475 u46 46) u64 64) u176 176)⟩⟩,⟨⟨(R u84 Z184 84),Z4263,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R Z942 u20 20),(R Z5254 u117 117),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1749,Z5855,Z1749,Z1749⟩,⟨(R u116 (R u84 Z2708 84) 116),Z7220,(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4574 u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1137 7),(R Z5369 u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1928,Z6358,Z1928,Z1928⟩,⟨(R u121 Z2957 121),Z7604,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z519 u43 43),Z4811,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z5503 u117 117),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2071,Z6732,Z2071,Z2071⟩,⟨Z3378,Z7777,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3854,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u80 Z805 80),Z5007,(R u80 Z805 80),(R u80 Z805 80)⟩,⟨(R Z1601 u127 127),Z5700,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R u121 Z2535 121),Z6985,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z268,Z4322,Z268,Z268⟩,⟨(R u84 Z1007 84),Z5295,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1765,Z5998,Z1765,Z1765⟩,⟨(R u126 Z2818 126),(R Z7279 u108 108),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u65 Z421 65),Z4682,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1174 71),Z5406,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1969,Z6446,Z1969,Z1969⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7656 u108 108),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z575,Z4842,Z575,Z575⟩,⟨Z1378,Z5536,Z1378,Z1378⟩,⟨Z2151,(R Z6808 u28 28),Z2151,Z2151⟩,⟨Z3425,Z7826,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4036 u117 117),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u65 Z851 65),(R Z5047 u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u80 Z1652 80),Z5740,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨Z2611,(R Z7018 u108 108),Z2611,Z2611⟩⟩,⟨⟨(R u7 Z302 7),Z4430,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1049,Z5322,Z1049,Z1049⟩,⟨Z1820,Z6078,Z1820,Z1820⟩,⟨(R Z2876 u127 127),(R Z7502 u28 28),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z462,(R Z4716 u117 117),Z462,Z462⟩,⟨Z1217,Z5437,Z1217,Z1217⟩,⟨(R u7 Z1997 7),(R Z6542 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u63 Z3231 63),Z7713,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u109 Z641 109),Z4866,(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R u84 Z1425 84),(R Z5582 u117 117),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u107 (R Z2241 u105 105) 107),(R (R Z6844 u28 28) u108 108),(R u107 (R Z2241 u105 105) 107),(R u107 (R Z2241 u105 105) 107)⟩,Z3503⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4111,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z897,Z5216,Z897,Z897⟩,⟨Z1718,Z5780,Z1718,Z1718⟩,⟨Z2665,(R Z7132 u28 28),Z2665,Z2665⟩⟩,⟨⟨(R u71 Z325 71),Z4504,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5347,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R u116 Z1856 116),Z6166,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u116 Z2921 116),(R Z7548 u108 108),(R u116 Z2921 116),(R u116 Z2921 116)⟩⟩,⟨⟨Z484,Z4786,Z484,Z484⟩,⟨(R u57 Z1245 57),Z5467,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2047,(R Z6638 u108 108),Z2047,Z2047⟩,⟨Z3322,(R Z7747 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u7 Z716 7),Z4932,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1447,Z5612,Z1447,Z1447⟩,⟨(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125),(R Z6880 u108 108),(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125)⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3726,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u80 Z791 80),Z4973,(R u80 Z791 80),(R u80 Z791 80)⟩,⟨(R u63 Z1562 63),(R Z5668 u117 117),(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R (R (R (R Z2480 u16 16) u46 46) u64 64) u176 176),Z6920,(R (R (R (R Z2480 u16 16) u46 46) u64 64) u176 176),(R (R (R (R Z2480 u16 16) u46 46) u64 64) u176 176)⟩⟩,⟨⟨Z194,Z4276,Z194,Z194⟩,⟨(R u84 Z948 84),Z5262,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1753,(R Z5864 u117 117),Z1753,Z1753⟩,⟨(R u116 (R u84 Z2712 84) 116),(R Z7244 u108 108),(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z4582,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R u7 Z1145 7),Z5377,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),Z6378,(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7613,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u107 Z529 107),Z4821,(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R Z1336 u94 94),Z5511,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2075,Z6743,Z2075,Z2075⟩,⟨Z3385,(R Z7783 u108 108),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3915,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u80 Z809 80),Z5016,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R Z1605 u127 127),Z5710,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u121 Z2548 121),(R Z6993 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z287,Z4362,Z287,Z287⟩,⟨(R u116 (R u84 Z1011 84) 116),Z5300,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R Z1790 u43 43),(R Z6014 u108 108),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u63 Z2827 63),Z7313,(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨(R Z436 u105 105),Z4688,(R Z436 u105 105),(R Z436 u105 105)⟩,⟨Z1191,(R Z5412 u117 117),Z1191,Z1191⟩,⟨(R Z1975 u110 110),Z6466,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188),(R Z7689 u28 28),(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188),(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u80 Z583 80),Z4846,(R u80 Z583 80),(R u80 Z583 80)⟩,⟨Z1385,Z5546,Z1385,Z1385⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),(R Z6814 u108 108),(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨Z3441,Z7836,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4058,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z859,Z5193,Z859,Z859⟩,⟨(R u1 Z1666 1),(R Z5748 u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2635 u52 52) u179 179),Z7041,(R (R Z2635 u52 52) u179 179),(R (R Z2635 u52 52) u179 179)⟩⟩,⟨⟨(R u7 Z309 7),Z4459,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1060,Z5327,Z1060,Z1060⟩,⟨Z1827,Z6098,Z1827,Z1827⟩,⟨(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),(R Z7518 u108 108),(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z469,Z4736,Z469,Z469⟩,⟨Z1222,Z5444,Z1222,Z1222⟩,⟨(R u71 Z2013 71),(R Z6558 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R Z7727 u108 108),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨Z657,Z4886,Z657,Z657⟩,⟨(R u84 Z1429 84),Z5591,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2256,(R Z6852 u108 108),Z2256,Z2256⟩,Z3519⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4190,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z903 84),Z5220,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1729,Z5786,Z1729,Z1729⟩,⟨(R u116 (R u84 Z2696 84) 116),(R Z7148 u108 108),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4539 u117 117),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1112,Z5352,Z1112,Z1112⟩,⟨(R Z1866 u108 108),Z6214,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2928,(R Z7578 u28 28),Z2928,Z2928⟩⟩,⟨⟨Z488,Z4794,Z488,Z488⟩,⟨(R u121 Z1270 121),Z5471,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2054,(R Z6674 u108 108),Z2054,Z2054⟩,⟨Z3327,(R Z7753 u28 28),Z3327,Z3327⟩⟩,⟨⟨(R u7 Z723 7),Z4940,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z5636,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨(R (R u109 (R Z2347 u105 105) 109) u125 125),Z6887,(R (R u109 (R Z2347 u105 105) 109) u125 125),(R (R u109 (R Z2347 u105 105) 109) u125 125)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3750,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u80 Z797 80),Z4984,(R u80 Z797 80),(R u80 Z797 80)⟩,⟨Z1580,(R Z5689 u117 117),Z1580,Z1580⟩,⟨(R u80 Z2500 80),(R Z6955 u108 108),(R u80 Z2500 80),(R u80 Z2500 80)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4299 u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z997 84),Z5271,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1757,Z5958,Z1757,Z1757⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z7252 u28 28),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z370 71),Z4654,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1158 71),Z5397,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1953,Z6398,Z1953,Z1953⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7633 u28 28),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z546,Z4828,Z546,Z546⟩,⟨Z1341,Z5519,Z1341,Z1341⟩,⟨Z2079,Z6748,Z2079,Z2079⟩,⟨Z3412,(R Z7793 u108 108),Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z35,Z3982,Z35,Z35⟩,⟨(R u1 Z817 1),Z5036,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R (R (R Z1630 u16 16) u30 30) u64 64) u160 160),Z5715,(R (R (R (R Z1630 u16 16) u30 30) u64 64) u160 160),(R (R (R (R Z1630 u16 16) u30 30) u64 64) u160 160)⟩,⟨(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R Z7000 u28 28),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178)⟩⟩,⟨⟨Z291,Z4402,Z291,Z291⟩,⟨(R u116 (R u84 Z1015 84) 116),(R Z5308 u117 117),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R u107 Z1796 107),Z6034,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R u63 Z2839 63),(R Z7357 u28 28),(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨Z452,Z4701,Z452,Z452⟩,⟨(R Z1205 u20 20),Z5421,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u7 Z1984 7),Z6506,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u116 Z3102 116),(R Z7696 u28 28),(R u116 Z3102 116),(R u116 Z3102 116)⟩⟩,⟨⟨Z620,Z4853,Z620,Z620⟩,⟨Z1390,Z5566,Z1390,Z1390⟩,⟨(R u107 Z2232 107),(R Z6829 u28 28),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3447⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4074,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z881,Z5202,Z881,Z881⟩,⟨(R u65 Z1689 65),(R Z5770 u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u116 Z2644 116),Z7083,(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨(R u7 Z316 7),Z4476,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1074 u117 117),Z5334,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1836,Z6126,Z1836,Z1836⟩,⟨(R u116 Z2905 116),(R (R Z7527 u28 28) u108 108),(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨Z476,Z4745,Z476,Z476⟩,⟨(R u84 Z1226 84),(R Z5450 u117 117),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u71 Z2021 71),(R Z6586 u108 108),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z3304 126),(R Z7736 u28 28),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z4896,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1433,Z5595,Z1433,Z1433⟩,⟨Z2260,Z6858,Z2260,Z2260⟩,Z3546⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4215,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z908,Z5235,Z908,Z908⟩,⟨Z1737,Z5841,Z1737,Z1737⟩,⟨(R u116 Z2700 116),Z7158,(R u116 Z2700 116),(R u116 Z2700 116)⟩⟩,⟨⟨(R u71 Z333 71),Z4546,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1123 u94 94),Z5358,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z1895 u45 45),Z6262,(R Z1895 u45 45),(R Z1895 u45 45)⟩,⟨(R u57 Z2945 57),(R Z7590 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z492,Z4799,Z492,Z492⟩,⟨(R u121 Z1277 121),Z5491,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2059,Z6713,Z2059,Z2059⟩,⟨Z3353,(R Z7762 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),Z4947,(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1487,Z5645,Z1487,Z1487⟩,⟨(R u109 (R u107 Z2428 107) 109),(R Z6891 u28 28),(R u109 (R u107 Z2428 107) 109),(R u109 (R u107 Z2428 107) 109)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3757,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u80 Z801 80),Z4996,(R u80 Z801 80),(R u80 Z801 80)⟩,⟨Z1585,Z5695,Z1585,Z1585⟩,⟨(R u57 Z2512 57),Z6973,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4308,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z1002 84),Z5275,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1761,Z5982,Z1761,Z1761⟩,⟨(R u126 Z2812 126),(R Z7268 u108 108),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u1 Z396 1),Z4663,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u71 Z1167 71),Z5401,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1960,Z6422,Z1960,Z1960⟩,⟨(R u63 (R u57 Z3031 57) 63),(R (R Z7648 u28 28) u108 108),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z561,Z4835,Z561,Z561⟩,⟨Z1372,Z5529,Z1372,Z1372⟩,⟨(R u57 Z2091 57),(R Z6760 u108 108),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3418,(R Z7808 u108 108),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4010,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z843 65),Z5040,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u80 Z1640 80),Z5735,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2596,(R Z7005 u108 108),Z2596,Z2596⟩⟩,⟨⟨Z295,Z4414,Z295,Z295⟩,⟨Z1032,Z5315,Z1032,Z1032⟩,⟨(R u107 Z1808 107),(R Z6062 u28 28),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R (R Z2872 u117 117) u127 127),(R Z7379 u108 108),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨Z457,(R Z4710 u117 117),Z457,Z457⟩,⟨Z1210,Z5429,Z1210,Z1210⟩,⟨(R u7 Z1992 7),Z6522,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z3201 126),(R Z7701 u108 108),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z631,Z4862,Z631,Z631⟩,⟨Z1421,Z5570,Z1421,Z1421⟩,⟨(R (R u107 (R Z2236 u105 105) 107) u108 108),(R Z6839 u28 28),(R (R u107 (R Z2236 u105 105) 107) u108 108),(R (R u107 (R Z2236 u105 105) 107) u108 108)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4094,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z887 u20 20),Z5208,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u65 Z1701 65),(R Z5775 u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 Z2649 116),(R Z7114 u108 108),(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u71 Z320 71),Z4494,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1079,Z5340,Z1079,Z1079⟩,⟨Z1848,Z6142,Z1848,Z1848⟩,⟨Z2912,(R Z7535 u108 108),Z2912,Z2912⟩⟩,⟨⟨Z480,Z4774,Z480,Z480⟩,⟨Z1235,Z5458,Z1235,Z1235⟩,⟨Z2035,(R Z6614 u108 108),Z2035,Z2035⟩,⟨Z3317,(R Z7742 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z683,Z4926,Z683,Z683⟩,⟨(R u84 Z1438 84),Z5605,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R Z2264 u43 43),Z6866,(R Z2264 u43 43),(R Z2264 u43 43)⟩,Z3551⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4246,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z917,Z5248,Z917,Z917⟩,⟨Z1741,(R Z5848 u117 117),Z1741,Z1741⟩,⟨(R u116 Z2704 116),(R Z7169 u108 108),(R u116 Z2704 116),(R u116 Z2704 116)⟩⟩,⟨⟨(R u7 Z338 7),Z4562,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1128 u94 94),Z5363,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u109 Z1908 109),(R Z6278 u108 108),(R u109 Z1908 109),(R u109 Z1908 109)⟩,⟨(R u121 Z2949 121),(R Z7594 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z514,Z4806,Z514,Z514⟩,⟨Z1288,Z5496,Z1288,Z1288⟩,⟨Z2067,Z6723,Z2067,Z2067⟩,⟨Z3372,Z7770,Z3372,Z3372⟩⟩,⟨⟨(R u71 Z746 71),Z4952,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1497 u94 94) u125 125),Z5656,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u109 (R u107 Z2438 107) 109),Z6895,(R u109 (R u107 Z2438 107) 109),(R u109 (R u107 Z2438 107) 109)⟩,Z3668⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39357 ok39357)
