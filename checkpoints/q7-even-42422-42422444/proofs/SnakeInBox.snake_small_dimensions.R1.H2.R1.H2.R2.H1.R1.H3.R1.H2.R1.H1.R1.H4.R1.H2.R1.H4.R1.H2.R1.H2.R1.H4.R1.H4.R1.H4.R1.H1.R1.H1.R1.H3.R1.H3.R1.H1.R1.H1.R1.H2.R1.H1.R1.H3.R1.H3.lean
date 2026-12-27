import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s35439 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 774702701744422923) (lf 138001863344196) (lf 155653)) (node (lf 10773132750418740527108) (lf 7379517368183718068248) (lf 909820588183830570) (lf 10773132750418740527108)) (node (lf 13960290440) (lf 8855337975369133785142) (lf 13960290440) (lf 13960290440)) (node (lf 132507192058063) (lf 981902372551442516) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1138699) (lf 1116991672963498036) (lf 738665111585325064) (lf 1138699)) (node (lf 95119232770189) (lf 963853891597418520) (lf 95119232770189) (lf 95119232770189)) (node (lf 132505178546321) (lf 109959619084346) (lf 132505178546321) (lf 132505178546321)) (node (lf 206716307161176) (lf 1026943868799320160) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 10403111059) (lf 126456723234880) (lf 909804095509413900) (lf 10403111059)) (node (lf 65424633159703) (lf 963864884029325356) (lf 65424633159703) (lf 65424633159703)) (node (lf 6376087627) (lf 105561572606016) (lf 6376087627) (lf 6376087627)) (node (lf 3277079) (lf 1130511268005314572) (lf 3277079) (lf 3277079))) (node (node (lf 10404368998033136959498) (lf 126458199597142) (lf 7453223280784909303834) (lf 10404368998033136959498)) (node (lf 175926222913568) (lf 1008905279020564532) (lf 175926222913568) (lf 175926222913568)) (node (lf 15772459235) (lf 981894678385999944) (lf 15772459235) (lf 15772459235)) (node (lf 3162439) (lf 1130500274231050272) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1335431) (lf 1008889888475185176) (lf 1103512764146368586) (lf 1335431)) (node (lf 8412526040113556504708) (lf 1080947480969297944) (lf 909831583300108350) (lf 8412526040113556504708)) (node (lf 129207314800843) (lf 1026920777310175286) (lf 129207314800843) (lf 129207314800843)) (node (lf 132507057660081) (lf 1053965465221333076) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 774698310208405636) (lf 1026920777309929479) (lf 7231979435594699227144) (lf 774698310208405636)) (node (lf 3154468903) (lf 9150638986443679940632) (lf 3154468903) (lf 3154468903)) (node (lf 14698569923) (lf 136347495596090) (lf 14698569923) (lf 14698569923)) (node (lf 1720444884563640382) (lf 1080992568865325162) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 12147957909) (lf 1117002668079775816) (lf 765693306419363860) (lf 12147957909)) (node (lf 2039991) (lf 1026915281496997932) (lf 2039991) (lf 2039991)) (node (lf 745557) (lf 1035947773948280896) (lf 745557) (lf 745557)) (node (lf 3227941) (lf 1130493676355878932) (lf 3227941) (lf 3227941))) (node (node (lf 103364831690892) (lf 1117012563684425818) (lf 7453250305681208459296) (lf 103364831690892)) (node (lf 14161633475) (lf 8265105214304626065460) (lf 14161633475) (lf 14161633475)) (node (lf 9003074083391570215076) (lf 9150639012831959007304) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3408215) (lf 1103492970386636836) (lf 3408215) (lf 3408215)))) (node (node (node (lf 2483200005) (lf 94567328596012) (lf 7010429355525432049672) (lf 2483200005)) (node (lf 1450149) (lf 900803493995544600) (lf 1450149) (lf 1450149)) (node (lf 7449747535) (lf 1008906380545622070) (lf 7449747535) (lf 7449747535)) (node (lf 2007267) (lf 1117024657037197396) (lf 2007267) (lf 2007267))) (node (node (lf 1695879) (lf 9328754746) (lf 8191264170624869285896) (lf 1695879)) (node (lf 11879686289) (lf 8412535047308448284716) (lf 11879686289) (lf 11879686289)) (node (lf 52232641372183) (lf 126459138834490) (lf 52232641372183) (lf 52232641372183)) (node (lf 3293443) (lf 1103469878763061256) (lf 3293443) (lf 3293443))) (node (node (lf 963853893275631750) (lf 136348502523980) (lf 8191048005539336503318) (lf 963853893275631750)) (node (lf 11584834533905444192282) (lf 8412535051706494795828) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 105785658228184424664121374) (lf 1117019164310962240) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3178801) (lf 1130493676490096662) (lf 3178801) (lf 3178801))) (node (node (lf 53330676293657) (lf 128658296627306) (lf 792723700276658212) (lf 53330676293657)) (node (lf 125357748953220) (lf 126455917822004) (lf 125357748953220) (lf 125357748953220)) (node (lf 197920146980936) (lf 126458199195724) (lf 197920146980936) (lf 197920146980936)) (node (lf 3391851) (lf 1130507971483648042) (lf 3391851) (lf 3391851)))) (node (node (node (lf 188423) (lf 819754091852234763) (lf 6125012661583527231496) (lf 188423)) (node (lf 94569476931722) (lf 83571340050456) (lf 94569476931722) (lf 94569476931722)) (node (lf 53331750412365) (lf 105558217064506) (lf 53331750412365) (lf 53331750412365)) (node (lf 2023543) (lf 9150639020528540401750) (lf 2023543) (lf 2023543))) (node (node (lf 11879456909) (lf 128652189450298) (lf 7453205258689818394636) (lf 11879456909)) (node (lf 12282388643) (lf 900814488574951468) (lf 12282388643) (lf 12282388643)) (node (lf 53332287348761) (lf 8043681241621995257920) (lf 53332287348761) (lf 53332287348761)) (node (lf 3293453) (lf 134699301928968) (lf 3293453) (lf 3293453))) (node (node (lf 10330573011789929414664) (lf 15436144724) (lf 7453340372176197894166) (lf 10330573011789929414664)) (node (lf 69823216705591) (lf 7896071253637961613364) (lf 69823216705591) (lf 69823216705591)) (node (lf 6510288929) (lf 963880277192114248) (lf 6510288929) (lf 6510288929)) (node (lf 3391803) (lf 1130496975293464602) (lf 3391803) (lf 3391803))) (node (node (lf 2886000675) (lf 136348502573176) (lf 909818389160575014) (lf 2886000675)) (node (lf 44535120453641) (lf 7379562420672666271798) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906726117) (lf 1117015860944044108) (lf 15906726117) (lf 15906726117)) (node (lf 3408249) (lf 134701986283568) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 286731) (lf 83572212318232) (lf 134704133701702) (lf 286731)) (node (lf 12148056227) (lf 8264961083723387158552) (lf 8191264189316566958122) (lf 12148056227)) (node (lf 58829174317131) (lf 963870381587398710) (lf 58829174317131) (lf 58829174317131)) (node (lf 131957436268750) (lf 1053959967663112276) (lf 131957436268750) (lf 131957436268750))) (node (node (lf 614411) (lf 100059450884107) (lf 7453232278088559411208) (lf 614411)) (node (lf 130304007577741) (lf 8412724187497681911832) (lf 130304007577741) (lf 130304007577741)) (node (lf 1080978823360086160) (lf 123151745384506) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 2105595) (lf 9150666047623862812768) (lf 2105595) (lf 2105595))) (node (node (lf 14161240211) (lf 105562445430848) (lf 5903633724897170210836) (lf 14161240211)) (node (lf 11437512780695877238806) (lf 1080958476085788716) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 52232909905947) (lf 1026926274868314176) (lf 52232909905947) (lf 52232909905947)) (node (lf 3522841) (lf 1130514566540247052) (lf 3522841) (lf 3522841))) (node (node (lf 119857170497674) (lf 1080981567373705302) (lf 765696604954247194) (lf 119857170497674)) (node (lf 17248559295) (lf 1080962874132234292) (lf 17248559295) (lf 17248559295)) (node (lf 15504007363) (lf 8855446071655795523656) (lf 15504007363) (lf 15504007363)) (node (lf 3293511) (lf 137999447277600) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1597579) (lf 1116976278524854279) (lf 1130534362313244752) (lf 1597579)) (node (lf 1324087979878400006) (lf 864774696439644184) (lf 909831584239665214) (lf 1324087979878400006)) (node (lf 1053962173398212746) (lf 1116992771199762486) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 1085498367919390896) (lf 126459138834516) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 647185) (lf 1053942377423388726) (lf 8191210127429340741640) (lf 647185)) (node (lf 7449468967) (lf 810742494819418156) (lf 7449468967) (lf 7449468967)) (node (lf 5704933397) (lf 1026938369496236090) (lf 5704933397) (lf 5704933397)) (node (lf 17249018081) (lf 131956831404144) (lf 17249018081) (lf 17249018081))) (node (node (lf 30238247673875) (lf 117656804573260) (lf 855765298966937620) (lf 30238247673875)) (node (lf 2039989) (lf 8855491092258906521644) (lf 2039989) (lf 2039989)) (node (lf 696397) (lf 981890280339488832) (lf 696397) (lf 696397)) (node (lf 3260711) (lf 1130500273425743892) (lf 3260711) (lf 3260711))) (node (node (lf 2214846487) (lf 1053965467436007520) (lf 909815090625691680) (lf 2214846487)) (node (lf 46734412161093) (lf 8412697181293080428596) (lf 46734412161093) (lf 46734412161093)) (node (lf 135255904018658) (lf 1117002667207360584) (lf 135255904018658) (lf 135255904018658)) (node (lf 3293535) (lf 1130525563267301412) (lf 3293535) (lf 3293535)))) (node (node (node (lf 10000343173) (lf 94563100622859) (lf 666607517547266056) (lf 10000343173)) (node (lf 96768164659336) (lf 1035937875659128856) (lf 96768164659336) (lf 96768164659336)) (node (lf 6375989319) (lf 9150611981338590085174) (lf 6375989319) (lf 6375989319)) (node (lf 2023635) (lf 9150566962934502342742) (lf 2023635) (lf 2023635))) (node (node (lf 2214731789) (lf 117657073008698) (lf 7453151215494289850380) (lf 2214731789)) (node (lf 12953460881) (lf 819749698637578284) (lf 12953460881) (lf 12953460881)) (node (lf 135254830145746) (lf 128658296356922) (lf 135254830145746) (lf 135254830145746)) (node (lf 3514795) (lf 1130494775062216712) (lf 3514795) (lf 3514795))) (node (node (lf 1253401) (lf 117656804573268) (lf 8191075027137100775446) (lf 1253401)) (node (lf 1548461) (lf 864790088797077556) (lf 1548461) (lf 1548461)) (node (lf 123710025162959) (lf 9150666030031676768320) (lf 123710025162959) (lf 123710025162959)) (node (lf 3309873) (lf 1130507970141470742) (lf 3309873) (lf 3309873))) (node (node (lf 87046201075363972919787536) (lf 136354878021752) (lf 7453367401470543560740) (lf 87046201075363972919787536)) (node (lf 98530627489893313900199942) (lf 900819985864540214) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1630363545429098570) (lf 117656200593484) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3309935) (lf 1130517867088445482) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1237127) (lf 98961147199499) (lf 693629114103578632) (lf 1237127)) (node (lf 1417261) (lf 1026904284635758616) (lf 1417261) (lf 1417261)) (node (lf 62127843418185) (lf 1008911876090232890) (lf 62127843418185) (lf 62127843418185)) (node (lf 8523800663) (lf 8412724223781565628506) (lf 8523800663) (lf 8523800663))) (node (node (lf 14026940553) (lf 8456192011) (lf 7453232280287582666764) (lf 14026940553)) (node (lf 29140480991253) (lf 1035937877001306156) (lf 29140480991253) (lf 29140480991253)) (node (lf 53332287332425) (lf 8855337980866691924032) (lf 53332287332425) (lf 53332287332425)) (node (lf 3244303) (lf 1130534357481406472) (lf 3244303) (lf 3244303))) (node (node (lf 84122774184073) (lf 131950455947348) (lf 882787996242837526) (lf 84122774184073)) (node (lf 69823216672799) (lf 8633941016587685855284) (lf 69823216672799) (lf 69823216672799)) (node (lf 141302345375905) (lf 126457259655240) (lf 141302345375905) (lf 141302345375905)) (node (lf 3211583) (lf 137999044624410) (lf 3211583) (lf 3211583))) (node (node (lf 12013838499) (lf 774702704428941336) (lf 909818390100131878) (lf 12013838499)) (node (lf 48933703852101) (lf 8043645207327418089526) (lf 48933703852101) (lf 48933703852101)) (node (lf 15906676909) (lf 1080989262411497548) (lf 15906676909) (lf 15906676909)) (node (lf 3506553) (lf 1130534360165761072) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 548899) (lf 83567984181255) (lf 134705073340486) (lf 548899)) (node (lf 11611185285) (lf 9150404799263056248856) (lf 8191210149419573297200) (lf 11611185285)) (node (lf 58829174300739) (lf 126456051630134) (lf 58829174300739) (lf 58829174300739)) (node (lf 7584211025) (lf 1008926169741606996) (lf 7584211025) (lf 7584211025))) (node (node (lf 1663115) (lf 100064618446902) (lf 765686708141637640) (lf 1663115)) (node (lf 8707655931444491223180) (lf 1035953268822147096) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1728595) (lf 131948912148538) (lf 1728595) (lf 1728595)) (node (lf 2105581) (lf 1117019166726881380) (lf 2105581) (lf 2105581))) (node (node (lf 29138736029701) (lf 109960223162440) (lf 675621313871790100) (lf 29138736029701)) (node (lf 12819292311) (lf 9150548925446248644652) (lf 12819292311) (lf 12819292311)) (node (lf 122610245001371) (lf 1116998268757901376) (lf 122610245001371) (lf 122610245001371)) (node (lf 3277083) (lf 1130525561656688652) (lf 3277083) (lf 3277083))) (node (node (lf 10403094669) (lf 117656804900950) (lf 7453340374375221149722) (lf 10403094669)) (node (lf 17248559265) (lf 981883680853753908) (lf 17248559265) (lf 17248559265)) (node (lf 6778806309) (lf 8634103157169387765832) (lf 6778806309) (lf 6778806309)) (node (lf 3260747) (lf 1130525562998865952) (lf 3260747) (lf 3260747)))) (node (node (node (lf 7158066364012550996100) (lf 83571944439832) (lf 5534653800828964536328) (lf 7158066364012550996100)) (node (lf 15503646887) (lf 8265006119719660945432) (lf 936856480001867844) (lf 15503646887)) (node (lf 5436448843) (lf 9150548930943806783542) (lf 5436448843) (lf 5436448843)) (node (lf 974947) (lf 125352782102612) (lf 974947) (lf 974947))) (node (node (lf 385055) (lf 1116992772206690358) (lf 882780299661443080) (lf 385055)) (node (lf 62126769446959) (lf 8043591158634331406380) (lf 62126769446959) (lf 62126769446959)) (node (lf 5704818709) (lf 126458467663930) (lf 5704818709) (lf 5704818709)) (node (lf 1157561459784024256) (lf 1117021358905032810) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 84022336846697872777953286) (lf 123154362794060) (lf 81369766608916) (lf 84022336846697872777953286)) (node (lf 2039961) (lf 1080958477025542188) (lf 2039961) (lf 2039961)) (node (lf 69825498701911) (lf 1008911878103760960) (lf 69825498701911) (lf 69825498701911)) (node (lf 3195179) (lf 1103492969312894996) (lf 3195179) (lf 3195179))) (node (node (lf 4228112411) (lf 1117015862219309152) (lf 8191264183819008819232) (lf 4228112411)) (node (lf 97926681115941660810297348) (lf 1035951071677906996) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 135255904018598) (lf 125351037141068) (lf 135255904018598) (lf 135255904018598)) (node (lf 3342691) (lf 1130507971215212582) (lf 3342691) (lf 3342691)))) (node (node (node (lf 11074117765) (lf 963864887586111532) (lf 7010438362724686807048) (lf 11074117765)) (node (lf 58827831877675) (lf 83568521478168) (lf 58827831877675) (lf 58827831877675)) (node (lf 14966989007) (lf 126456052039734) (lf 14966989007) (lf 14966989007)) (node (lf 2056371) (lf 9150593984532266614870) (lf 2056371) (lf 2056371))) (node (node (lf 3288473609) (lf 123151745237003) (lf 675616915825278988) (lf 3288473609)) (node (lf 1080969475564863632) (lf 1053936877918699564) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 135254830145686) (lf 1117021358502264890) (lf 135254830145686) (lf 135254830145686)) (node (lf 3211529) (lf 1130507969201946632) (lf 3211529) (lf 3211529))) (node (node (lf 18143619768329) (lf 123151745449991) (lf 747680007421476886) (lf 18143619768329)) (node (lf 35738356244511) (lf 963869282075623476) (lf 35738356244511) (lf 35738356244511)) (node (lf 123160269340878) (lf 981894675969966152) (lf 123160269340878) (lf 123160269340878)) (node (lf 3473717) (lf 1130514567211335702) (lf 3473717) (lf 3473717))) (node (node (lf 12953329809) (lf 1117021359777448042) (lf 909817290588504100) (lf 12953329809)) (node (lf 12027664488512300269574) (lf 981884780365168694) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 131407411962059) (lf 1053962166686400588) (lf 131407411962059) (lf 131407411962059)) (node (lf 3457393) (lf 1130534359763107882) (lf 3457393) (lf 3457393)))) (node (node (node (lf 79791760533807327459983364) (lf 98965375320116) (lf 7010483398720960593928) (lf 79791760533807327459983364)) (node (lf 26941055082509) (lf 1116976278525345816) (lf 26941055082509) (lf 26941055082509)) (node (lf 101553310987325458780586000) (lf 1080969471201902650) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16712130775) (lf 1080990369036763226) (lf 16712130775) (lf 16712130775))) (node (node (lf 1204243) (lf 105558217064459) (lf 765688908372852748) (lf 1204243)) (node (lf 12148170917) (lf 981879282807177260) (lf 12148170917) (lf 12148170917)) (node (lf 48933972287513) (lf 963875879145537600) (lf 48933972287513) (lf 48933972287513)) (node (lf 3490065) (lf 1130491476795719692) (lf 3490065) (lf 3490065))) (node (node (lf 10268893321) (lf 136347495596043) (lf 7674755344256643710998) (lf 10268893321)) (node (lf 1573055) (lf 8265042163909842763828) (lf 1573055) (lf 1573055)) (node (lf 1153045214564843680) (lf 109959619182664) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3375425) (lf 137999044771866) (lf 3375425) (lf 3375425))) (node (node (lf 15235113123) (lf 810731500911099928) (lf 7010555475006696325162) (lf 15235113123)) (node (lf 4899512329) (lf 8633941017687197483062) (lf 4899512329) (lf 4899512329)) (node (lf 62129856929871) (lf 131956831289420) (lf 62129856929871) (lf 62129856929871)) (node (lf 3416479) (lf 1130514569895690302) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1204357) (lf 83571944095768) (lf 1130517869235929162) (lf 1204357)) (node (lf 15369281669) (lf 83568521330712) (lf 909823887658270768) (lf 15369281669)) (node (lf 99740291233317385855918090) (lf 100064014467126) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1657386792661942320) (lf 1117012562409111636) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 81000834017446539126980612) (lf 100064886947894) (lf 7010555456314998652936) (lf 81000834017446539126980612)) (node (lf 3288719403) (lf 1080990364607578136) (lf 3288719403) (lf 3288719403)) (node (lf 102157552558725185994768402) (lf 123151745450042) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1941693) (lf 1053967665586847844) (lf 1941693) (lf 1941693))) (node (node (lf 10182981044251920580612) (lf 1026930675532202056) (lf 720657310145576980) (lf 10182981044251920580612)) (node (lf 1499317) (lf 1035953270164324396) (lf 1499317) (lf 1499317)) (node (lf 1126021967331803290) (lf 9150548936441364922432) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3244321) (lf 1130488178797658132) (lf 3244321) (lf 3244321))) (node (node (lf 12684894349) (lf 126458468065370) (lf 909811793030365210) (lf 12684894349)) (node (lf 5033746499) (lf 1053941275965423668) (lf 5033746499) (lf 5033746499)) (node (lf 130307497435301) (lf 1080990367828803656) (lf 130307497435301) (lf 130307497435301)) (node (lf 3227987) (lf 1103478676735262756) (lf 3227987) (lf 3227987)))) (node (node (node (lf 2483101701) (lf 810742500255236140) (lf 7453115184498247565320) (lf 2483101701)) (node (lf 11208532105) (lf 8855301930079440338968) (lf 114355115524166) (lf 11208532105)) (node (lf 1695823) (lf 8634058111277509328950) (lf 1695823) (lf 1695823)) (node (lf 679987) (lf 15436070996) (lf 679987) (lf 679987))) (node (node (lf 1187979) (lf 105562444922938) (lf 74772696842248) (lf 1187979)) (node (lf 11215908654132681342992) (lf 7084369473998944649260) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 48934106587159) (lf 1026943867054456890) (lf 48934106587159) (lf 48934106587159)) (node (lf 3219847) (lf 1130484879457419272) (lf 3219847) (lf 3219847))) (node (node (lf 118207768879251) (lf 15435661323) (lf 1071938082557329428) (lf 118207768879251)) (node (lf 1414164371814629418) (lf 819754093328646196) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 69825364451359) (lf 9150611986836148224064) (lf 69825364451359) (lf 69825364451359)) (node (lf 3326251) (lf 1130534358286712852) (lf 3326251) (lf 3326251))) (node (node (lf 6375858207) (lf 1080989262411497483) (lf 7453250307880231714852) (lf 6375858207)) (node (lf 109964384813188) (lf 8855464075059188760628) (lf 109964384813188) (lf 109964384813188)) (node (lf 8121000009) (lf 136347495596108) (lf 8121000009) (lf 8121000009)) (node (lf 3539301) (lf 137999850078246) (lf 3539301) (lf 3539301)))) (node (node (node (lf 13221798021) (lf 1053936880133685292) (lf 7674521149379438624776) (lf 13221798021)) (node (lf 90068884478223274941366282) (lf 126454038364184) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16040845519) (lf 9150666024534118629430) (lf 16040845519) (lf 16040845519)) (node (lf 9224480056518695862450) (lf 8855464093750886432854) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 5436219409) (lf 15436177466) (lf 693631313126834188) (lf 5436219409)) (node (lf 3959873587) (lf 864785692092792876) (lf 3959873587) (lf 3959873587)) (node (lf 66526426882133) (lf 136347898544186) (lf 66526426882133) (lf 66526426882133)) (node (lf 3326217) (lf 1103492968507588616) (lf 3326217) (lf 3326217))) (node (node (lf 48930482233365) (lf 125353386082388) (lf 765694405930991638) (lf 48930482233365)) (node (lf 69823350956087) (lf 126455917264948) (lf 69823350956087) (lf 69823350956087)) (node (lf 6510338129) (lf 1053952271081635912) (lf 6510338129) (lf 6510338129)) (node (lf 3408183) (lf 1130534358420930582) (lf 3408183) (lf 3408183))) (node (node (lf 1008911880453030032) (lf 1117024658043895920) (lf 7453340380972290916390) (lf 1008911880453030032)) (node (lf 4899528773) (lf 1053942375476838454) (lf 4899528773) (lf 4899528773)) (node (lf 9224444023324234301610) (lf 1026943867054456908) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3424627) (lf 138000521019440) (lf 3424627) (lf 3424627)))) (node (node (node (lf 13490004101) (lf 1026919677798285323) (lf 8191075019440519381000) (lf 13490004101)) (node (lf 97318390292645) (lf 1035945572240637976) (lf 97318390292645) (lf 97318390292645)) (node (lf 132505178595529) (lf 109956800512058) (lf 132505178595529) (lf 132505178595529)) (node (lf 16577650871) (lf 1117012562812010586) (lf 16577650871) (lf 16577650871))) (node (node (lf 10134659219) (lf 963875882433953856) (lf 792710506137124876) (lf 10134659219)) (node (lf 9002857884217955877012) (lf 1053936877918847020) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 66526963769369) (lf 126456722718784) (lf 66526963769369) (lf 66526963769369)) (node (lf 3277077) (lf 1130496974353940492) (lf 3277077) (lf 3277077))) (node (node (lf 720660063086346376) (lf 1008923973335646294) (lf 8191291199919214952470) (lf 720660063086346376)) (node (lf 35738356162593) (lf 900818889976905780) (lf 35738356162593) (lf 35738356162593)) (node (lf 7181459523) (lf 8855401035659521736776) (lf 7181459523) (lf 7181459523)) (node (lf 3506497) (lf 1130493677161185312) (lf 3506497) (lf 3506497))) (node (node (lf 55528894275619) (lf 8412526029114077249560) (lf 7453340383171314171946) (lf 55528894275619)) (node (lf 5973286921) (lf 900819986669961270) (lf 5973286921) (lf 5973286921)) (node (lf 69826438324271) (lf 1117021358502264908) (lf 69826438324271) (lf 69826438324271)) (node (lf 3441023) (lf 1130534361105285182) (lf 3441023) (lf 3441023)))))) (node (node (node (node (node (lf 286725) (lf 774702708119928856) (lf 1130525565414785092) (lf 286725)) (node (lf 10773348923200854310916) (lf 819738700165857304) (lf 93464394514474) (lf 10773348923200854310916)) (node (lf 114362699776136) (lf 9150485880549023481910) (lf 114362699776136) (lf 114362699776136)) (node (lf 131407411994831) (lf 1008923970718318676) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 106507) (lf 98964502642699) (lf 6272640657369000624136) (lf 106507)) (node (lf 130303739125925) (lf 8412697165899917639704) (lf 130303739125925) (lf 130303739125925)) (node (lf 132506252353681) (lf 5637767226) (lf 132506252353681) (lf 132506252353681)) (node (lf 140754200477940) (lf 1080990369439416416) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 12013723795) (lf 1053947875249963072) (lf 7674755338759085572108) (lf 12013723795)) (node (lf 11437260579116744491030) (lf 1008900880974118956) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 6376087579) (lf 963875879145603136) (lf 6376087579) (lf 6376087579)) (node (lf 3293463) (lf 134699570216972) (lf 3293463) (lf 3293463))) (node (node (lf 10404369013426501148682) (lf 126458199195659) (lf 7453232287984164061210) (lf 10404369013426501148682)) (node (lf 12953575613) (lf 1026919677798481972) (lf 12953575613) (lf 12953575613)) (node (lf 15369789635) (lf 8412724213885960978504) (lf 15369789635) (lf 15369789635)) (node (lf 3211591) (lf 1130507970812559392) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1597575) (lf 1026904284635267083) (lf 1130534361910591562) (lf 1597575)) (node (lf 1368103) (lf 1116976278525132824) (lf 104459510792254) (lf 1368103)) (node (lf 129207314768067) (lf 126456051695670) (lf 129207314768067) (lf 129207314768067)) (node (lf 141303419117745) (lf 1080987063388209236) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 139275) (lf 1026920777309929483) (lf 855758700689211400) (lf 139275)) (node (lf 4228243499) (lf 1053925884144992280) (lf 4228243499) (lf 4228243499)) (node (lf 14698569875) (lf 8456405050) (lf 14698569875) (lf 14698569875)) (node (lf 1720444884563509310) (lf 1117021365884354666) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 12147925125) (lf 109960223506504) (lf 7010555462912068419604) (lf 12147925125)) (node (lf 16711606425) (lf 1080990365949755436) (lf 16711606425) (lf 16711606425)) (node (lf 745549) (lf 8634058116775067467840) (lf 745549) (lf 745549)) (node (lf 3162407) (lf 1130494775867523092) (lf 3162407) (lf 3162407))) (node (node (lf 103364428988556) (lf 1026943867054456839) (lf 7453277327278972731424) (lf 103364428988556)) (node (lf 15235375299) (lf 8412679166894570913844) (lf 15235375299) (lf 15235375299)) (node (lf 1099008066820014244) (lf 1053952272424058952) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3211615) (lf 1130514568150859812) (lf 3211615) (lf 3211615)))) (node (node (node (lf 4630683653) (lf 864785695783780396) (lf 7231790284410349322248) (lf 4630683653)) (node (lf 11879620745) (lf 7896107267041817853976) (lf 11879620745) (lf 11879620745)) (node (lf 5302214727) (lf 1035953270835413046) (lf 5302214727) (lf 5302214727)) (node (lf 2007251) (lf 131949851967572) (lf 2007251) (lf 2007251))) (node (node (lf 113259362467974) (lf 5637619723) (lf 936823495189987336) (lf 113259362467974)) (node (lf 16174686381) (lf 8633895976193365557292) (lf 16174686381) (lf 16174686381)) (node (lf 103367511432038939215151126) (lf 1053967664244621370) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3318163) (lf 1130491476527284232) (lf 3318163) (lf 3318163))) (node (node (lf 7896026202252887867526) (lf 136347495530507) (lf 7010483406417541988374) (lf 7896026202252887867526)) (node (lf 1581245) (lf 1035927981933379636) (lf 1581245) (lf 1581245)) (node (lf 105785658223678075989245982) (lf 126456723128384) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3211569) (lf 1130494776001740822) (lf 3211569) (lf 3211569))) (node (node (lf 10625612834976808763408) (lf 131956831289351) (lf 855774093852000292) (lf 10625612834976808763408)) (node (lf 43435608825923) (lf 1053941277307781172) (lf 43435608825923) (lf 43435608825923)) (node (lf 1621361844068057160) (lf 1053959967663112268) (lf 1621361844068057160) (lf 1621361844068057160)) (node (lf 3441003) (lf 138000118366250) (lf 3441003) (lf 3441003)))) (node (node (node (lf 319495) (lf 98959939239947) (lf 6272586614173472079880) (lf 319495)) (node (lf 128654404575370) (lf 963853888913047576) (lf 128654404575370) (lf 128654404575370)) (node (lf 53331750412361) (lf 105558753935418) (lf 53331750412361) (lf 53331750412361)) (node (lf 8523817079) (lf 9150666042126304673878) (lf 8523817079) (lf 8523817079))) (node (node (lf 14026940557) (lf 131948912001035) (lf 7010501415318493364236) (lf 14026940557)) (node (lf 12282388627) (lf 900814489111822380) (lf 12282388627) (lf 12282388627)) (node (lf 66526426882121) (lf 8265042170506912530496) (lf 66526426882121) (lf 66526426882121)) (node (lf 3326221) (lf 137997836812296) (lf 3326221) (lf 3326221))) (node (node (lf 10330573015638421454856) (lf 15435726859) (lf 855766398478565398) (lf 10330573015638421454856)) (node (lf 69823216705583) (lf 8265006135112823734324) (lf 69823216705583) (lf 69823216705583)) (node (lf 53332287299617) (lf 981894675970031688) (lf 53332287299617) (lf 53332287299617)) (node (lf 3440955) (lf 1130500273828397082) (lf 3440955) (lf 3440955))) (node (node (lf 3422871587) (lf 136348771008632) (lf 91265371258918) (lf 3422871587)) (node (lf 5973286983) (lf 864791189114060854) (lf 5973286983) (lf 5973286983)) (node (lf 15906726061) (lf 123153758814284) (lf 15906726061) (lf 15906726061)) (node (lf 3424633) (lf 138000521166896) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 548875) (lf 864774695634010123) (lf 138002668585030) (lf 548875)) (node (lf 15369281699) (lf 8412535036313332006936) (lf 855780690921766960) (lf 15369281699)) (node (lf 50032947060803) (lf 981884780365316150) (lf 50032947060803) (lf 50032947060803)) (node (lf 131957436235982) (lf 1080981565829988436) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 1155211) (lf 100064886734902) (lf 747672310840082440) (lf 1155211)) (node (lf 130303739076749) (lf 1035951069798858776) (lf 130303739076749) (lf 130303739076749)) (node (lf 1080987069898670224) (lf 125351037075514) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 2056429) (lf 1117015861346893920) (lf 2056429) (lf 2056429))) (node (node (lf 1220629) (lf 109960223096904) (lf 6272568606372032331796) (lf 1220629)) (node (lf 11437512784544503480342) (lf 1116987273641623596) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 52232909840411) (lf 126456722784320) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162395) (lf 1130517865075179532) (lf 3162395) (lf 3162395))) (node (node (lf 10805797013) (lf 1080981565829988363) (lf 8781415875692177211418) (lf 10805797013)) (node (lf 106115691323553) (lf 1116991671688069172) (lf 106115691323553) (lf 106115691323553)) (node (lf 15504007331) (lf 9150593976835685220424) (lf 15504007331) (lf 15504007331)) (node (lf 3342663) (lf 1130514567882424352) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1335443) (lf 1116976279532273688) (lf 134706147213400) (lf 1335443)) (node (lf 1324087980348203014) (lf 864774696976515096) (lf 8191264200311683235902) (lf 1324087980348203014)) (node (lf 1053962173196812426) (lf 100064014532662) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 9445818464107209818288) (lf 1053967664244621396) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 253963) (lf 1053942375476805643) (lf 8781505937789120135176) (lf 253963)) (node (lf 7449600047) (lf 7379508371979579588652) (lf 7449600047) (lf 7449600047)) (node (lf 5973385285) (lf 117656200593466) (lf 5973385285) (lf 5973385285)) (node (lf 17248952545) (lf 136354877915256) (lf 17248952545) (lf 17248952545))) (node (node (lf 30238650343447) (lf 117653516156939) (lf 882786895523250196) (lf 30238650343447)) (node (lf 1581209) (lf 9150638997438796218412) (lf 1581209) (lf 1581209)) (node (lf 1826911) (lf 8412724209487914467392) (lf 1826911) (lf 1826911)) (node (lf 3309863) (lf 1130507970007253012) (lf 3309863) (lf 3309863))) (node (node (lf 4228128799) (lf 1117015860944044039) (lf 87966836375584) (lf 4228128799)) (node (lf 55530505183301) (lf 1035947773142974516) (lf 55530505183301) (lf 55530505183301)) (node (lf 1108016365720846502) (lf 117653516222540) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3318163) (lf 1130534359360454692) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11074084997) (lf 94567328743468) (lf 5682272789415183171592) (lf 11074084997)) (node (lf 1400875) (lf 8855337958876459368472) (lf 1400875) (lf 1400875)) (node (lf 7449731143) (lf 1026920779055136822) (lf 7449731143) (lf 7449731143)) (node (lf 2023603) (lf 981902374967394390) (lf 2023603) (lf 2023603))) (node (node (lf 3288473613) (lf 119855827861562) (lf 6272568601973985820684) (lf 3288473613)) (node (lf 16174817457) (lf 864785690750566444) (lf 16174817457) (lf 16174817457)) (node (lf 122060220809366) (lf 131956831289402) (lf 122060220809366) (lf 122060220809366)) (node (lf 3547567) (lf 1130496974085505032) (lf 3547567) (lf 3547567))) (node (node (lf 18143619768341) (lf 117653516222475) (lf 6493992586751244533782) (lf 18143619768341)) (node (lf 1564735) (lf 900818886352912436) (lf 1564735) (lf 1564735)) (node (lf 122610245099727) (lf 1116998269160849472) (lf 122610245099727) (lf 122610245099727)) (node (lf 3375413) (lf 134700241305622) (lf 3375413) (lf 3375413))) (node (node (lf 10805780625) (lf 15436144766) (lf 909817289648947236) (lf 10805780625)) (node (lf 12027628456416746422278) (lf 100060658876470) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1630363545429098538) (lf 1008926169741606988) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3342703) (lf 134701583630378) (lf 3342703) (lf 3342703)))) (node (node (node (lf 1368199) (lf 98965375254580) (lf 7453178234893030866952) (lf 1368199)) (node (lf 26941055131685) (lf 126454038429720) (lf 26941055131685) (lf 26941055131685)) (node (lf 62128917192781) (lf 1026926274868150330) (lf 62128917192781) (lf 62128917192781)) (node (lf 8523800631) (lf 1008926171754922074) (lf 8523800631) (lf 8523800631))) (node (node (lf 11879587985) (lf 9329164346) (lf 7010528436916257636364) (lf 11879587985)) (node (lf 169328347856932) (lf 900814491930394668) (lf 169328347856932) (lf 169328347856932)) (node (lf 66526963769429) (lf 9150485886046581620800) (lf 66526963769429) (lf 66526963769429)) (node (lf 3260687) (lf 1130484879725854732) (lf 3260687) (lf 3260687))) (node (node (lf 10268893333) (lf 131948912214027) (lf 909809593067552790) (lf 10268893333)) (node (lf 96111964126363120197550110) (lf 900818886621462580) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 140752589668560) (lf 1053952271081701448) (lf 140752589668560) (lf 140752589668560)) (node (lf 3277119) (lf 1103492969715548186) (lf 3277119) (lf 3277119))) (node (node (lf 11476983971) (lf 7895981166252251250712) (lf 8191264187117543702566) (lf 11476983971)) (node (lf 5436416069) (lf 8265006136212335362102) (lf 5436416069) (lf 5436416069)) (node (lf 1080994218402152620) (lf 1117018059967332428) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 3539321) (lf 1130511271360757822) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 77978150488493595035746308) (lf 83571944030232) (lf 138003608223814) (lf 77978150488493595035746308)) (node (lf 15369347237) (lf 864774695634288664) (lf 909823886718713904) (lf 15369347237)) (node (lf 58829979639883) (lf 1053942375476985910) (lf 58829979639883) (lf 58829979639883)) (node (lf 7584210993) (lf 1026940568519524436) (lf 7584210993) (lf 7584210993))) (node (node (lf 1155085) (lf 100064886882358) (lf 7453250292487068925960) (lf 1155085)) (node (lf 8707709976289488486540) (lf 8855464059666025971736) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5839167571) (lf 136347495530554) (lf 5839167571) (lf 5839167571)) (node (lf 2105533) (lf 126459139047524) (lf 2105533) (lf 2105533))) (node (node (lf 46732801155093) (lf 109956800512011) (lf 8781325800401094754324) (lf 46732801155093)) (node (lf 16577454263) (lf 8412697176895033917484) (lf 16577454263) (lf 16577454263)) (node (lf 120410684874907) (lf 105561572671552) (lf 120410684874907) (lf 120410684874907)) (node (lf 3293467) (lf 1130534357749841932) (lf 3293467) (lf 3293467))) (node (node (lf 12684845205) (lf 117656200593419) (lf 8191210137324945391642) (lf 12684845205)) (node (lf 9445602264933595480224) (lf 1008905279020630068) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 6778560549) (lf 9150611991234194735176) (lf 6778560549) (lf 6778560549)) (node (lf 3178833) (lf 1130534359092019232) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1089541) (lf 83572212875288) (lf 5682227753418909384712) (lf 1089541)) (node (lf 1035927981061849222) (lf 8412580072309605793816) (lf 107758045675588) (lf 1035927981061849222)) (node (lf 44535388921869) (lf 963870384271835190) (lf 44535388921869) (lf 44535388921869)) (node (lf 974931) (lf 128658296356948) (lf 974931) (lf 974931))) (node (node (lf 647199) (lf 1116992772475125814) (lf 8191237149027105013768) (lf 647199)) (node (lf 35737416605713) (lf 8412526040109193527340) (lf 35737416605713) (lf 35737416605713)) (node (lf 12544182333624451366932) (lf 1053962166686400570) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3162371) (lf 1117024657439916144) (lf 3162371) (lf 3162371))) (node (node (lf 84023517438318590189256710) (lf 123154631229516) (lf 7674755343157132083220) (lf 84023517438318590189256710)) (node (lf 1116998272919437464) (lf 1116987274044571692) (lf 1116998272919437464) (lf 1116998272919437464)) (node (lf 52232909938767) (lf 1035953271506501696) (lf 52232909938767) (lf 52232909938767)) (node (lf 3244331) (lf 1130514567077117972) (lf 3244331) (lf 3244331))) (node (node (lf 6375596059) (lf 126459138834439) (lf 999887084515426336) (lf 6375596059)) (node (lf 125907571876035) (lf 9150593965840568942644) (lf 125907571876035) (lf 125907571876035)) (node (lf 1108016365720846502) (lf 15435726924) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3375461) (lf 137999849930790) (lf 3375461) (lf 3375461)))) (node (node (node (lf 13221601413) (lf 981879286095626284) (lf 7231799291609604079624) (lf 13221601413)) (node (lf 58827831894059) (lf 963853888912982040) (lf 58827831894059) (lf 58827831894059)) (node (lf 16040730831) (lf 8855491097756464660534) (lf 16040730831) (lf 16040730831)) (node (lf 1859795) (lf 1008923972731666518) (lf 1859795) (lf 1859795))) (node (node (lf 5435957257) (lf 123154631229498) (lf 6125012663782550487052) (lf 5435957257)) (node (lf 1466419) (lf 1080958476085575724) (lf 1466419) (lf 1466419)) (node (lf 1108007568553951382) (lf 128651317035066) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3227913) (lf 1103489669972656136) (lf 3227913) (lf 3227913))) (node (node (lf 48930482233367) (lf 123154362794068) (lf 8191102048734865047574) (lf 48930482233367)) (node (lf 69823350956091) (lf 981883680853540916) (lf 69823350956091) (lf 69823350956091)) (node (lf 122610177982670) (lf 1008916274136842312) (lf 122610177982670) (lf 122610177982670)) (node (lf 3506485) (lf 1130517865746268182) (lf 3506485) (lf 3506485))) (node (node (lf 15100813457) (lf 128651921178730) (lf 7453250308979743342630) (lf 15100813457)) (node (lf 1646665) (lf 1008906378532044854) (lf 1646665) (lf 1646665)) (node (lf 131407411765419) (lf 1080983764853276748) (lf 131407411765419) (lf 131407411765419)) (node (lf 3482023) (lf 1130507971886301232) (lf 3482023) (lf 3482023)))) (node (node (node (lf 9740205138888510980100) (lf 963869285632622644) (lf 720650711867850760) (lf 9740205138888510980100)) (node (lf 1351106279510458404) (lf 83571340115992) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 101553901283135817486237712) (lf 1116998268757737530) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16712130743) (lf 126458467958874) (lf 16712130743) (lf 16712130743))) (node (node (lf 1543675923) (lf 105562445021248) (lf 8191120057635816423436) (lf 1543675923)) (node (lf 12148170901) (lf 1008900880974053420) (lf 12148170901) (lf 12148170901)) (node (lf 66526426865689) (lf 981890277923455040) (lf 66526426865689) (lf 66526426865689)) (node (lf 3178773) (lf 1103472078054785036) (lf 3178773) (lf 3178773))) (node (node (lf 10805780629) (lf 136348770959444) (lf 909809594007109654) (lf 10805780629)) (node (lf 12886466742) (lf 1035937877538177076) (lf 12886466742) (lf 12886466742)) (node (lf 140752589553824) (lf 8043744296414825070664) (lf 140752589553824) (lf 140752589553824)) (node (lf 3408193) (lf 1130525562596212762) (lf 3408193) (lf 3408193))) (node (node (lf 8338730055520019054755) (lf 810731501447970840) (lf 7453277332776530870314) (lf 8338730055520019054755)) (node (lf 5973352521) (lf 9150449851752004452406) (lf 5973352521) (lf 5973352521)) (node (lf 69826572574799) (lf 136354877866060) (lf 69826572574799) (lf 69826572574799)) (node (lf 3359103) (lf 1130517868430622782) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 1597573) (lf 83568521052171) (lf 134703731114058) (lf 1597573)) (node (lf 125906229502117) (lf 1008889885857628184) (lf 8781650074967428808752) (lf 125906229502117)) (node (lf 99740291233317385788735498) (lf 963870381587464246) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 141303419363537) (lf 119855223881812) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 9887797121270329483274) (lf 963870384875814966) (lf 792708305905909768) (lf 9887797121270329483274)) (node (lf 3288719399) (lf 1117019161626607640) (lf 3288719399) (lf 3288719399)) (node (lf 14698602707) (lf 125351037141050) (lf 14698602707) (lf 14698602707)) (node (lf 1153058959936815292) (lf 9150666049822886068324) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 10268876947) (lf 126457260073032) (lf 7453223277486374420500) (lf 10268876947)) (node (lf 1581239) (lf 8634103141776224976940) (lf 1581239) (lf 1581239)) (node (lf 1126020317460381850) (lf 963875881829974080) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3277089) (lf 1103469879568367636) (lf 3277089) (lf 3277089))) (node (node (lf 12684796045) (lf 1053962168901124186) (lf 7453223284083444187168) (lf 12684796045)) (node (lf 13624713411) (lf 1080962874132299828) (lf 13624713411) (lf 13624713411)) (node (lf 1099008066820260036) (lf 1117019164847833160) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3391829) (lf 1130500274499485732) (lf 3391829) (lf 3391829)))) (node (node (node (lf 4630585349) (lf 819749699509993516) (lf 630578720528236552) (lf 4630585349)) (node (lf 1450151) (lf 9150449835259330035736) (lf 122052099637318) (lf 1450151)) (node (lf 5436465227) (lf 981884782781349942) (lf 5436465227) (lf 5436465227)) (node (lf 1666396739890462770) (lf 1080992560946430036) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1187975) (lf 109960223064122) (lf 999873890375745544) (lf 1187975)) (node (lf 11216124826914795126800) (lf 819749695282135084) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 52232775721031) (lf 1053965465221333050) (lf 52232775721031) (lf 52232775721031)) (node (lf 3227907) (lf 1103464381204840456) (lf 3227907) (lf 3227907))) (node (node (lf 118209782161559) (lf 15436177484) (lf 6272586621870053474326) (lf 118209782161559)) (node (lf 1414164371814629402) (lf 819754093865517108) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 69825364418639) (lf 1026926276613275712) (lf 69825364418639) (lf 69825364418639)) (node (lf 3391789) (lf 1130488178931875862) (lf 3391789) (lf 3391789))) (node (node (lf 1318945) (lf 1117018061242564708) (lf 765702102512386084) (lf 1318945)) (node (lf 1026930679425286276) (lf 1026919679543509044) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 8121098313) (lf 8456405068) (lf 8121098313) (lf 8121098313)) (node (lf 3211625) (lf 1130525563401519142) (lf 3211625) (lf 3211625)))) (node (node (node (lf 7231862348606289805445) (lf 1116987274916986924) (lf 675614716802023432) (lf 7231862348606289805445)) (node (lf 90068884532267570048622602) (lf 1053925882802569240) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1071978771065200842) (lf 1080963974583681078) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 2040053) (lf 1026938371241181270) (lf 2040053) (lf 2040053))) (node (node (lf 82209907429036952849055752) (lf 128649974464519) (lf 7453178237092054122508) (lf 82209907429036952849055752)) (node (lf 3959840787) (lf 8633941012189639344172) (lf 3959840787) (lf 3959840787)) (node (lf 48934106603545) (lf 900825483691229248) (lf 48934106603545) (lf 48934106603545)) (node (lf 3178765) (lf 1130514566271811592) (lf 3178765) (lf 3178765))) (node (node (lf 48929945329673) (lf 125351037141003) (lf 7010555464011580047382) (lf 48929945329673)) (node (lf 69823350956079) (lf 1053941275965210676) (lf 69823350956079) (lf 69823350956079)) (node (lf 6510338081) (lf 1080973869248512072) (lf 6510338081) (lf 6510338081)) (node (lf 3424567) (lf 1130491477735243802) (lf 3424567) (lf 3424567))) (node (node (lf 1335331) (lf 1117024658312331376) (lf 855775194571587622) (lf 1335331)) (node (lf 40136939708425) (lf 1080963973643714614) (lf 40136939708425) (lf 40136939708425)) (node (lf 9224435015574619766954) (lf 126458870366284) (lf 9224435015574619766954) (lf 9224435015574619766954)) (node (lf 3539315) (lf 1103492971191943216) (lf 3539315) (lf 3539315)))) (node (node (node (lf 13490069641) (lf 126455917895732) (lf 7010501413119470108680) (lf 13490069641)) (node (lf 103915728511147) (lf 8634040080386325397528) (lf 103915728511147) (lf 103915728511147)) (node (lf 132506252353743) (lf 1008916274136809530) (lf 132506252353743) (lf 132506252353743)) (node (lf 1117028512710705334) (lf 1035953273653985376) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 10403094675) (lf 963875879145439243) (lf 7231979437793722482700) (lf 10403094675)) (node (lf 1499191) (lf 1080958476085723180) (lf 1499191) (lf 1499191)) (node (lf 66526426767385) (lf 1053947873035124800) (lf 66526426767385) (lf 66526426767385)) (node (lf 3162391) (lf 1103478675124649996) (lf 3162391) (lf 3162391))) (node (node (lf 1269787) (lf 1008923970718318603) (lf 999881586957287446) (lf 1269787)) (node (lf 175926223028272) (lf 98961684267060) (lf 175926223028272) (lf 175926223028272)) (node (lf 7181459491) (lf 9150548940839411433544) (lf 7181459491) (lf 7181459491)) (node (lf 3522881) (lf 1130494776672829472) (lf 3522881) (lf 3522881))) (node (node (lf 29140078338053) (lf 1035926880542687256) (lf 855777393594843178) (lf 29140078338053)) (node (lf 114912455598217) (lf 8265042165009354391606) (lf 114912455598217) (lf 114912455598217)) (node (lf 13503521126143666798638) (lf 1117024657037197388) (lf 13503521126143666798638) (lf 13503521126143666798638)) (node (lf 3473791) (lf 134703328313412) (lf 3473791) (lf 3473791)))))) (node (node (node (node (node (lf 548869) (lf 819738704125280280) (lf 134703730999366) (lf 548869)) (node (lf 10773348927598900822020) (lf 819738700702728216) (lf 7674755355251759988778) (lf 10773348927598900822020)) (node (lf 1663051) (lf 900819989488533558) (lf 1663051) (lf 1663051)) (node (lf 1080995317913796814) (lf 1026938369496236116) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 221195) (lf 98965375664180) (lf 7010510420318724866056) (lf 221195)) (node (lf 130303739125901) (lf 8634058094784834912280) (lf 130303739125901) (lf 130303739125901)) (node (lf 1080987069898670280) (lf 117653516156986) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 2056427) (lf 126458870612064) (lf 2056427) (lf 2056427))) (node (node (lf 14161207443) (lf 1116998270033264704) (lf 909804096448970764) (lf 14161207443)) (node (lf 11437512784544503578662) (lf 1026915279752036396) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6107586587) (lf 981890277923520576) (lf 6107586587) (lf 6107586587)) (node (lf 3408153) (lf 137998105100300) (lf 3408153) (lf 3408153))) (node (node (lf 85232590957989897410068490) (lf 126458199629910) (lf 765696603746287642) (lf 85232590957989897410068490)) (node (lf 12953575601) (lf 126455917412404) (lf 12953575601) (lf 12953575601)) (node (lf 15369789603) (lf 1035951073020084296) (lf 15369789603) (lf 15369789603)) (node (lf 3227975) (lf 1130511269347491872) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1204363) (lf 1080947482513244184) (lf 138002668650576) (lf 1204363)) (node (lf 10846928735012479320070) (lf 83571339903000) (lf 999903577189695550) (lf 10846928735012479320070)) (node (lf 981897982089117834) (lf 1053942375477051446) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1153054011731837136) (lf 1117015860944044116) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 253969) (lf 1026920779927552054) (lf 7453340364479616499720) (lf 253969)) (node (lf 7449468971) (lf 9150666008041444212760) (lf 7449468971) (lf 7449468971)) (node (lf 5973385299) (lf 981902372551442490) (lf 5973385299) (lf 5973385299)) (node (lf 1720444884026638398) (lf 128658296520810) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 810731505810817156) (lf 9060384844) (lf 7453277320681902964756) (lf 810731505810817156)) (node (lf 1581237) (lf 1117019162968784940) (lf 1581237) (lf 1581237)) (node (lf 794709) (lf 8855419045659984740416) (lf 794709) (lf 794709)) (node (lf 3211559) (lf 1130496974890811412) (lf 3211559) (lf 3211559))) (node (node (lf 103364831641740) (lf 1026943867054456843) (lf 792721501253402656) (lf 103364831641740)) (node (lf 1017928978064244931) (lf 8855401024664405458996) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 131407143526567) (lf 9150666034429723279432) (lf 131407143526567) (lf 131407143526567)) (node (lf 3244383) (lf 134701180977188) (lf 3244383) (lf 3244383)))) (node (node (node (lf 4630814725) (lf 94563100622855) (lf 666607516339306504) (lf 4630814725)) (node (lf 1351817) (lf 8265042148516679974936) (lf 1351817) (lf 1351817)) (node (lf 6375989323) (lf 8634103147273783115830) (lf 6375989323) (lf 6375989323)) (node (lf 2056439) (lf 136347898544212) (lf 2056439) (lf 2056439))) (node (node (lf 1187857) (lf 9328820282) (lf 999873890375893000) (lf 1187857)) (node (lf 132504104607917) (lf 8855256905078282829868) (lf 132504104607917) (lf 132504104607917)) (node (lf 103367511405016791359471638) (lf 1080989262411497530) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3449251) (lf 1103472077786349576) (lf 3449251) (lf 3449251))) (node (node (lf 963870386017198214) (lf 136348770959436) (lf 7453205264187376533526) (lf 963870386017198214)) (node (lf 12685058221) (lf 8633895980591412068404) (lf 12685058221) (lf 12685058221)) (node (lf 123710025195735) (lf 9150639008433912496192) (lf 123710025195735) (lf 123710025195735)) (node (lf 3244337) (lf 1130496975025029142) (lf 3244337) (lf 3244337))) (node (node (lf 10625756950164884619280) (lf 131956831510640) (lf 7453340379872779288612) (lf 10625756950164884619280)) (node (lf 47834058006599) (lf 9150666023434607001652) (lf 47834058006599) (lf 47834058006599)) (node (lf 1925227) (lf 1080981565829988428) (lf 1925227) (lf 1925227)) (node (lf 3457387) (lf 1103492970789290026) (lf 3457387) (lf 3457387)))) (node (node (node (lf 581639) (lf 900818890580885556) (lf 6493947543058389352456) (lf 581639)) (node (lf 1053936882281627786) (lf 981868287690965016) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 62127843434569) (lf 963875879145439290) (lf 62127843434569) (lf 62127843434569)) (node (lf 8121147479) (lf 1080981566769725526) (lf 8121147479) (lf 8121147479))) (node (node (lf 10805715081) (lf 131950724382778) (lf 7453223273088327909388) (lf 10805715081)) (node (lf 819754100241744018) (lf 7896107278036934131756) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 48934106505241) (lf 8412616123096857378880) (lf 48934106505241) (lf 48934106505241)) (node (lf 3162383) (lf 1103503963624030216) (lf 3162383) (lf 3162383))) (node (node (lf 10330573015638421438472) (lf 128652189450324) (lf 8191210135125922136086) (lf 10330573015638421438472)) (node (lf 69823216705567) (lf 8412580087702768582708) (lf 69823216705567) (lf 69823216705567)) (node (lf 141302345490641) (lf 1008916274136907848) (lf 141302345490641) (lf 141302345490641)) (node (lf 3473723) (lf 1130507970409906202) (lf 3473723) (lf 3473723))) (node (node (lf 6644097059) (lf 6715389545532692463640) (lf 999890383050162214) (lf 6644097059)) (node (lf 48933166964745) (lf 864791189650931766) (lf 48933166964745) (lf 48933166964745)) (node (lf 16175177957) (lf 126459138834508) (lf 16175177957) (lf 16175177957)) (node (lf 3449251) (lf 1103503966308384816) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 286739) (lf 864774700667502616) (lf 16442392646) (lf 286739)) (node (lf 125905692565667) (lf 8633895965198249279512) (lf 7453340386469849055280) (lf 125905692565667)) (node (lf 58829040083011) (lf 1008906378532192310) (lf 58829040083011) (lf 58829040083011)) (node (lf 131407344877774) (lf 1117010363385823316) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 1269899) (lf 864791193341919286) (lf 8191102041038283653128) (lf 1269899)) (node (lf 6936768500368374268044) (lf 9150593950447406153752) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8855446076609906933904) (lf 15435661370) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 2056381) (lf 1053968771943579748) (lf 2056381) (lf 2056381))) (node (node (lf 29138736029715) (lf 109956263641099) (lf 7010438369321756573716) (lf 29138736029715)) (node (lf 12819292339) (lf 94566456393772) (lf 12819292339) (lf 12819292339)) (node (lf 122610245066955) (lf 1053947873035190336) (lf 122610245066955) (lf 122610245066955)) (node (lf 3195163) (lf 134699570364428) (lf 3195163) (lf 3195163))) (node (node (lf 10805797005) (lf 1117010364392734806) (lf 7010555466210603302938) (lf 10805797005)) (node (lf 12953559217) (lf 98964502839348) (lf 12953559217) (lf 12953559217)) (node (lf 15772442787) (lf 1008916276150272072) (lf 15772442787) (lf 15772442787)) (node (lf 3195211) (lf 1130517866417356832) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1597587) (lf 1116976278524854283) (lf 138004682096728) (lf 1597587)) (node (lf 10846928735012479320070) (lf 7896071238244798824472) (lf 936853182003937342) (lf 10846928735012479320070)) (node (lf 8634058124478159274122) (lf 8043744286519220420662) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1153054011731607728) (lf 1080989262411497556) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 385035) (lf 1080963973643681803) (lf 882780298453483528) (lf 385035)) (node (lf 1450033) (lf 810742496027377708) (lf 1450033) (lf 1450033)) (node (lf 5973385237) (lf 1008926169741606970) (lf 5973385237) (lf 5973385237)) (node (lf 17248952513) (lf 9150666053121420951658) (lf 17248952513) (lf 17248952513))) (node (node (lf 47832447000599) (lf 117657073008716) (lf 882786896731209748) (lf 47832447000599)) (node (lf 2040001) (lf 1053936879261270060) (lf 2040001) (lf 2040001)) (node (lf 53332690034775) (lf 1035951072483213376) (lf 53332690034775) (lf 53332690034775)) (node (lf 3326247) (lf 134700107087892) (lf 3326247) (lf 3326247))) (node (node (lf 6375612447) (lf 1117015861950873696) (lf 7674755349754201849888) (lf 6375612447)) (node (lf 55531042054213) (lf 8855419039062914973748) (lf 55531042054213) (lf 55531042054213)) (node (lf 130857387704486) (lf 119852807913548) (lf 130857387704486) (lf 130857387704486)) (node (lf 3342687) (lf 1130496976098770982) (lf 3342687) (lf 3342687)))) (node (node (node (lf 13221568645) (lf 94567060373548) (lf 5903633718300100444168) (lf 13221568645)) (node (lf 32438747504683) (lf 9150485864056349065240) (lf 32438747504683) (lf 32438747504683)) (node (lf 7449862223) (lf 1080990366620844086) (lf 7449862223) (lf 7449862223)) (node (lf 2056419) (lf 8412724221582542372950) (lf 2056419) (lf 2056419))) (node (node (lf 5435957261) (lf 119856096297018) (lf 6493929530858903093260) (lf 5435957261)) (node (lf 16174686353) (lf 94563100737580) (lf 16174686353) (lf 16174686353)) (node (lf 1108007568553951382) (lf 15436070970) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3383707) (lf 1103478674856214536) (lf 3383707) (lf 3383707))) (node (node (lf 13745439023113) (lf 117657073008724) (lf 7453223278585886048278) (lf 13745439023113)) (node (lf 35738356244535) (lf 98961147248692) (lf 35738356244535) (lf 35738356244535)) (node (lf 123160269373654) (lf 109956800544840) (lf 123160269373654) (lf 123160269373654)) (node (lf 3391797) (lf 137998776188950) (lf 3391797) (lf 3391797))) (node (node (lf 12953329817) (lf 15436070923) (lf 90165859631140) (lf 12953329817)) (node (lf 12027664485213765386246) (lf 100061195747382) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1630363545428901930) (lf 1026940568519524428) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3375473) (lf 138000118513706) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1122313) (lf 98965106884660) (lf 7674539163777948139528) (lf 1122313)) (node (lf 26941055131661) (lf 1053925882802634776) (lf 26941055131661) (lf 26941055131661)) (node (lf 62128917192777) (lf 126456722620474) (lf 62128917192777) (lf 62128917192777)) (node (lf 7986667575) (lf 1035953273251332186) (lf 7986667575) (lf 7986667575))) (node (node (lf 14027071633) (lf 900825487650652224) (lf 765688907164893196) (lf 14027071633)) (node (lf 169328347856916) (lf 94563637755948) (lf 169328347856916) (lf 169328347856916)) (node (lf 53332287332377) (lf 900825487046672448) (lf 53332287332377) (lf 53332287332377)) (node (lf 3293455) (lf 1130485979237498892) (lf 3293455) (lf 3293455))) (node (node (lf 88520954929289) (lf 131950724382804) (lf 82469278236694) (lf 88520954929289)) (node (lf 12886466742) (lf 900818887158333492) (lf 12886466742) (lf 12886466742)) (node (lf 123709957996704) (lf 1080973869248577608) (lf 123709957996704) (lf 123709957996704)) (node (lf 3309887) (lf 1130514567479771162) (lf 3309887) (lf 3309887))) (node (node (lf 12013854883) (lf 9150359763266782461976) (lf 8781559997477323096102) (lf 12013854883)) (node (lf 5973286981) (lf 8412580088802280210486) (lf 5973286981) (lf 5973286981)) (node (lf 1957999) (lf 125352782102604) (lf 1957999) (lf 1957999)) (node (lf 3187075) (lf 138001460543550) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1106053) (lf 83572212465688) (lf 138004682096710) (lf 1106053)) (node (lf 12148056197) (lf 900803493190123544) (lf 96762929397808) (lf 12148056197)) (node (lf 58829979607107) (lf 1080963973643862070) (lf 58829979607107) (lf 58829979607107)) (node (lf 62129856716849) (lf 126458467663956) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 9887652990688889487364) (lf 100064618512438) (lf 765686709349597192) (lf 9887652990688889487364)) (node (lf 8707709974640019669132) (lf 9150611964845915668504) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5839151171) (lf 8456339514) (lf 5839151171) (lf 5839151171)) (node (lf 2007277) (lf 8855491123045232099428) (lf 2007277) (lf 2007277))) (node (node (lf 46732801122309) (lf 109960491597896) (lf 7453178241490100633620) (lf 46732801122309)) (node (lf 105015642742935) (lf 1035947772606103596) (lf 105015642742935) (lf 105015642742935)) (node (lf 1126021967331868874) (lf 8265105220901695832128) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3178785) (lf 1103464382010146836) (lf 3178785) (lf 3178785))) (node (node (lf 10805747853) (lf 117657073336406) (lf 909811792090808346) (lf 10805747853)) (node (lf 1597507) (lf 1026919677798547508) (lf 1597507) (lf 1597507)) (node (lf 1603336999258325028) (lf 1026930674659786824) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3211601) (lf 1130494776941264932) (lf 3211601) (lf 3211601)))) (node (node (node (lf 872488965) (lf 810742499986800684) (lf 7010393326728413020168) (lf 872488965)) (node (lf 11879637157) (lf 1035933477612552216) (lf 7674755369545411149892) (lf 11879637157)) (node (lf 42336231399437) (lf 8412697182392592056374) (lf 42336231399437) (lf 42336231399437)) (node (lf 974899) (lf 131956831289428) (lf 974899) (lf 974899))) (node (node (lf 647215) (lf 100064014286859) (lf 909801896486158344) (lf 647215)) (node (lf 62126769446957) (lf 810742499382820908) (lf 62126769446957) (lf 62126769446957)) (node (lf 1761367) (lf 1080983764853276730) (lf 1761367) (lf 1761367)) (node (lf 3187075) (lf 1103458883646619656) (lf 3187075) (lf 3187075))) (node (node (lf 84023517546408279848181766) (lf 125351037075467) (lf 909808494495481876) (lf 84023517546408279848181766)) (node (lf 34638576115755) (lf 7084369478396991160372) (lf 34638576115755) (lf 34638576115755)) (node (lf 69825364451415) (lf 8634103152771341254720) (lf 69825364451415) (lf 69825364451415)) (node (lf 3260715) (lf 1130517865612050452) (lf 3260715) (lf 3260715))) (node (node (lf 4228112407) (lf 126459139154020) (lf 7453232293481722200100) (lf 4228112407)) (node (lf 125907571875973) (lf 1008905281033994292) (lf 125907571875973) (lf 125907571875973)) (node (lf 8121098341) (lf 128649974677580) (lf 8121098341) (lf 8121098341)) (node (lf 3391845) (lf 1130514568285077542) (lf 3391845) (lf 3391845)))) (node (node (node (lf 11074183301) (lf 126455381024812) (lf 675614715594063880) (lf 11074183301)) (node (lf 58827831861283) (lf 981868287690899480) (lf 58827831861283) (lf 58827831861283)) (node (lf 14966972619) (lf 9150639002936354357302) (lf 14966972619) (lf 14966972619)) (node (lf 1859763) (lf 1035953272982896726) (lf 1859763) (lf 1859763))) (node (node (lf 3288604689) (lf 125351036928007) (lf 6272586616372495335436) (lf 3288604689)) (node (lf 3691421747) (lf 94566456180780) (lf 3691421747) (lf 3691421747)) (node (lf 53332287348821) (lf 1117024657037197370) (lf 53332287348821) (lf 53332287348821)) (node (lf 3260681) (lf 134699301781512) (lf 3260681) (lf 3260681))) (node (node (lf 48929945346057) (lf 123151745449995) (lf 6494019608349008805910) (lf 48929945346057)) (node (lf 35738356211759) (lf 1008905279020417076) (lf 35738356211759) (lf 35738356211759)) (node (lf 1843297) (lf 1026930672914759752) (lf 1843297) (lf 1843297)) (node (lf 3522869) (lf 134700241453078) (lf 3522869) (lf 3522869))) (node (node (lf 15101075617) (lf 128651317035019) (lf 7010555472807673069606) (lf 15101075617)) (node (lf 44535120453701) (lf 1026920777309962294) (lf 44535120453701) (lf 44535120453701)) (node (lf 9224444023324234498250) (lf 1117012562409111628) (lf 9224444023324234498250) (lf 9224444023324234498250)) (node (lf 3359091) (lf 1130511270421233712) (lf 3359091) (lf 3359091)))) (node (node (node (lf 9740205143286557491204) (lf 1008905281906409524) (lf 7453205256490795139080) (lf 9740205143286557491204)) (node (lf 1351106279510458380) (lf 8265105198911463276568) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 101553901350691461298454544) (lf 105561572507706) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16577781975) (lf 8855491117547673960538) (lf 16577781975) (lf 16577781975))) (node (node (lf 1812111379) (lf 105562176651328) (lf 7010555458514021908492) (lf 1812111379)) (node (lf 12685058197) (lf 1026915279751970860) (lf 12685058197) (lf 12685058197)) (node (lf 66526963769417) (lf 1008911876090331200) (lf 66526963769417) (lf 66526963769417)) (node (lf 3195157) (lf 1130493675819008012) (lf 3195157) (lf 3195157))) (node (node (lf 10268876937) (lf 9060728916) (lf 8191264178321450680342) (lf 10268876937)) (node (lf 1564854) (lf 8855337974269622157364) (lf 1564854) (lf 1564854)) (node (lf 1859683) (lf 8265105225299742343240) (lf 1859683) (lf 1859683)) (node (lf 3440961) (lf 1130534358689366042) (lf 3440961) (lf 3440961))) (node (node (lf 1351717) (lf 7896017195049270280216) (lf 792726998811541546) (lf 1351717)) (node (lf 48933703852041) (lf 864791192469504054) (lf 48933703852041) (lf 48933703852041)) (node (lf 69826572574767) (lf 15436070988) (lf 69826572574767) (lf 69826572574767)) (node (lf 3383707) (lf 138001460691006) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1138823) (lf 963853892201398296) (lf 138002265997386) (lf 1138823)) (node (lf 125905692565637) (lf 1026904284635545624) (lf 7453367415764194721854) (lf 125905692565637)) (node (lf 120410416439491) (lf 981884780365381686) (lf 120410416439491) (lf 120410416439491)) (node (lf 141303419363505) (lf 1026943867054456916) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 9887797121270128132100) (lf 1008906378532012039) (lf 7453277314084833198088) (lf 9887797121270128132100)) (node (lf 4228259887) (lf 126454038773784) (lf 4228259887) (lf 4228259887)) (node (lf 14430134467) (lf 15435726906) (lf 14430134467) (lf 14430134467)) (node (lf 69826438225983) (lf 1080989263351119972) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 12147925139) (lf 126457260105800) (lf 7453232284685629177876) (lf 12147925139)) (node (lf 16711688375) (lf 8855464070661142249516) (lf 16711688375) (lf 16711688375)) (node (lf 9224371956382669815962) (lf 8265123235300205346880) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3178789) (lf 1130491477332590612) (lf 3178789) (lf 3178789))) (node (node (lf 87971266199692) (lf 1080983764853276679) (lf 7453232291282698944544) (lf 87971266199692)) (node (lf 14161584323) (lf 1116991671688134708) (lf 14161584323) (lf 14161584323)) (node (lf 1099008066820260004) (lf 126457259999304) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3490133) (lf 1130507971080994852) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1409392645) (lf 94561892663303) (lf 5534689829625983565832) (lf 1409392645)) (node (lf 11879637129) (lf 864774699795087384) (lf 130849266401350) (lf 11879637129)) (node (lf 5436465223) (lf 8634085132875273601078) (lf 5436465223) (lf 5436465223)) (node (lf 2023669) (lf 1117021358502264916) (lf 2023669) (lf 2023669))) (node (node (lf 1695889) (lf 109955995090955) (lf 7674755336560062316552) (lf 1695889)) (node (lf 11216124835161333678096) (lf 819749695819005996) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 52232775720983) (lf 1117015860944044090) (lf 52232775720983) (lf 52232775720983)) (node (lf 3252619) (lf 1130485978969063432) (lf 3252619) (lf 3252619))) (node (node (lf 118209782145171) (lf 131948912148491) (lf 7010456384819777716246) (lf 118209782145171)) (node (lf 1414164371814563866) (lf 7896026217641687826484) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 69825364418591) (lf 1053968769527660608) (lf 69825364418591) (lf 69825364418591)) (node (lf 3440941) (lf 1103469879702585366) (lf 3440941) (lf 3440941))) (node (node (lf 35736342749209) (lf 125353386295396) (lf 7010555471708161441828) (lf 35736342749209)) (node (lf 1026930679425286276) (lf 1080990366486626356) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 197919610011720) (lf 1008923970718318668) (lf 197919610011720) (lf 197919610011720)) (node (lf 3309929) (lf 1130534359494672422) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1105927) (lf 94567060717612) (lf 8191029983444245594120) (lf 1105927)) (node (lf 90068884532267569981440010) (lf 1080947480969445400) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1712209) (lf 1116992771602710582) (lf 1712209) (lf 1712209)) (node (lf 2007269) (lf 1080990368768327766) (lf 2007269) (lf 2007269))) (node (node (lf 9731940489) (lf 128651921014842) (lf 693631314334793740) (lf 9731940489)) (node (lf 12148170915) (lf 9150449846254446313516) (lf 12148170915) (lf 12148170915)) (node (lf 53332287348809) (lf 900825484228100160) (lf 53332287348809) (lf 53332287348809)) (node (lf 3195149) (lf 1103496267042521096) (lf 3195149) (lf 3195149))) (node (node (lf 48930482233353) (lf 125353654517844) (lf 7453277321781414592534) (lf 48930482233353)) (node (lf 69823350956063) (lf 7379562419573154644020) (lf 69823350956063) (lf 69823350956063)) (node (lf 53332690018337) (lf 1117002666804346952) (lf 53332690018337) (lf 53332690018337)) (node (lf 3522871) (lf 1130493676758532122) (lf 3522871) (lf 3522871))) (node (node (lf 2617548835) (lf 131950456062064) (lf 8191210143922015158310) (lf 2617548835)) (node (lf 48933703852103) (lf 1116992771199549494) (lf 48933703852103) (lf 48933703852103)) (node (lf 9224444022773874507946) (lf 1053965465221333068) (lf 9224444022773874507946) (lf 9224444022773874507946)) (node (lf 3252619) (lf 1130514568956166192) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13490135177) (lf 1080962875676033076) (lf 738665110377365512) (lf 13490135177)) (node (lf 97318390292621) (lf 8855401009271242670104) (lf 97318390292621) (lf 97318390292621)) (node (lf 132506252353737) (lf 126457259556922) (lf 132506252353737) (lf 132506252353737)) (node (lf 2039929) (lf 8634103170363527299168) (lf 2039929) (lf 2039929))) (node (node (lf 12013707411) (lf 963875882702389312) (lf 7453340366678639755276) (lf 12013707411)) (node (lf 30239992635415) (lf 1116987273641558060) (lf 30239992635415) (lf 30239992635415)) (node (lf 1794139) (lf 1080969471202000960) (lf 1794139) (lf 1794139)) (node (lf 3211543) (lf 1130500272888872972) (lf 3211543) (lf 3211543))) (node (node (lf 50031738740763) (lf 1008923973604081750) (lf 1071939182068957206) (lf 50031738740763)) (node (lf 175926223028256) (lf 963869282075770932) (lf 175926223028256) (lf 175926223028256)) (node (lf 13060772240729089523746) (lf 963880279876485192) (lf 13060772240729089523746) (lf 13060772240729089523746)) (node (lf 3547567) (lf 1130496975696117792) (lf 3547567) (lf 3547567))) (node (node (lf 55528894341157) (lf 8855247886883911794712) (lf 8781505956480817807402) (lf 55528894341157)) (node (lf 13960290500) (lf 8412616117599299239990) (lf 13960290500) (lf 13960290500)) (node (lf 132507192090855) (lf 131949851967564) (lf 132507192090855) (lf 132507192090855)) (node (lf 3539327) (lf 138001863196740) (lf 3539327) (lf 3539327)))))) (node (node (node (node (node (lf 155659) (lf 83566776221707) (lf 138002265882694) (lf 155659)) (node (lf 11611185315) (lf 7896026202248525037592) (lf 909820589123387434) (lf 11611185315)) (node (lf 50033081294923) (lf 100061195894838) (lf 50033081294923) (lf 50033081294923)) (node (lf 131957436268774) (lf 126458199195732) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 352267) (lf 100064618299446) (lf 747672309632122888) (lf 352267)) (node (lf 97318390243469) (lf 981868290106933272) (lf 97318390243469) (lf 97318390243469)) (node (lf 1008921229322158224) (lf 119852807847994) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2056411) (lf 1053965466563592288) (lf 2056411) (lf 2056411))) (node (node (lf 12013756563) (lf 105561572507655) (lf 8781559983183671934988) (lf 12013756563)) (node (lf 11437512784544503578646) (lf 126455380607020) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6107521051) (lf 1008911876090396736) (lf 6107521051) (lf 6107521051)) (node (lf 3490073) (lf 1103492968776024076) (lf 3490073) (lf 3490073))) (node (node (lf 14698111123) (lf 1053959967663112203) (lf 7453250302382673575962) (lf 14698111123)) (node (lf 12953575585) (lf 1053941275965358132) (lf 12953575585) (lf 12953575585)) (node (lf 15772475619) (lf 8634085142770878251080) (lf 15772475619) (lf 15772475619)) (node (lf 3260743) (lf 134700912394272) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1335435) (lf 1080947480969019403) (lf 1130525566220091472) (lf 1335435)) (node (lf 1324083581831888902) (lf 7379562404179991855128) (lf 7674755366246876266558) (lf 1324083581831888902)) (node (lf 1053955576127045770) (lf 1080963973643927606) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1153054011731837104) (lf 123153758814292) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 385041) (lf 126456052146230) (lf 855758701897170952) (lf 385041)) (node (lf 4228243495) (lf 1116976278928293912) (lf 4228243495) (lf 4228243495)) (node (lf 5704933445) (lf 1008923970718318650) (lf 5704933445) (lf 5704933445)) (node (lf 17249018097) (lf 1117024664419238000) (lf 17249018097) (lf 17249018097))) (node (node (lf 1237015) (lf 9328820300) (lf 7453340371076686266388) (lf 1237015)) (node (lf 1482905) (lf 126455380951084) (lf 1482905) (lf 1482905)) (node (lf 794701) (lf 9150566950839874437184) (lf 794701) (lf 794701)) (node (lf 3227943) (lf 1103478675661520916) (lf 3227943) (lf 3227943))) (node (node (lf 2214846491) (lf 126458870718560) (lf 7453340377673756033056) (lf 2214846491)) (node (lf 1613893) (lf 963869284760207412) (lf 1613893) (lf 1613893)) (node (lf 135805726941351) (lf 1080973870188331080) (lf 135805726941351) (lf 135805726941351)) (node (lf 3277151) (lf 1103503965503078436) (lf 3277151) (lf 3277151)))) (node (node (node (lf 9463472261) (lf 94567060308012) (lf 7453151213295266594824) (lf 9463472261)) (node (lf 1450121) (lf 8412616101106624823320) (lf 1450121) (lf 1450121)) (node (lf 7449731147) (lf 8855464076158700388406) (lf 7449731147) (lf 7449731147)) (node (lf 2023651) (lf 8412697199984778100822) (lf 2023651) (lf 2023651))) (node (node (lf 1140957193) (lf 117653516009483) (lf 1071931485487562760) (lf 1140957193)) (node (lf 132503030833297) (lf 9150404810258172526636) (lf 132503030833297) (lf 132503030833297)) (node (lf 135804653068439) (lf 125352782102586) (lf 135804653068439) (lf 135804653068439)) (node (lf 3482023) (lf 1130493675550572552) (lf 3482023) (lf 3482023))) (node (node (lf 963870385950048390) (lf 117653516222471) (lf 720658409657204758) (lf 963870385950048390)) (node (lf 1548469) (lf 8855256909476329340980) (lf 1548469) (lf 1548469)) (node (lf 123710025195727) (lf 1053947874377547840) (lf 123710025195727) (lf 123710025195727)) (node (lf 3260721) (lf 1130500273559961622) (lf 3260721) (lf 3260721))) (node (node (lf 10625756967207516225552) (lf 136354877988984) (lf 855774095059959844) (lf 10625756967207516225552)) (node (lf 47834057990211) (lf 864791188308705334) (lf 47834057990211) (lf 47834057990211)) (node (lf 61030076604459) (lf 1117010363385823308) (lf 61030076604459) (lf 61030076604459)) (node (lf 3285391) (lf 1130514568553513002) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1122439) (lf 900818890849321012) (lf 7010456377123196321800) (lf 1122439)) (node (lf 128654337392778) (lf 1008889885857841176) (lf 128654337392778) (lf 128654337392778)) (node (lf 53331750395977) (lf 981890277923356730) (lf 53331750395977) (lf 53331750395977)) (node (lf 8121147447) (lf 1117010363788755030) (lf 8121147447) (lf 8121147447))) (node (node (lf 11879456905) (lf 136348770959418) (lf 738667310608580620) (lf 11879456905)) (node (lf 1482805) (lf 8265042159511796252716) (lf 1482805) (lf 1482805)) (node (lf 66526426882073) (lf 1035937878343483456) (lf 66526426882073) (lf 66526426882073)) (node (lf 3211535) (lf 1130525561388253192) (lf 3211535) (lf 3211535))) (node (node (lf 88520954929301) (lf 131948912214023) (lf 7453367393773962166294) (lf 88520954929301)) (node (lf 69823216672815) (lf 1035933479491600436) (lf 69823216672815) (lf 69823216672815)) (node (lf 123710025113761) (lf 1026930672914825288) (lf 123710025113761) (lf 123710025113761)) (node (lf 3522875) (lf 1130511268944838682) (lf 3522875) (lf 3522875))) (node (node (lf 11476967587) (lf 774702703892070424) (lf 7674755353052736733222) (lf 11476967587)) (node (lf 4899528713) (lf 7896071254737473241142) (lf 4899528713) (lf 4899528713)) (node (lf 16175177901) (lf 1053967664244621388) (lf 16175177901) (lf 16175177901)) (node (lf 3473785) (lf 1130525564072607792) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 548883) (lf 900803497418096664) (lf 16845045830) (lf 548883)) (node (lf 12148121765) (lf 8855256894083166552088) (lf 855780692129726512) (lf 12148121765)) (node (lf 58829979623499) (lf 1026920777310109750) (lf 58829979623499) (lf 58829979623499)) (node (lf 1974385) (lf 117656200593492) (lf 1974385) (lf 1974385))) (node (node (lf 1400971) (lf 900819990092513334) (lf 7010528434717234380808) (lf 1400971)) (node (lf 8707709976289488486564) (lf 1008889887871205400) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1080987069898621072) (lf 128649974612026) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 2105589) (lf 1080990369707851876) (lf 2105589) (lf 2105589))) (node (node (lf 46732801122323) (lf 109956800512007) (lf 7453160227091591118868) (lf 46732801122323)) (node (lf 12819292327) (lf 8265105209906579554348) (lf 12819292327) (lf 12819292327)) (node (lf 122610245066907) (lf 1080969471202066496) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244315) (lf 137998105247756) (lf 3244315) (lf 3244315))) (node (node (lf 12684894363) (lf 1117010364661170262) (lf 7453277323980437848090) (lf 12684894363)) (node (lf 12953460897) (lf 963869282075836468) (lf 12953460897) (lf 12953460897)) (node (lf 1876069) (lf 1035953272043372616) (lf 1876069) (lf 1876069)) (node (lf 3244363) (lf 134700912541728) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1597603) (lf 1116976279800709144) (lf 1130534363252768862) (lf 1597603)) (node (lf 15503515811) (lf 8043645190834743672856) (lf 999903577189843006) (lf 15503515811)) (node (lf 44535388921925) (lf 8855401025763917086774) (lf 44535388921925) (lf 44535388921925)) (node (lf 1153054011597390000) (lf 1117018059967332436) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 647179) (lf 1080963975456096310) (lf 7453367386077380771848) (lf 647179)) (node (lf 35737416622125) (lf 7896017206044386557996) (lf 35737416622125) (lf 35737416622125)) (node (lf 48933972254741) (lf 1026940568519524410) (lf 48933972254741) (lf 48933972254741)) (node (lf 17248821441) (lf 1080992561886003306) (lf 17248821441) (lf 17248821441))) (node (node (lf 47832447049751) (lf 119856096297036) (lf 909808493555925012) (lf 47832447049751)) (node (lf 16711688345) (lf 9150666019036560490540) (lf 16711688345) (lf 16711688345)) (node (lf 69825498701915) (lf 9150593972437638709312) (lf 69825498701915) (lf 69825498701915)) (node (lf 3162411) (lf 137998641971220) (lf 3162411) (lf 3162411))) (node (node (lf 2080595991) (lf 1117015860944044043) (lf 909815091565248544) (lf 2080595991)) (node (lf 55531042086981) (lf 8412724202890844700724) (lf 55531042086981) (lf 55531042086981)) (node (lf 135255434215590) (lf 123151745450060) (lf 135255434215590) (lf 135255434215590)) (node (lf 3514795) (lf 1130500274633703462) (lf 3514795) (lf 3514795)))) (node (node (node (lf 10000375941) (lf 963864887317676076) (lf 6272568599774962565128) (lf 10000375941)) (node (lf 32438613270563) (lf 900803496814116888) (lf 32438613270563) (lf 32438613270563)) (node (lf 14027448523) (lf 1117019163639873590) (lf 14027448523) (lf 14027448523)) (node (lf 2056403) (lf 8634085150467459645526) (lf 2056403) (lf 2056403))) (node (node (lf 2214731785) (lf 123151745236999) (lf 7453160222693544607756) (lf 2214731785)) (node (lf 132504104607889) (lf 981879282807029804) (lf 132504104607889) (lf 132504104607889)) (node (lf 135254360342678) (lf 1080992560946430010) (lf 135254360342678) (lf 135254360342678)) (node (lf 3178761) (lf 1130500272620437512) (lf 3178761) (lf 3178761))) (node (node (lf 48929945346069) (lf 119856096297044) (lf 7453232285785140805654) (lf 48929945346069)) (node (lf 35738356244527) (lf 98961684119604) (lf 35738356244527) (lf 35738356244527)) (node (lf 123160269373646) (lf 963880277192048712) (lf 123160269373646) (lf 123160269373646)) (node (lf 3424565) (lf 1103492969447112726) (lf 3424565) (lf 3424565))) (node (node (lf 15100813465) (lf 15436177534) (lf 7674755351953225105444) (lf 15100813465)) (node (lf 12027664488512367419398) (lf 963870381587251254) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 1630361895557480490) (lf 126458467663948) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3408241) (lf 1130525563669954602) (lf 3408241) (lf 3408241)))) (node (node (node (lf 9739988966106397196292) (lf 98961684070411) (lf 8191047997842755108872) (lf 9739988966106397196292)) (node (lf 24741897609229) (lf 1080947480969510936) (lf 24741897609229) (lf 24741897609229)) (node (lf 53331750363153) (lf 1053947873035026490) (lf 53331750363153) (lf 53331750363153)) (node (lf 16712130791) (lf 1053968771272491098) (lf 16712130791) (lf 16712130791))) (node (node (lf 14027202705) (lf 105562176585792) (lf 7453250294686092181516) (lf 14027202705)) (node (lf 169328347742228) (lf 963864884029259820) (lf 169328347742228) (lf 169328347742228)) (node (lf 66526426865737) (lf 105558754033728) (lf 66526426865737) (lf 66526426865737)) (node (lf 3326223) (lf 1130488178260787212) (lf 3326223) (lf 3326223))) (node (node (lf 10805780631) (lf 136348502523988) (lf 999881586957139990) (lf 10805780631)) (node (lf 12886466742) (lf 7896107282434980642868) (lf 12886466742) (lf 12886466742)) (node (lf 140752589668512) (lf 1117002666804412488) (lf 140752589668512) (lf 140752589668512)) (node (lf 3350935) (lf 1130517866014703642) (lf 3350935) (lf 3350935))) (node (node (lf 12013887651) (lf 7379508360984463310872) (lf 999890383050309670) (lf 12013887651)) (node (lf 48933166948361) (lf 1035933479625818166) (lf 48933166948361) (lf 48933166948361)) (node (lf 69826572574827) (lf 128658296356940) (lf 69826572574827) (lf 69826572574827)) (node (lf 3219847) (lf 1103492972131467326) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1138821) (lf 83568521052167) (lf 1103496271471706186) (lf 1138821)) (node (lf 15369412773) (lf 83567984459800) (lf 7674755358550294872112) (lf 15369412773)) (node (lf 99739700883462732043010058) (lf 1116992771199696950) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7583965233) (lf 1080983764853276756) (lf 7583965233) (lf 7583965233))) (node (node (lf 9887797105876965343236) (lf 100061195714571) (lf 8191120055436793167880) (lf 9887797105876965343236)) (node (lf 8707709976289488437388) (lf 1026904286380720152) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5839151123) (lf 117653516222522) (lf 5839151123) (lf 5839151123)) (node (lf 2007229) (lf 9150639028225121796196) (lf 2007229) (lf 2007229))) (node (node (lf 10182836929063844724740) (lf 1008916276754251848) (lf 7453205263087864905748) (lf 10182836929063844724740)) (node (lf 9076653868811560468630) (lf 8855419034664868462636) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1126021967331868826) (lf 8412679173491640680512) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3211553) (lf 1130485979774369812) (lf 3211553) (lf 3211553))) (node (node (lf 12684894357) (lf 126458468032602) (lf 7674755346455666966554) (lf 12684894357)) (node (lf 4765294659) (lf 126455917477940) (lf 4765294659) (lf 4765294659)) (node (lf 125909316706469) (lf 1053968770064531528) (lf 125909316706469) (lf 125909316706469)) (node (lf 3342673) (lf 1130496975964553252) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1409359877) (lf 810742494416699403) (lf 630578719320277000) (lf 1409359877)) (node (lf 1368229) (lf 8633941001194523066392) (lf 936856480538820676) (lf 1368229)) (node (lf 5167996941) (lf 1035947773277192246) (lf 5167996941) (lf 5167996941)) (node (lf 811059) (lf 136354877866068) (lf 811059) (lf 811059))) (node (node (lf 81605370723245044590002182) (lf 100064887291958) (lf 936823494653034504) (lf 81605370723245044590002182)) (node (lf 62126769446929) (lf 819749694074175532) (lf 62126769446929) (lf 62126769446929)) (node (lf 52232775721043) (lf 119855223881786) (lf 52232775721043) (lf 52232775721043)) (node (lf 3195139) (lf 1130480481410842632) (lf 3195139) (lf 3195139))) (node (node (lf 84023517546408279781031942) (lf 15436144716) (lf 8191264177221939052564) (lf 84023517546408279781031942)) (node (lf 34638576050203) (lf 7379517383576880857140) (lf 34638576050203) (lf 34638576050203)) (node (lf 69825364451407) (lf 8855464081656258527296) (lf 69825364451407) (lf 69825364451407)) (node (lf 3309867) (lf 134700107235348) (lf 3309867) (lf 3309867))) (node (node (lf 6375596055) (lf 1080989262411497479) (lf 7010528450110397169700) (lf 6375596055)) (node (lf 125357748953282) (lf 1035953270701195316) (lf 125357748953282) (lf 125357748953282)) (node (lf 7584129097) (lf 131948912214092) (lf 7584129097) (lf 7584129097)) (node (lf 3457381) (lf 1130517866820010022) (lf 3457381) (lf 3457381)))) (node (node (node (lf 13221666949) (lf 126455381057580) (lf 7453160220494521352200) (lf 13221666949)) (node (lf 90067113590792198824411146) (lf 1026904284635693080) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 16040714443) (lf 1053942376819408950) (lf 16040714443) (lf 16040714443)) (node (lf 1728691) (lf 8634103164865969160278) (lf 1728691) (lf 1728691))) (node (node (lf 5436088337) (lf 125351036928011) (lf 7231817308207136849932) (lf 5436088337)) (node (lf 3959857203) (lf 864785691555921964) (lf 3959857203) (lf 3959857203)) (node (lf 48934106603593) (lf 131949851967546) (lf 48934106603593) (lf 48934106603593)) (node (lf 3293449) (lf 137997836664840) (lf 3293449) (lf 3293449))) (node (node (lf 18143619751945) (lf 123154631229524) (lf 7453250300183650320406) (lf 18143619751945)) (node (lf 35738356211743) (lf 1026919677798334516) (lf 35738356211743) (lf 35738356211743)) (node (lf 6510338137) (lf 126457259589704) (lf 6510338137) (lf 6510338137)) (node (lf 3359031) (lf 1130525562327777302) (lf 3359031) (lf 3359031))) (node (node (lf 123705863905425) (lf 128652189614186) (lf 7453277330577507614758) (lf 123705863905425)) (node (lf 48933166964805) (lf 126456051482678) (lf 48933166964805) (lf 48933166964805)) (node (lf 9224444023324234498218) (lf 119855223881804) (lf 9224444023324234498218) (lf 9224444023324234498218)) (node (lf 3391859) (lf 134701986136112) (lf 3391859) (lf 3391859)))) (node (node (node (lf 9740205143287027277830) (lf 1026919677798285319) (lf 720650713075810312) (lf 9740205143287027277830)) (node (lf 1351104630041640972) (lf 8412679151501408124952) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 123709085573321) (lf 109956263641146) (lf 123709085573321) (lf 123709085573321)) (node (lf 16577781943) (lf 1080983765792981082) (lf 16577781943) (lf 16577781943))) (node (node (lf 1812127763) (lf 105558753935371) (lf 7453277316283856453644) (lf 1812127763)) (node (lf 12148056213) (lf 126455380541484) (lf 12148056213) (lf 12148056213)) (node (lf 53332287234073) (lf 1026926274868248640) (lf 53332287234073) (lf 53332287234073)) (node (lf 3227925) (lf 1130494775330652172) (lf 3227925) (lf 3227925))) (node (node (lf 10805780617) (lf 9329164372) (lf 936831191771381782) (lf 10805780617)) (node (lf 1581121) (lf 9150485879449511854132) (lf 1581121) (lf 1581121)) (node (lf 7181475939) (lf 8634040106774604464200) (lf 7181475939) (lf 7181475939)) (node (lf 3473729) (lf 1103472079396962336) (lf 3473729) (lf 3473729))) (node (node (lf 29140078338083) (lf 8264952076524132401176) (lf 855777392386883626) (lf 29140078338083)) (node (lf 5436416009) (lf 900819986133090358) (lf 5436416009) (lf 5436416009)) (node (lf 69826438324303) (lf 1080992560946430028) (lf 69826438324303) (lf 69826438324303)) (node (lf 3408255) (lf 1130525565012131902) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 1204359) (lf 981868290979348504) (lf 1130525565817438282) (lf 1204359)) (node (lf 125906229436549) (lf 1053925882802421784) (lf 882809986475393086) (lf 125906229436549)) (node (lf 129206509461699) (lf 1008906378532257846) (lf 129206509461699) (lf 129206509461699)) (node (lf 132507191877809) (lf 126458870366292) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 11610988677) (lf 1008906378532012043) (lf 792708307113869320) (lf 11610988677)) (node (lf 7449485359) (lf 8855491081263790243864) (lf 7449485359) (lf 7449485359)) (node (lf 14430134419) (lf 131948912214074) (lf 14430134419) (lf 14430134419)) (node (lf 1720444884563640414) (lf 1117018060370149476) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 10268876933) (lf 1117002667811340360) (lf 7453250299084138692628) (lf 10268876933)) (node (lf 1499289) (lf 9150611975841031946284) (lf 1499289) (lf 1499289)) (node (lf 794715) (lf 8412697187890150195264) (lf 794715) (lf 794715)) (node (lf 3195173) (lf 1103472078591655956) (lf 3195173) (lf 3195173))) (node (node (lf 103364831690900) (lf 1080983766665396314) (lf 747685504979615776) (lf 103364831690900)) (node (lf 15235326147) (lf 98964502904884) (lf 15235326147) (lf 15235326147)) (node (lf 1099004218327990436) (lf 8855491107652069310536) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3359063) (lf 134701180829732) (lf 3359063) (lf 3359063)))) (node (node (node (lf 2483134469) (lf 94561892663307) (lf 5903624711100845686792) (lf 2483134469)) (node (lf 1368201) (lf 900803493458673688) (lf 936859779073704010) (lf 1368201)) (node (lf 6376005711) (lf 9150593966940080570422) (lf 6376005711) (lf 6376005711)) (node (lf 2056437) (lf 128651317035092) (lf 2056437) (lf 2056437))) (node (node (lf 1695883) (lf 5100748811) (lf 909801897425715208) (lf 1695883)) (node (lf 12953460909) (lf 8043600165833586163756) (lf 12953460909) (lf 12953460909)) (node (lf 48934106488855) (lf 123153758814266) (lf 48934106488855) (lf 48934106488855)) (node (lf 3260675) (lf 1130488177992351752) (lf 3260675) (lf 3260675))) (node (node (lf 819738705199775878) (lf 136347495530503) (lf 7453178242589612261398) (lf 819738705199775878)) (node (lf 1414162721943142426) (lf 8043600170231632674868) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 105784551419033653416149022) (lf 1080990367291932736) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3457325) (lf 1130491477466808342) (lf 3457325) (lf 3457325))) (node (node (lf 35736342700049) (lf 125352782102539) (lf 7453277329477995986980) (lf 35736342700049)) (node (lf 125357547602052) (lf 1117019163505655860) (lf 125357547602052) (lf 125357547602052)) (node (lf 197920146882632) (lf 1026938369496236108) (lf 197920146882632) (lf 197920146882632)) (node (lf 3342697) (lf 1130500274902138922) (lf 3342697) (lf 3342697)))) (node (node (node (lf 73735) (lf 94567329153068) (lf 8781325793804024987656) (lf 73735)) (node (lf 129204227498147) (lf 1116976278525280280) (lf 129204227498147) (lf 129204227498147)) (node (lf 44535523156041) (lf 900825483422728250) (lf 44535523156041) (lf 44535523156041)) (node (lf 2007221) (lf 126458199523414) (lf 2007221) (lf 2007221))) (node (node (lf 10805715085) (lf 128649974464523) (lf 8781343810401557757964) (lf 10805715085)) (node (lf 12148170899) (lf 864785694911365164) (lf 12148170899) (lf 12148170899)) (node (lf 66526963769431) (lf 7896107289032050409536) (lf 66526963769431) (lf 66526963769431)) (node (lf 3244301) (lf 1130517864806744072) (lf 3244301) (lf 3244301))) (node (node (lf 10330573015638421454868) (lf 15435726855) (lf 855766397270605846) (lf 10330573015638421454868)) (node (lf 34638576148511) (lf 864790090139303988) (lf 34638576148511) (lf 34638576148511)) (node (lf 53332689952801) (lf 109959619117128) (lf 53332689952801) (lf 53332689952801)) (node (lf 3359035) (lf 1130494776270176282) (lf 3359035) (lf 3359035))) (node (node (lf 2885984291) (lf 131950724497520) (lf 7453367402570055188518) (lf 2885984291)) (node (lf 5436416071) (lf 100064014319670) (lf 5436416071) (lf 5436416071)) (node (lf 16175177963) (lf 1080987063388209228) (lf 16175177963) (lf 16175177963)) (node (lf 3375481) (lf 1130517867491098672) (lf 3375481) (lf 3375481)))) (node (node (node (lf 7379382255801213173892) (lf 1116991672695062580) (lf 7453223270889304653832) (lf 7379382255801213173892)) (node (lf 130304007577771) (lf 9150548914451132366872) (lf 130304007577771) (lf 130304007577771)) (node (lf 123709085524113) (lf 1117002666804314170) (lf 123709085524113) (lf 123709085524113)) (node (lf 8121147481) (lf 8855464099248444571744) (lf 8121147481) (lf 8121147481))) (node (node (lf 14161191059) (lf 981890277923356679) (lf 7674701295563557027852) (lf 14161191059)) (node (lf 34638307581975) (lf 94566456328236) (lf 34638307581975) (lf 34638307581975)) (node (lf 6376087635) (lf 1116998268757835840) (lf 6376087635) (lf 6376087635)) (node (lf 3227927) (lf 1130507969470382092) (lf 3227927) (lf 3227927))) (node (node (lf 10404224882845061103626) (lf 1026938369496236043) (lf 7453205266386399789082) (lf 10404224882845061103626)) (node (lf 1441187619047604256) (lf 981883680853688372) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15504023779) (lf 1035947774485151816) (lf 15504023779) (lf 15504023779)) (node (lf 3195205) (lf 1103478676466827296) (lf 3195205) (lf 3195205))) (node (node (lf 55528894275589) (lf 810731504266543128) (lf 7453367404769078444074) (lf 55528894275589)) (node (lf 13490487432) (lf 1035937877672394806) (lf 13490487432) (lf 13490487432)) (node (lf 132507192090831) (lf 136347898544204) (lf 132507192090831) (lf 132507192090831)) (node (lf 136348770959367) (lf 134703328460868) (lf 136348770959367) (lf 136348770959367)))))))
set_option maxRecDepth 524288 in
private def p35439 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3cac063814d27d14fae95c8f49019e05449f4d3e500be01bc36786d10fda1fbc39186f525763ec49f38eff04de09b47ce82351fa54f9e0c881171e554f9601a80371dfe064479553e386e21a149f0c31b064a2d129efc2d906c20cea775c151029a3c740c68eea8fe71fd43f992a2a7bb1bd43f786d0a7b73d842e38f6ca4bb497475f45398872115c22984590a724adc06c90272032142c7b7453982fa14e47b953d98d0e4f5e344868b0d0a496c22c93d58c5e18229e9c0f727494f4632686450d0a4f3e2d7860ca79b114c06153cb85320a6c7d653c9a6b608ac7d653c7a732401a9e2c0fb25513c86790814b1e814f0e0348311027d4e7e16b939ea72b4e5479d81a71e7d4c8e99180630e5208b29e0c0b725ea1cc29d7c7ed0e5d4e4e9d793931df14efe0a8806ea60b023c342826304ce09a40ed9304a77b0ddc15e53bb80c608aa9dcd32725754ede3ee8726a76b3d147928ecb2767053409853b181a2032c75b53af84e209b47cb53ad8e324eae3ee86d2a723018c9c853a98b8e3ed29d3c44b1f654e9603080b7265204da9d1c687096a13042a98fbaa743036405b539f85d64a2419d539d8fea1d7a9cdc3e520394e66343868526ed4e5e06a80d11d854e560d481af1eb54cc6398933105754e4e1358ef4a72300dc037538f81aa184c95a538d8fde1b7295ad2b505754e2e17d92baa713022c9be53878dca1cbc05b817d04b91ece92387b2a70b021c03181e126a64e0e12c872527031fbc3985327a64e1c9a9bfc08b00a24df607180a0a6f7018c9a9537980a202829bbc09108514dd637287ed0db54dce1f28fcca6e31a1466685ef19914dbe034868d26da01fc0b68169033d4db6346936b808e01240d146b5806a1b0c03982270d9e004435a878107954da6048844f08514d1e2279346a63f111c22590068d871c8c39586b50d861b3c3c4931ea6cf1ba405b531ba6360a7c343931d1ec23f0c7e48ecb089618547388ccb02fa1af605b86e50dd21ad435e86cf0f0a4c7e98f8072a6cb02dc1e586e926c71f743c253618502098a9afc31106e94d7639587ab0f114d6e03180651f654d6622880c2a6af089c9aac1db04cd4d4e0f08226a6a312ec7f1534f88a24cdc0318687268e3f742a984b51fb24d361cc83d0a69709649a4c26901414d1e04586870d0a10a29a2c68d0d164d0e122828f01414d061cc84c107a14cfe954933d8056099a99dc0630d0a089495d81db04ce3efa99cc18d1f014cde2258fd8a573023495c533580de00040985333812a0ae436e93318fde1d0a997c44f01854c9699280b6a65b1f7437f532b8d161a2431353298dfe4c9e3ee86e8a64b1bac991d26902611d263618748a64306bc0d98f56a63f00141e5531d810a021c7b0531b81b2034476f531980a24c5e04580a0a62b0c3c1ba53138fda1bea35cc0610d714c460308039019e0544987c06f016e4ac695886cea61b1f1c388530b8d0a07ac1335309870a0c3c1b753078872030a982c29b00c602dc95b86e906ee1af41b7872705f60892981c2fb06dd4b869708722a60306bc098526d857249b411252ff8fda1c8a97ec7ef0e194be604792f8a5f70a5c97cc1e704cd4bde3f68780a5eb1fbc37352f387160dc2978c71503894b2696486eca5df1c8c3f68714a5db1ad4367806e8d7303dc05b86e50dce1ba435a86b90d7a1c5438686ff038a06042968132a5d703e409f52e9844a4b9e38087c70e514b96098806f25c71bec970c7ed0d9d4b7e38b92dd8fde1bd296dc4c902894b6634292d7811e098a96ac08b011a0682969c08b25a3011c05052cf86e20c6c1ba52cd831a3c4a965c70303c24b2611292c78d861caa962c7f70f831fc43e052c38e5602dc36186eca5731a1c95c52c186224afe1c3836ea57b023495c52bb83c2089295cc10103114ade15c92b5816e4ace3a092b18fda1b92957c0d905721d0435a86e5016e10f480a52ad8a9e4aae2aa81c68fa3112480a46c78d8e1f42954c687254f02340c4475d8c4e18bc229860c8d971b2c3ae5289a5121d7a364c6c90fd14a9694986cd8d9a1fca951c6630d454a06940875ea5430b5c94fc68105da4a763f0874d8fe21d3294dc77506f51b3636687df0d014a6632d86a70d054a5e3318680a52b1b343b852938cd61a8a948c1c106f94a3e366877106f94a361be83070eaf1dc43a7c7f50ead1b163a7837d0d8a1dd2945c7f325131fd43a5528785aa0bb2942c07d08014a0e09683068fb31f6431d47078d921c1a940c7f50fbd49fe32d8682a4fb07542b9527b8d8a1d6c183479f8fea1e7a93cc7e50e9d0b3e16780c28f9b0adc0df8380891f1fcc3fa87cc890b121405e848ea4ef19ac1ac8304a4eb006401683b8a4e737946f885b51be549c66458c930b6a3242937d26f21860f7c85c526f87e60f8c85b526d8e4649ae3f68740a4d31f1c3805267817e030401852658c4a498e22c80c2a4c3191c32984cca4bf13f492d925c99a71a1466944d18f021fb43c944cb89a2192426545698ad21a6a92ecedb0a163b9a92bc0910736495a92dc56708a2153a92cc06701d20fec03f5257889e109292ac66724a713e4340525186861a6a927c1eb04c11ed63f887b4a49b11dc23f80c2a4971a84924c7df248f1fd43f952458cca139c34052438cce1a02920c2d9069a0ce2139c2b504e511b6234846d1bc1) (ReplayFast.packedGroup 6 0x3d7c031875d1ec64b3c7b2829d05b61a34343868b0d0a31547ad835119a632cc56888e111be31bc1ac8bd919761cac3938319063e1eac3ee8b5b143e1b04399825b1ec2099c01781db03ce0a5c0ca8f190856323c088810d1eda102c009435198aa3d6c9678b2b00d23d7c3ae8f631eca0b6c5f8831f06a2031406880d90196076475f8f6f1dde4dbc045924c86a32fc417d8063053a1a14668835306a2275c65d872b0e461eac3f686ed0e820aec3078d3d13aa02da69ec6850872030c30480ed1eea11047b74cbb80c61a1465d4cd180c61a1448182b90e8a1f743938cbba57608949aa8f6098ab4b3c7af80630eba3d8c7b2829d05b61a141bc80d518de351c15c83610e8a1f74393822a96573d7c7b286510c8a1a1479d831705fe2fc45ec4ac3846e0a3a551c38506dd1d7616d875d070a0b6c1b8875d8eba1a145958f6515860b0c15f8bf115460d4c757863f0c9a1a2c34282410642167475885b51d312b0e5958f650eba1a14596835306c22b6c18d8ac296571d7432886450d0a4ae411d831716562fc415f8c53965a0d845614bf18d0a2fc41a683611a8d2fc63428c5706a62fc2595c64d0c7e0904345859d25721944322823b062e1a243428aa316562b0c62282c318a616d493f8c5496571d7415682d916520cea551c6850c9a18fc120868b0b3a2a8c11d86450b5e34f2594c37b16374a543af4aa3857e0cb41658b29163616d4595475d8d0a1934322823b0b5e332216dd2cf0eba0b6c669863f0c9a1a2c3428aa31eca09047ae859d198607f45ad8325063231bc61ec35917b12a8e95c82ad19a618fc328864d0c8a1a2c342823b04820c5c2ce8bd919862a8c637832d059633442da8cce954709a45a292b906b20dec7a48fc11f621dcc15082fd0e9a2a8a3aec2db19a618fc328864d0c8a1a2c34292cf24a64ae43ae8fd3187a31bc1ac8bd9062e0c6411b8b5b1f3616740fe8cc2987b09a45a28fbf25723d1c7e9868d0d121a1418d839317b230f417f82371f5d1d761348b450d0a1a34344875d18de0c6c196832506560e4c5ec8cd116b6287c16a818d03aa4e4c65d81f524aa236e94e82ea8ebb4ae466986510c8a1a243458685056a333c46d835917b20c5c118875c91b70acc1578269168a4ae434288df11b63d247e08e8704d609b47d88f9d1dfe0784122819104ba3b44795873327ca05343ee86d300dd494e7b192cf1eca0a7434282db11be238446d826904c63d841358f5d046e3d7c0f0825d0e6628363ee872726a50cd633485310d450b6e9678a0d066a0b6c3af87f50ee2494c7e982411f3a0dec9bc5253941a0cd47b292b91e9209a45a28fc1049a0b6c3af87f50e9609ac1368eff03223cac07993e31f2f0b5c1754a0d866a0b6c3af87f50e9609a417d82d9141a0dd45a28fc1049a2a8c7d88e87846e08ec7ce826b1fa52a8e17d837504d22d147e08087154609ac1378fd31dfe091c76880e125723d2404686870312063400f8f8303524c1c9884bc39fe2111c7fc4b45811a1a147434aa3811a09a43428f9d05d609141208ed11fa62a8c77f826d1f82079c1324aa381a24f9495c8f4903223cac079814d27224f749f34a0d85f60cd41ba8f64866b09a4342833515460b641b0834d13ae351c50682631ec1283634289d7069609a45a2832517862834743c26516d300ac9544a0d8c7e19343458685141a3e5a551c2db0ebe1fd43a58e8715460d4c5b44aa3866a0d2c9f492b915452da631f864d0d161a1496b831b06322da417581f50b3a494a96bc63f0c9a1a2c3428bf127c20bac0fa93f09d0f0cd41a58e8685b70b6c1a58335067e0b64743c2d715464ae49f483530d0a4f843428b6906322fc2551c2690d0a4b5c7b0433584d2093419a8e8715460d4c9f693eb046e090475f8f5f1ec6017c06892bb04da1c8c77787ed011601443a082bd0c2e4df47b753ed9eba4de631f864d0d161a142ce925317e231140fe93e0a4a70c6c18c8b6903fa34d2551c63f0c9a1a2c3428c5724a63d7418c8aa2a4a71a144eb826904820c6c7b18d4704da0de477792531eb53a1e19a834b04d21a34344868506c20d344eb8d471d0e09047b1839304da3bbc929c0df26f13a1e31f864d0d161a147ae832515472f0c506c1fd0b3a3a6219ac33506961a145068361069a351c5a2868506562a8c1928bc32572023431f86870c9a1a2c0c480fb187a167474c81fd1e423de261ec24b071e06349c98efd04de3e6a5a2c1f50d1a1a243428241065a0c9419583931d622f0c55182eb03aa1d54743877d0fd64952506d2b9066a0d2c34686510c8a1a2434293e906a62d140fa823704820c5c5f893e1065a0cac1c98c55141a0bac331875503aa1df461e87eb24a52d163428b4506320c945f84b45a5724fa431f864d0d161a149f68b4517e20cb41958c55141a198c9f793f183fa167462253ef8d0a0bac3aa877d0fd61a042798c24a7db19443228685062e0c6c1188d3ca7d31944322868518ae0c5c1188ea485b70cec19e82db05b20b5c12693e3a7c64b3c9f453eb848e09147b1826b1eb94fa67b28ed125723d249f48eff032206347958f8302964ae47a4818d1f0606a40c88f2b00c204c437d87010fda1f1c379872927ce4aec0208fb104723e729f4c26f04da3e741218fd2a7c71a1c9f18f65011a4ae47a493eb1f0606240c680fb1dfe)) (q (ReplayFast.packedGroup 6 0xae40d38fe725e63e42a2fc25d001a05faa2ac0910d0e1a14a2a5309a6123fcaa2ad45528895176a1a92f31f19516e7d89459870a0dc2a1ac0910d0e1a1422780ef286a10b2a2bc3c928ab0e542154ff9a59e3fe2a29c0910d0a031406880c701a6508c13380210186113c7ef827d1e15514601a8098a89f017c95d542d8d0e1a14a169446a89b4eac399544b88ae4e62a24c0d108865032a23c5030a0e407aa21c43b00be0e64a21544580be510e1f083caa8831b0c95d543f80be1a1498582671f76079c153941d1f5150f606880c71df950ee22986850c12187ca18943b287a030c03593d0a87b3f74346868b287950c6342808f04ce0084a18543d81163c24149826d108150ee7ee8fc706961a34344868b01da038c7c58393280f3c24149826d280d50c6346868b0d0a023c13182670186079ca18452d887e034c02f83e108ea14b41e75439879201c4a1bc4b502920502a1ac023018550ce229864d0c8a1a141ba860d062a16ba964d2c9016d50c60718296a85f023c3428267005e1a1c22b842ca857017c3428fc72032023c98580d328554f3e229864d0c8a1a14047930b279d50b60488457085150ae13383e11f6a079c1538fa3283b02dc01c941ca8531a143048fd90c3e402aa13d02f09823d62a12cf11268e409aa11cfcf1df23f2428593471f8d50867df861f1f9110262048c868ddf1bbc05b52d7a7ba3f041528ff895b74c7434392d7196e061407b8adaa5af4b5c19b8f451f9e1a742608542a83f02dca0ec6e50fda1b3c039541b87c205340385419829a04caa0bc05f02a204caa0ac2db27b63dd2a09c5c7083550461a681c2a7bb0a8c9ee540f85460cdc0078011030a105412e540d87ce1af602f86bca817141c6594d4789824e922f8c6850be217cc6a3531fa63e40542219022a8131b9405b540786f20cdc5655405a7c60a747e0540383c24b0aa00c4491ed14ace05b837925660af29ffd3ff05520aac7d853ff9f7a0a9c7fc53fd8d0e3f047e3869d0a1639ca961d2c3044d4fee32686450d0a4fe62d98cc8a7ef112c7c447d78fe21f5c31d53f583c20cdc134825698771a1c61d834d06b232da5f4c68717d234a41b08c66a7db017c9f653f3866e0daa9f8c05f00ed153625a85550a994fbe26a81c4a7db00e403753eb82a2033c14d92e4a7d33f4413c8faa92f71914344864f010e020c0448f7d1df23f1c7e193470982134c2b88fc90abe25ea9f3c05f261d4f8e15182991fa54bb602f92eca7c300d401b8ef703223c8a9eec2ab1fa14cd61bc82bca5cb017c99a87ab0e560894006800325c94cd602f86d70e064cd23e8c44d0fa14c9e993822a98771a1c61d835317a11dae3e3876aa5db4bb437253ad888a02da9c7cfd305fe3d1a9c1c0f7035e021c19b82ff02fe34f49bed32d0e1d4bd600980b725ea1ada9bcc6ed04ae4dd63d58736a5f31a147cd92f91f7d4b5e96b8f7484f3079c13c53118f0a0f2296bc3371fa11db60d880850ed94ac607c93c2a53b1dbc3c5427d81161a1413e82628edb0dac0bf876d0f561c4a94ad375016d4a3e37380b6a4d73efc19b8fd2a4ab023c9855253965a0e0213cc685011e09e41324f49a75a070a78ccc4d06c23aa2757c64d0c8a16ba743d3ab0dbd34f607b813099a70cdc12b4cd1810e095a667d2a901f6069262bc35306f531560db81b525460cec629c7f70ec31fc43b04c3da65a1c6261cc7c70e691b8e3b786e297e309645adc0950e6e1eac3704b2d8fc61dd2595c7ab0d812b6e7ab869d1eb12b0e05b92b100e1287e3e386ea93ab187c30446c98d921e7246ed32d0e651d7e947875e8fc71f943f1479b8dda02da3aecf6525723d2229cc7f10f35102e0a582ec86a30b5c17642db85b61d7496783512572102c7a488dd1f0606a40308fd30a721a343438685031200ac00f802d01f606944ea8fc1143e3fe45618439088e10b47f84ac38532021c9c74a1f9f063d2432286890d0a193c50f845308b23fcc7fb85711fda134c2af84c11c9d287e344868b0d0a030c30480e30c5d2756342826691bb14e42058fd30d0e1a140c4818d005603ec77f8f2b0106032c01e80950db61fb439782671dfe020c7e98fc1053209640f081df1f6208dc7ce48599fa61a3434386890d0a0ddc1c98189031a00ac07d8eff1e56020c065803d012a1b743f7874305720a641338fc088174ae429c868d0d0e1a24345868513aa23742058859072606240c6802b04ce0a4a46ec5390d1a1944322868b062e4c2c11b831b051e23724eac5390d1a1944322868b06ee23744ea831726162b0a4eac3770d0a2fc461e8cd293a71cbc93582b890b31a1442c48df8c2a333a46ec68515a22cb41a98ada91570784454d38325750d46967875d05b622a41a88f5e91533d9429c8685261622a44558ad1165a0d4c18d8ada91571a343458ac291533d94346868b1586102a42ccbf118dd102e3428c5315a10d4616d875d0a724b3c346868904460d441bb839306360cac20545398d1a1a2c342808f01160a4c42c440b80c61d747b192cf1eca0a7416d86870d0a237420588a918ae22ac61c8cbb0e461fb43a082b9018a03640618f6f0a72496c7ba869d1ee5102e46e875d1ec64b3c7b2829d05b61a141b082ff13a6102a46ec75d1ec64b3c7b2829d05b61a1446e8bd905fe102e79d813f0056099c9c28f6086a3) (q (ReplayFast.packedGroup 6 0x6c421e808500be1b8c80180b7054e3eec3c5c4bb1f711b8e22b81b1017e0f8421e808500be1a149ea80b705460a9ca158fad073209f413183c91dee09a43c584330dc651429eac05f0dce1ba43f787dd0e1a1e142fa83c8a007115c21e86e70dd21fbc3ee870d0f0a51142fac1b1080e02140078399030a0cdca154407a006101c2fa80cf01a2034ca3f9459291117d696785f5080e3fb29cac0b7265204ca9b9c6890d161a149ea45f5a0061a1ca4b8553096a101c042805f0bea516c9b993951ff24b3c2258fd31fea51fc14f83e5034e057405b86e50dd21fb43ee86cf0f0a01c400283c8a72b1a1c8018553080e021432286890d161a143278609291a18bc9ec944b272a133ca198fd327c651247f85373a8b617d4a4b84072006021402f949f1ff2112ca4c93730f0a1f7437480b7034e4b3ca3fc68728fd52862148ff0a93f525c9e8547f9fe6496c7c1545b8bea1a1c80194970a9e15542a984b5080e017c21e83e128ba3fe49678fd30c2a13429e9c78926131eac39582268beb1a1c80194970aa6101c042805f0c8a193ca2d93990bea527c9848ff9263e52341529395016e51fc9e98ff0a72b05ec0d393951f06526e18a8374a8ff0e6425a805f0dd21f743c2947ea91b495434385530c8a193c7e093d386ea0c5426753098d0a182430f93088beb516c3439003292e153c9cc92550aaa154c25a8407010a017c21e83e128ba3fe42fa8ff11f8e4bcc1ba82a51f160bec18a81a727a63d422fac40700be525c80186870aa612d42a7855528b60f84a2e8ff9087a117404286890d0a0e641e487810f0a1fb43ee87930dd211d42388433081e17d405b817d11c251bca4745f5a4aa1a1415285f51df2275c070948ea8bb10f434286090c1e1342a2dd497080e400c042805f27a23fe4225945b293652643c287dd0dd202dc0d3948d293e3e2ca2e8f82a93f1a1c92d92f31fe55236203949727a23fe4225808528b6526c02f900329321e143ee86e9016e05f40d387810fda1b6c202948d290600d404b840f27f5526622586870aa612d402f9499072a0e64a4e939b079d52763438685012210b2a4dd45927fd526622586870aa612d402f83d0a8b7017ca4b90030d0e154c25a854f0aaa101c9e88ff907c2526422586450c9a16cc042945b08964dc4268c3cf09a211d2a4cc44b0dd21f743c283cea8b705f405b82a928b5525e203900308aa4b3c2838ff0a92b1ba43ee87852885524e9b88ccaa8e74dcca3954918c2a4ad29b9c29f05523eba98dc05f00da4c6c7df4795806a0e6421980970dbe1b743ee87ef0f0a1e54a3d4ef188a2402a203d003080e033c06380d31de2022c068948929060cdc06286870d0a4dcca4784292919523e03580c2a6e7400c22a93729de31a1c785925b1de15236343864d0c8a1a149e885b32916496c7c58f930b8e3322a45d0192052171c9fd54898d0e3e0492d8fdea9071a1ca3c925b1efa09f477854799e1609f47e44f139fa209f47895373880e034c80184510a0e4062203d0030d0e1a14a3b8406a0031a24345868508ba11049ea9014991f0f941ed9000880f4dcca3c9483200e4dcca3c83370d0a101c2098c8ea90f0de46375483866e110c21e931f28764062a3cd48328f14b660d8808525b1521622c9014a9074dcc15180850362017c05b86e90fba1e1437387ef066e400c34385072906154c25a939b07921c34042800f02fd520e9b982a30a0e400c228901907c202140d8805f016e1ba43ee87850dca1fb436794452903017c0028072a8ff0f9c1e4547d88a21164814547b80be1a1c1f083c90a9a11c29b9d0030d0e1a149b9947781225082a33c0910d0e1a14a10c45508514dce8019421263e519c15581b12006021402f80b70dd21f743c2947724aa3f1c7e19255073251ec02f86870aa612d49b983c8a8f7495422894431f9151dea33900328d651dca3cc507200d51de15581b128e7021402f80b728e651d604786e50fda1b3c02f868504ce079c7ca803900e60f947dc5473811e017c342826728e3076c961546f81d615caa36c05f258551ae15580850362017c05b86e90fba1e147e38fc300be1a1c1cc83d1288612d47e4946988a2154aa33d00328424c7c7e8808f26160d2c9ff81b1010a017c05b86e50fda1b3c80a9361a6c250b61f2902ca6c3023c02f868500e600d401c8f1326c23eaa9f4c6e90fba1c9c37287ed0d9e3f44047930b1f7a0d2c9ff805f0d0a4fa40ee93ed04ce08940a4802100560bec17f813f1eb150860d8808500be1a1c34284590a9e1554a1292550c123f0ca31860f285a1e043c283e70fda1f743c986e908ea02dc14e9420a8cb0bfc9725463a8c2401c7e1843b279e402aa30c443087a3f1c9e79018a8a70a741538faea88f1a2434586850c1250c4317535780be1a147d98fc3011e4d5aa16c68708b2154c25a805f269a50ae7e393cf2855509622c93d0a5b303dc17f93a4a00750b4281944725b2400c9678ff6a007509404281b12005509606380d32849400e81782a52006404c22586bca5b350b4281902f288e404c2258091010a3f3c9858fbb0552514c96c8ff703625182a29d453288d518680186bd2025400e343901307b60f848019257204d4b66042805f0d0a023c98592d91f76099c1ba837104d20aa40ed82fb06ee089439587230f561fb43768741016e) (ReplayFast.packedGroup 6 0x1e0696782c70bea49b43c086450c9a16cc22e86890d1618ac1f0931b1f623ef419b9492a6370214a4652f99fa6515c7f4526da59e4ffa3c0c2c702f611741f085f50f02021402f80b70dca1fb4367947326c11e06322864d0b661a24345862b26363f422fac3e1058e017c22c85f5016206cc8078fbb1fce0dc41ba837705f61e04a208fce8f0302fc342826704c6076c134926c8beb1164163808500be17d41ba82fb0f023eec7f3829b016e4ee4a3d4781858e1e0412592f927960a847d752f98f0217d41ba82fb08ae021402f80b70dd21f7439392f9289e3ed297cc08500be3e56a4a80b68f0317d422b80bf07c20b1c042805f0d0a507413381e728f64be414d8fb51f2a00e403986cf0fda1e04a2152f9858e017c7ee92f9073200e403986cf0fda1e049a883c8a8f71a1405f83e106e20ddca0e826304d2017c05b86e90fba1c9c95b933b86ea0bec05f933b1f5d50767df8fad053652322fac45907c202142fa8fbb1fee0a9ca4645f588ae02fc1f082c7010a017c342949f28f6099c0f385f51f623f4c7ce829b283917d6163808500be514c2fa549f88ae0b1c042805f29034f8c2fac5f5016d51ee22b82c7010a017c7df8fc127ab0a7405b93d528d712ec7e6545ba73240629e3c439087a10ec9e34ef19de23f0ca228fed2026515e34383370d3a32daa22d01508a6402aa1fc45908a6409aa19c5730a9d50b62678552a827171c80353e987c2017c34385530a9e12d42aa945ca7b310cc49753558732504a993c687196e32b42988ca4a04b06140008072a01f06c40d98ff6858f08ec16345f58dd21f743c286e70fde1c34a2194450bea3fc2163d459058d1e2e99380b688330a8495d42c7880e10641638ff301de1e2c21c900e8f1710641638ff301de101c3c58ff708a2403a3c5c419058e3fcc077840703661e2c807c9d50d0e193432285b3132e266406149d58d0a27523c5c419058e3fcc042805f089e114c7f88fed27fe0e6405b86e90fba1e141f383ca858f0b1c21c93d10d7b1a1c21c868526ee4c7a163c2c708321af40d8808500be4f449ff80b70dd21f743c2878b29321b943f687150d0e153c2aa900b24b63e248078fb982ba07123c5c6870aa612d402f9015285a0f3a35ec4070d0e19343228685017e114422c845528fa40642d98e6f196239cc2e383530bde51ac6908e71058a098a163c1b1010a017c35e93d127fe0b1c05b46e3a04e3f3c0778fb8858f101c343864d0c8a1a142d99457132e39bc6588e73066e1a742f78fcf058e39c235ec6bd27fe4fd40d8808500be02dc37587c70f4e101c32686450b661b8c7dd8fbd0f1650fa371c1b1010a017c05b86e90fba1c9c05f84070d0e1a143718cb11ce60cdc1b0869d1f9e4d5411646e38362021402f80b70dce1fbc386840727d11af60d88419010a017c22b845320323edc8058399054e02dc37487dd0f0a0f2c1f2902488331af420c86e3080e1a1c9ec85530a9e4f4425a85551ff23fb4343864d0c8a1a141f0842f0b661e047398e6f0fda17bc3c98474a7b3101c042845908aa3fb47fc8ff10732510ca2d8ffd8f061fbc3c6441988321af621c843d08824f4480a44198dc610649e893ff0d793ee604780c28d7b1a1c2a984b527a202140d8805f016e1ba43ee8785085e1b9c3f7878d0dca1fb43c986cf0a9e15543429015201e0fd423886bd26ee401a35ec407010a520421994131e0a09f47e1442f80be0f841e7441983621b8c203808500be116422a93ff016e1b9437386e90fda1fbc3ee87930f1a1e1420c8fb31f6a3ef41cc943328f5106604281b100be02dc37387ef0f1a1cc437287ed0db6115405f84070d0a1af41f09485200e10bc20c84170b8e00147dc46bd810a06c402f80b70dce1fbc3c687310dca1fb43678455080e1af4803842f2902105a35ec08503621af2371c6e31fda3ff4371840727a24f62a4bc0eb0185523602f80b70dca1fb4367807300064b0a163c685011e098c16380c29ffb1b8c7fe8feca8b7504c20b8fc1086609f477f4ffd8dc6101c02f8ffd27e9515e37387ef0e1a06c4203808527d34fa4a28c337030550fe34e8542a7eb101c9ecc6870c9a191480990150b6650aa7fec1b1087202fc042868508ae401c7d982a7016e1b9437387ed0fde1b6c38687310f1a10bc20b8005281e3ee67e1827d04c63c141348098885f0a9c05e80bf010a10bc2198ffd1e0a09f40298fc327ea0282371c407010a017c343864d0c8a1a1421e83e10dc64f449ff85b31f723fdc7fc81b327b13ee637193d127fe10f4042805f03623ee405b5433a82610cc7d6827d1ded50ae34e8e729f731ba43ee87850dce1fbc38681b1087a51142038085001e0602371c3e1087a101c042805f0d0e193432286850dc63fdc7d881b31f723fe49ff85b327b302dc7398e6f0dca1ba42f787ed0fba1e4c3c284750a620f3a7dcc43d080e021402f84571fe20e64a2187830f0a1fbc3ee878d0dd2105c05b843305422b6e77f827d1f811b8e1f0843d08ba021402f81b10dc64ffc22d80b70dca1ba43f687dd0d9e1e147dc84b515b64f640a48071000a51129ecc0c1017e1a1c3428141200700b42154adb810a06c402f80b70dd61f1c3d386e70fde1c3405f840702f61a1456d943f04ce13040ed946d1e853ee637487dd0f0a02fc1f0843d00be1a1c34294568dc7)))) (q (q (ReplayFast.packedGroup 6 0x34406380d308121af43c08eff1ff24d1c7f885c711971a1c32686450d0a16cc73747818d0e101c37183370812193432285b319611b8e20382c701a2034c20480cf0d0e1b8ca448fd31fd23f9c34e8e73058e03443718409287a022c7df930b20251b8e20382c701a2031c06984090d7a033c32686451e26520c56d86e324aa3f3ca1a85a927f91b8e16380c7019e034ca4184091e26101c3c086870c9a19142d989971ce61a743714781880e0b1c06880c701a6102435e864d0c8a16cc9fa83e70d0e1a147378e731afe17bc23c8e708d7b1a1c3428fdf1fe640a4a3c833728ae32cc81385c720321154a2d4409858e034c06880c5080e1a1c204845313aa1e04a1e8fd301160cdc46580c288e74bf43c14409858e034c06380d1080e3f7c7f99479066e08ec343864d0c8a16bc65842c7a59e0b1a187c37918cd0b1e23986bd058e11cc187944b08123fb42218ff088131a14a2584070d0e0cdca1d8409196539d61368ace861f0c3c8058473061e110c224901928ce409a5f4cc3b17d10b1e1638e749de30de45f44e778d1a1a1c3448ff9205e496c1c98f93205a0de40ae8be9063e28ba73ac6bd08e532d699b8fe8858f11cc163899f1f861124a3094671f9d267e21c94468f033f7ca188fbe88e74b3c23945f58c2639da239c30f133e021402f8473058e17d492a9405016e1b9c3f7870d0f0232d4a068fec996b101c04294508f034954a068fc28beb0c3c4cf808500be17d49ff80b70dd21f743938cb51cea3fb4203830f04963bc49ff86870d0a0cdc65993990f024ea47de4e75996a39d47f650138c9a19142d54e75996a3ecc187899f010a017c2fa93ff08e6101c73a8cb51f8539d604780b70dca1fb43a086850f164b0c17d81db1876099413482b8996b0c3c4cf808500be17d49ff80b70dd21f7439386e70fde1c3465a8e75066e3f8e9a98fb09ceb101c0c1c085030532d632285f50c9a16cc9ff830f133e11cc203808500be1a1c3428cb51f623f047fc808f1cde4b0c73981db0bde099413492b4996b0c3c2fa899f010a017c9ff80b7196a51d47d64cb5880e0c3c2fa86450c9a16cc4cf808500be4ffc05b86e90fba1c9c34393bb19620d8473945f5861e17d44cfc1b1034e51fc80745f58bea0b1c9f18407010a017c05b86e70fde1c344cf94511f61267e37487dd0e4e1e0602f93528beb17d422993d08beb11cc18786851f6e3f247f982a7011e099c13181b103b609a43c04473a59e0b1c2398fd889a316ac7394473858e3f4c0d8808500be13447f482ab016e1ba43ee8785061e101c2fa925508e517d67f48fdf1cea1144a4c44d1858e3f4c0d8830f1fbe114c268925508e650a2268c30f058e3f7c2298fd30362101c042805f28a602dc37387ef0e1a511c935818288e73efc2fa83e51fc50c3e9e3830e885f0cdc17f8bd0861f4b3c239842f09a23fb492a845d058e1a24345830f0c5610bc2038687202a3f0c30a833719691346239845d058e1a24345830f0c5610bc20384d08f03021402f80b70dd21f743938407256e089417d8c3a89a3193432290150b664c82239c2c7085e3f62187c42f08ba11cc1ba830f058e3f649b9837505f6021402f84591f66404c14d81b3260a02dc9dc8fc288e710bc22e82c7080e021402f847309a249549b9940508b2115c80790071fda3f0c05b86e70fde1c34398878d281e10c420b44d188ba0b1c344868b0c5e10bc26886850c111346042805f08b2403c7d98fed054e02dc37487dd0e4e3ecc02f935326ad11ce1638fd8885f4b3c22e82c70d121a2c3c0862b08e60f84203805f0d0e10bc92a931b133e06c48078ff90aa6153c30a84b50aaa13424cfc781085e495496b8407058e1174344868b0c564c6c239808500be1a1c34280b70dce1fbc3c690251ff23f0430a9355133e5282812c781085e495496b808500be02dc37387ef0e1a1b943f687930d9e101c163845d0d121a2c315931b08e60f8498a833720494c563438fd10c2a39dc23a869d0aaa153c7e7442f88ba0b1c344868b0f0218ac2398407010a017c326864527fe16cc21780b703623fe49908fd2885f191432685b327fe1174344868b0c560f8434386e50dd21fb43ee86cf0f0a1c9c21784b50aa639d4990942700d24c52990c6151ce14c5625a805f1f7a509c03980770006052411282fb028939d6322864d0b661a1c7e98fe928563f9a3c0c2c708ba11cc9b945f5810a017c16393e3016e1ba43ee87850dce1fbc38686e50fda1b3c12584070d0e49ac465818501e2003c00080f7079201c4a1b8f4688e7117416384070d0e1a2434586850bea49543c092cf0c564c6c23981b1201e3fe47e084550c2a3fc42e38e7488e7101c16385f524aa1e04967845d0d121a2c315931b25ae0f84042805f016e1b9437386e90fda1fbc3ee86cf0f261c343c29315204a0cdc7fc861508ea149c2395025880e021402f9024a6371a1c342926b1fd232cc65b85ef19694c5622e86890d1618ac3438fc11f7e3f4430a8e770d3a3f3ca2184551f8d1e062fa84590f02403ca4d93208f0317d498a8780a4db3f9c2608f468f03115c163808500be520422b84590bea49541f082c7010a017c7e08fcf27aa3efa2fac3e108ba0b1c203864d0c8a1a2434585f50c5616cc936878103623fe4738861526363f4a738c6871ce14c6e02f86c32675) (ReplayFast.packedGroup 6 0x1e0404382a50b8e3fc42168fed0872113c22a8f351fe63fdc1f081b715851e0656d82ab86c61a1c34282ab139a49543c09377132d27364e682ab0f023c4a7cac05f1eb23f447de81b505fe4b2c7ca4eef8d0e02340c480fb01e24ae416382db00be022422385c71f5a3c947a2814d05fe04c438087c70dd602dc06780c71efa063477c49cd86c64ffc15582c700be1a1c34289cd0aa612d47778091085a00bc016839525523dd47af844b07a21e243d5872b04ce0b1c02f93531ec13bbe1558687139a154c25a836327fe19143278eef2572133a777d31f058e017c7af8f6d132e0e6413c83d11eba1e240ee9308939b19141b1864d0b664ffc15582c700be1a1c342840920160244216802d072a0e6c9548f671eea3dcc1ed844b0d3a0f2c4e687850fba1ba405b80c71e6a4d1c777500b86c60aac805878125994b5e343808d031203c495c82c708123d64a138fbd05fe4e9406780c719494b36322864d0b660b1c7b78f751ee6265c077869d011e272c061500b86c60b1c20493ff05561e04069931f058e101c7b647818d1a1a1c3c04997858e5052155c23b058e0aac81280bf05b61a1c3428997288a3da40c4802b04ce3f0c2e39007286a402a812c0bf058e0b6c343868508a251f422a8f6f203206242e3802b04ce3f224cbc64506c619342d982ab058e193c4cb943520523dbc81392b90d3a3d4c26984c11cbd265e163840906c64ffc05f82db0d0e19443228685132e4ae40c48317005603c407d82670dc6033c0638429194a171c7c5818d1e1110a6322864d0b6610a47e74997887202fc16382db0d0a3dd47af8f6d27b6022413e82671dde076c063946c855708ec16382ab132e10241b193ff2049265e05f82c705b6521422a9413132d40960698439017e017c34386851e264ae40c4802b01e203ec1338fc31f663d34797808705fe053499246e388720b1c16d805f0dc6021c05b86e90fba1bfc7ca85c71f6a3d446588f329f2b017c7ac8f3919623ef2371c439017e017c03686e31f5a3d1404482ff016e4ca49da4f13858e3da235ac3e101a610e405f805f080e1b8c7a88f33010e00dc0a68ac285570d8c155823b08b71a1405f8687031200ac13380fb01e24ae416382db08b6115435a8e73836a3d647a88e4b8b8e3d1235ad3dd0d6932c617f93b28d6b034c21c80bf00be101c7da86e31ea23ccc0f086b488b71a1405f8687031200b422e842b08b532969668f928d6b0bfc0a6932288533f447d68f450d3a0bfc62842ab81a610e416382db00be3dd415586b524aa4c749ed8455081210a235ac2c71eea0aac1f080d308720b6c7af86b527b6115429646b5858e017c13e86b51ddd14b61638f750c8a19342d982ab01a6117421c805f0812116c7b9869d139a10a605b86e90fba1e14a2a4363858e1a3434389d51e6a0d8c7b28ff3011a062400f80fb0a5a0b1c3ae8f650d0e02340c480fb1e5605349f2805f0872115c22c8ff11fee3fb41cc8e7286c72754163868d0d0e0d8c7ca836308520b1c65886850c1232949e84cb18d0e023404580911dde4f647b64ca5859a523a1b1c42913aa3cd416386870c8a193c05f843908ae1164204902519623dbca1f9019257206240448f5309a603c42608e4b194a0d8c7895025858e11642048439017e275479a805f132e021c15180b70dca1fb436790249e270d849d24cb1847632c26a3c4c1283132c616384590812115c21c80bf13aa3cd43438d471f6a1b8c7b6901f054e021c6584d47858e11642048439017e1a1c3428d47031200ac1338f13054640b61538fac9e27275479a84069a8f0b1c22c84090872275479a8f5f054e101a214c9d51e6a0b1c346868708523d947f9808d0312007c07d852d058e1d747b28687011a062407d8f2b029a4f9416d805f0872115c22c8ff11fee3c4c7f6442993aa3cd4163868d0d0e351c2148f959ede1e060468189003e03ec296cf95018510a64ea8f351a8e0b1c3468687085214b47b4808d0312523c07d8f948a5b275479a8d4727a110a634289d51e6a351c304860f0f020a8c04382c700be1a1c21e93e9081202dc20386e50dd21fb43ee87930f0a14b47b9901f011a10a279ac2c7019e031c0698f8d1e1606347b74d47858e11642048457087202fc3c082a3010e275402f8687016e1b9437487ed0fba1b3c37f90251a8e3dbca1f92b903123d4c07880fb0982506479a5025858e017c3438f69257206247a680fb1e5e404e01b8f57829a01ba6a3c2c700be1a1c2038f6d203e4ae40c48f5101e203ec26094191e6532c695c81891ea203c417f8d468f032754163868d0d0e32c43c092551f923d849e3808d031203ec7ab948f1f2b038407581a49eaf0b1c7b092b91e8a1a1c046818901f63c940a6803705b6017c22b84590dc63f3c4cb8f13882a39ce1f084c100e239be1e48d7fa5ee1b3a4eac45313a92b6e16386870d0a3d947e086bd811a1af23c0d3d119620b1c05f845708b21e044cb86e308120a9c56d4cb1818e034ca3c4adb811210e4163805f016e1ba43ee8785080e3dbca1f92b926823d4a4cbc2c70d0e1a147b486bd1f851e0616386870d0a3d7c35e8fac8dc70b1c34386851eda3f1c35ed33d031110260da81b91eae4ae47b9440780be02247ca42c7a59e0b1c06980d1019e101c20486e30d7a522497c8fe68d7b08ec3718407058e)) (q (ReplayFast.packedGroup 6 0x10e49ad80b70dd21f7439380bf0dc632ec7af452d8a5a095a371c43926b602dc37487dd0e4e1b9c3f7870d08b208ac21683370a5a091c1128ec88a5b00340f081851f6a142c7dd445b8d0a0b2c7578606885b08ac214c2471da10d8e37587c70f4e10e47e38f611f863f247e78f7d0a16157ca35853e858f11649b942ab8f8e1be2115d2cf058e1a1c342822b1eca02340c4802d055610ac7f842ab858e08ac3ae8f650d0e02340c480fb1e5605341558ac327ca0b6c04483631f6249547e087810b8e3fe420393e7036e06a47fb93d71f05101e2218fec86c70224163822b0eba3d94343808d031203ec795814d05562b0c9f293910da21fbc36e8363036e06a47fb8f8328fe063477f8433012d0d8e155822b1fa60b1c3ae8f650d0e02340c480fb1e56053456193910d9e1fb437d86e505360224078805f016e04cc21c8445096a154c7fb422b85560b1c3438685045602441b1806b24aa1e04a25840728421022203c6850d0e02441638407085a3da2203c6850d0e02442148407085b400c0c44407858e017c3438f631e764c747ba80d1089602dc37487dd0f0a101ca4e839507363d9c1ed83c9096a13042a98f7288530b1c02f92b91ec64c747ba80d1089602dc37286e90fda1f743678785080e5274016839507363d9c01d83db2871101e1638f750896113ca2a8f6e86c71a1c11582c700be0d8c05280b3081211542a9949d15b612d41ca839b25723d9c7b48c8f007639bc03943638556514c343822b01220b1c1b18fd91ed23ecc06892b9031203ec7974363855608aca2983630d0a1a1c04886510c8a193c20392b903120c5c016842d08b6113c22a8f531f6e40a481384d305fe1a742608c32880f514c1b182c700be3dd47b18f5f08960344203949d07363d9c1ed948d0d8600241134407858e113c22a852d1edd0d8e163805f08ae50bca4e802d07364aa47b38f631ed23d7c7b0803b07b6034403986cf0fda1c8c9a9422b858e0b6c1b1822b24aa265c95c8e7306c608ac92a89970d0e02340c480fb05562b0c95c82c705b61ad49ee840700be01b43468689085240547a88f331f8e00dc0a6808725da02dc21c90010fa217dc80c901f24b60e4c9fb837902f228f2214c363045649544cb8687011a062407d82ab15864ae416382db0d6a4f7402f806d0d1a1a24044878b085202dc2228447082610ec79c902f2052053492d83931f2605e41bc8a2e88530b1c16d92550f16017c37287ed0d9e10a42e390131e4910a637287ed0d9e017c8098f388457101c78992b9045606d47a6422b85560d8c20393ff1e261a1c046818901f62b0c95c900b06c64ffc15584071e264ae43288645062e0b1c16d8429045632d42228447082610ec73b902884572d140448687011a062407d80f115864ae402f80b70dca1ba43f687dd0d9e1bfc371822b27c23d0c7ab8f228457022402f80b70dd21f7439386e50fda1b6c13482c705b64adc61d92c30456103c00181dd05fe02647a082811dd91b8e02f8f471e5232c47d744298d0e02340c480fb01e24ae47778f94880f0d8c15582c705b610a492a899725722b0c35a8e73132e1a1c046818901f64ae49ee931f00be1b8c2038fc71ea23ccc0438037029a02dc37287ed0d9e4e6c03844078d0e4ae4322864f285a4f7402f8089016e1b943f687150d9e0b1c16d92b90f161a1c046818901f6114481284070f2a171c7758ca506f2070a371c9970d0e02340c480fb01e24ae498f82c705b6017c3718089016e1ba43ee86ff0f16260c2e3942728323ce24c1c05f1e4a351c7e7478b9c963d62371c05f1f8e3d44799901f010e053426093948d6b3f747df85c71fd110a61b182ab058e4ffc35a92b90852102456d845b204910a6155836327fe1ad4343808d031203ec078802b0c8a4ae4561864f0dc650b41b193ff05561ad404692b915861a1c0c4802b01e203ec371931f00be260c05b86e90fba1bfc4e6836305564ffc35a92b913061a1c046818901e21944322831715864c7c2148f35168a09a43c549838c9e1914269864d0b6602247a8901f0982260a3c5c6450c9a16cc02f92d7256e4ad49b8834d0f153cd67ee938f1e8e49b404493a488531ad495c8ac3263e017c214808728051b8e34282670dc51ad6322864d0b664c7c16386870d121a2c7ba8f631eda1ad40d584091eb6496c3158f6f292618541b28ea88d6b02241638f6301a250321b1c6b506c60aac3438f13011a062400f80fb1e694b2e23e862e9e6b1a2434586850c12030c965862e9e5f3d3479a8f2ea5971a3496546b586c60aac34686870d6a02340c4801f01f64dcc06192cb81da038c0d2500b9f6a3d447998f3585fe05349724adb858e1a1c322864f285a1022561c0cf01a24ce4a1e49cd9e863c8c9d194188d6b0d8c15582c70d0e3d8c7b6829d01124dcca2481ab0812496c7ad436385560b1c02f86870d0a02fc21c845308b23cd420483632572062401580fb04ce1e0435a90071e9a3cbc0448037029a4c3a35ac2ab0d0a02fc3438363031200ac133878101f64ae416384590812114c35a4781a7c650147df46b58d6a3f2480c8fdf010e5122203cf3500be3c947a28fc9006e506a1b1c2c708b210242298f3508723d8c7b68f6f1ed20a7420342ab858e0b6c02f86870d0a0d8c1558f650eba3fe4046818927ca00b407d8f2b029a) (q (ReplayFast.packedGroup 6 0x1c340658085030209140009393012904f604c868d0d0e1a243428393027a3eb47d78f7b074b0cdc37d413d8d121a3404c83930096114ca2980850d0e1a2c03180930aa612d44e680e3074a0cdc0f08cb7199204f46598d470a02260c15982570e661f74393822506b211c456a4d4788863e22280c0630362021405b92d90dce1ba479f87ef0fba1c3439887850a023e22664c22b0d0e1a1476186fb86f231bc37d8c66996f0264025868d139a038c045822b0d163b3c643c0472685260e3428c868a03503c4c183c8874b1a1c229854f0aaa514c7df8f7d06f2035465b413d808e019c04586510c9a19143278be9062e04f409d9259074a09142804cb7836202140e3871b0f8e1baca3180b699671a141bc8c8798de1bee2078c608a5b1bac05b409380c61a2434680990726514c0d880850d0a0c3c4e68093066e1bec371850b1f220de406a8c6f082602dc37387ef0e1a1cc4296826b048a3ea2371c0470d121a341c9863f0d0e194432686450d162fa4633831706f205c492c82450b423e143718f788df7011c31f86870ca21934322868b1fce142c5f4831702e249641228fd50b423e6c371c593195d024e04986890d1a0e4c22e9453036202147df8f7d1f9e508c06a8ef1088a02dc17d86e90fba1c9c9e4430f84561a1c7658ecf1d86497419b830e80970264346868b0df6012c7d683370dc6321c652c471196d321e7d78fad1f6e1a3434582931dee10cc1368acc8dc7012c7d6833701323ebc34686870d120e4c7bd837918ce142c3718fba8097026437d8ca5190e32cc0254cbb88764e8265bc0470116039405046058b5e1812238c245051d012e22c86870aa612d42a7855500c6514c346868b0d0a0a4c65d833700963f7c785826d15a22b3c2078acc8097018c0d880850876012c77e8f0f01b202dc37487dd196e3c12025c43b066e03940318067036202140668433016e4b6456686e504da09bc3f68f471f361e4c0b6804b08e20f4c03f4cbb88b21a1c2a984b528a606c40428fbf1df23f247e680cb087602dc3748fc30fba32de1cc83dd2621321e6438cb3808e022c0729344990f1a34343868b052632cc19b8cb1190e3f7c813826d0a162b3a658c68d0d160a4c3438efd1e22142c6588ace990f1a1c2198acd190e09b42858fe699671a3434582930d0e3efc77c8fcf1f92142c2198af1196309149c94ca581321beca29868d0d0e1a241c989cd0dc6323e03181b1010a2f6419b81e118761b9c3f7873104ae09a46164c3b98763f7c7c6902701aa4eb261dc43b016e036406b8f80985b011c06e931697b31a242b886871f7e3df47e78fc915b70de4285855f1a39273634681a08df7514c0d8808504563b2476f8ecb1d9e018c06c843b066e078405b86e70fde1c34398825704da3adc37d81951d72232e07a817e8df70cdc343868906c61b8e22c94328a0307cc018446f80c64e0a13ec22b0d1a3ba492e8ee728ae3b2c13e81a0885b142ca2b86e286c71a242b8822b0d0e49747738edf1d86157c65642798d0e1a145ec89cd17a1026604c822b0df502662168085036211bc98f935b06c61a1404782670042098c134827d04f2140404c878b81de4d62280c46f048e191432685b304561a1c774925d28563b9a237c22b0df608ac214808508de27543428363011e098c134827d04f2092c9ad94630133091c1158edb04563b2476f8ec71d6e0a9c01f8433019a4a5404c43638c9a1914342836308de50540d88ff11f823fe42e385b3119605f4664446f88de3d94a12840888df50948074363845610a4322846f0c9a16cc28094150ca20d8c18b83370f163ed47a882ff17ad1e2e280846f282a19443228363062e1e2a561c6870c8a193ca16478b866e1a1c342850719662f442e38fbd05fe1e2c9fd450188de5054328864506c60c5c7e08fc71f5a3d1417f8500945f077411245018d0e193432285b30a0e30da237c6510c8a0d8c18b846f1eca3db47af8f3b05fe1a1c322864f284a3da42698f7309821404616446f86c611bca128247085d27362078bca885f1944322831704561a1c7648ebd1da24974217446f8ca2191418b8fc11f8e3eb47a282ff1e8a1a1c322864f284a3f0c2698fcf0982142c616436386c611bca0a46e3a05e1a243714781805a0efa371c5710f0240a2237c3630dc6091c237498387a64dba3c0c687066e515c656855f1f2511be115864d0c8a1a147688edb1dd20cdc2e393f886c74f4411586fb08b208ac2378363048e3b9a237c22b048e3b6a1b1d35b08720d8c371845b263a1e043f786e70f0602dc123846e8f1b16bc303446f8a164d6c22c843913aa08ac34386891da23b7c76b8337073232dc237856b195911be298846e8f03142c22c8439017e03ac4ea86890f1a1e540b687811fe63fb41cc841708663bfc02380a1057e15ac0ec47958e1a142c11594511da10d8e4ea845b0f2a3dbc7ad80d706c64f423cad3d113aa1b8c22d845906c61e544cb89831f22035ca1f4997a032035c7c54983866e1a242b886450c9e142c264932688df11bc1e447959fe6035c7c147818e1a142ca2846f984563b0c06b8ede8dc708ac1238eca88b7116c15182a11f61116e8168fc086c74d6c22c843913aa4c7405b836308b61be437146fb848e3afa37cc43926b602dc37487dd0e4e11647f182fb04562fa4123925c8dc7) (ReplayFast.packedGroup 6 0x155430b828180fe0f4c23a40d78d121a2c343925b0c56514c0d880850c9a191406b830f0b56184c18d8280861f1a24345868724b618ac0dd864d0c8a52242d586110a0e39c2131c22b0d0a3b2c76f83370b8e237a06bc3770d0e496c1158ee91fd23ef48148245087603647d580d704d63f440ea830f0a9d095e025809904ae408c80f869d20463f7432686450d121a2c238425784c6024c025809909a2095c32686450d121a2c31385ab0c2634fc2f8d49306a63aa2280c22b1d964974a2b8ee689a3514c0d88085045619443228ee91f7a40bc03380e500c61f442858be902ee091417d83171f5607740ec82250aaa1cac3d587130f52060429f80f1096a0502131c04b0132193432286890d16098c7ee9023203e1a74238c6270b56184c75442638132024c025826304ae193432286890d160c6c31385ab0c260a0678c949284c708ac343864d0c8a3ba47de902f02ee142c18d85ab186e0bfc7ac822b1dd2019c322864f25b5095e7f48fe70a161a74343864d0c8a13420e4c26b159d035e7de8063256d024e344868d01320e4c02594530362021434380931f6a3f748118f8b00c60de406a80d70392407c12b854f25561c6c3e386eb0e8e02dc2f8933484af10e428041c99f1606c404287d1016e1b943f68715038e157480e40d79fba3e2c1bc822b1db6019c81186890d1a0e4c34586851f8e04f419b808b01ba31bc63a842f018617bc228862b18e1024e344868d01320e4c025945303620214343809301ae07244e682571ef63e4c23882630a9e154c25a8281056e1a241158ec301ba011c2b980670c7e1934322868b0c9e16cc267817100fe4964122847d0b363e147bc85931d1d098e03193f7011e1a1422882631f1a09a406c949088e31a1c32686450b66141c690428180c64fdc0d880850501095ea2981b1010a1a1c1bc80d508e23ef49d382570a9e4aac38d87c70dd64d6c05b42579f7a193432286890d1611443158fb70b66095a238c0d506f206c40428471088e1406031808f0d0a098c13492b688e3018c06a837903620214343830f0a9e4aac38d87c70dd602dc2219014861f018c047868528fa098c13492ae850302dc37487dd0f0a4d347c441c98d121a3404c839300961a1c140847106f20c3c7de93a71f76142c47f81c888e31a24343868b1f263e44285869d0c4e17d2187c6890d1a0e4c343868506f20c3c2838d231a5217bc9958d24861f035403194530362021481787d10a1602dc77886e905f61f743938245044a07747d5428184561a1c7748ec324ba3b9c1bc869d1a51035e344868d0726514c0d8808504561a1c7678faf1f0232d47f4806303923f9c18780d70a9e15cc140934f26ba10b2140c08f0d0a076c0ee826505023e6a216c063044d035e0318f81011e1a1422882671fbe076c06b92c2861f023c346868b0d0a4bec13141c9a8a606c404286870ca21914285869d17d234a418b8171150e07040df8541016e287c3d340938d121a3404c83930096514c0d880850c9a191434584710126072403389cd0116037406184510c564d6c2d9830f066e522c65d86e70fde1c34398842d001a141c0c2442d84ba171c7c983790c2e31c2187cfd11efa3f241bc82578c2a34fa0e4c22b0d0a3ba47658ec30b8e0cdca4340938132012c344868d072611c40e4830f139a0cdc216809304ad10b64e6830f28a6323c2168fba88e31a1c34286b524d6502a025c0990d1a1a2c342804b011e098c133802103ce0a5c23880df0186114c32686450d121a2c342862f0f1911c60258685011e098c134809928a606c404284711f6a3f747c5806306f203544cf92b688e30264025868b0d1a1a14047826304ce079c14b81db004209a4a2981b1010a08ac4cf847108b2030c06e85011d9d11c6344868d0726514c0d880850d0e11c428080dd0186114c2b8935b0dc63edc7bd8adb1f751b8e04281b128a630ec37486058fba1c9c113450184563b24761939700c60de495b447184561a1c3448ecf1f023f9c06e850b0186114c2b88fdf0abe347465683531cd5095e7dd850b0dc50726344868d01320e4c7d6809317b1012e04c945303620214115868d0d16012c76d8fb51f8e018c0f083370392329412b443f81b210fc05b42579f8e3f7434686870d160a4c784826d01962b3c12b8ad50e621fbc37380b70a6e407c92d9019087a401a0e4cfc7066e3ed4031822b1db6019c7ee945303621a34343868907263e2c1bc80d5027a0374023842f08b2153c2aa857308e201fc0a481c9141a1c62238c64d0c8a1a1423e8604885f1a1c6338c750d12407c297856f18d104f67e38fdd0d1a1a2ca03404b81321a34343868b009604f492d80ed08e2140437d808b190e03b4343925b0132514c0d8808504563b24217925d1dce018c0f0879502de1fbc3928769107a4e2c5f4483d80d2022c19b81b1010a0ddc9f982fb027e006407881850e221f1c39a934904ad1bee19b809928a606c4042868d0d0e1a2c34282930df632c413680cb159e20f4568850b08263eec05b81e126f11bee115868724ba39d475b4501866e03b4343925b04561a343458ecf1fce142c4668245051e3e6c567826f25a23bf2238c0ed0d0e496ca2981b104561a343458ecb1f7e3eb47e78063088a142c238808b190d11c61158ecb010a3be406580b70dca1b9c3f687ef0db6))))) (q (q (q (ReplayFast.packedGroup 6 0x1cac3d586e10312063478481c98106032c138803f012906260258099027a08ac76d823f1f6a09147d181dd1fe2514c95c8f5100c20bfc11287230fda1d043288645062e3f740bd82db0d1a1a241c98f8b01aa0de45e382b904a209a45a28fc6827b05ec16d92b9011a1a3431f86510c8a1a2c04481db047e091418b813d031206340bb829703162d1417c845b039208b49c9825706ee075442c80890d0e06d413192b708721114209854f1f760bfc55f42638c9a18fc345859d01b2032c77b8f0b1dea0bfc1408ac10b263c0212bc63f0c8a1a243418332845b116c345868d052e04f43288645062e02243438faf1e523bf47cd8fbf271e010413781dd044a2afc395840f0f561b8404e41c9827a3d0c7a38f411dda3c5c9c981dd019600f404a86050dbd062695c813d02f606243ae8fb11f063f4c7ce81a901aa4aa40ee829b011205ec16d80f101f63cac02092c3044e104412b41898d121a341c992b90ca2191418b808902f60b6c5f48413082a4ae409e9453045a0234343818901e203ec0e48f7b1ef23c7417f81dd0082089412bc01316561caa0e4c687011a062407d81b528a64ae409e81c901aa0de405b92b70dca09a43f68b450e2a070c0a58f2104d63c920e4c13d1f5e3ca47cd938f03ba4ba40e4422da5723cfc7a38f41035603541bc92b704d209ac5a28f4483b708ac7688ecf045a0a740ed422d8112062c0c692b904561a1c7678ebd27623adc75c829d00c206d401e822d012a1b743f786e7197602dc76f844524b63b9a116c22b04d209b45a28eca83b74ae41158ecf272e3af476181b506f24f1475c80f3029608ac95c8ebd00c2022434381c30e321c6c3ee87c70dfe1bac09980b7096a10e422285531dcd0726079814b0261026611d809882fb02343c5409980964ae411586510c8a0c5c04c842902f60b6c95c838f048e2fa41158ec91db63af417f817c813308ac214804b048e02620bec40f04f22f8a09ec06100c63d0a04cc17b05b64ae4046822b0d0a3b2476d8ec31d7a0a9c0d582ff01323ba42e3933f1d950266044806304561a144ea8edf0df210ec05b86e90fba1c9c11681db03c2099c765404b8456012c04c823f1d7d0266025822b027a012c11f8257066e05f404c804b24aa098c13e823704563b3c34686870d163b1c14781c884fb08ac92e925f058d098e1158ecf1db61a1c344868b1dd2140492d862b04c5095e0259255045608fc765417d8476012a04cc099009608ac09ec23f1da10266344868d01320e4c025925504561a2c342817d1db63f747c58fc7027a0de419b8c7518de10bc12b90230bde189c6384257808e4954346868b08b24dcc12b8239051d095e074931682fb012c04c86890d1a0e4c11f925504561a1c3428ecb1d9e0e947614099809608ac12b804b045605f404c804b047a495411586870d0a3ba476585c7066e502a04cc04b0456095c025868501321164304860f13aa495498e8687036209f47e39019132e401c1518065087a0f7c05b86e50dd21fb43ee87930f0a11d42a683ce84fb06c402589d524aa4c7411e822b1d961be476f8ed7054610ec032839907be4d9204cc04b0456026412bc23d1da105f611e8eda8133012c04c823d04f9035e9e0825c8133012c92a89d5047a08ac765833706c5012e34386890d1602640258f651eda3d8ca29808901ae05f492d8f6f0876036412b8f750c5618547ba8f5f00c608ac75f864d0c8a09147ae85ab03ba3aa496183652925095e7b1868724b63dbc06c8f5f00c611642a785530aaa12d47b88f6907ba51720bec0d700963db4044809902fa3dcc1158ebf0c7e1934322868b0c9e05dc12282811eba3d9c2d08f710b263da426485af097639520becf7328023d942048f5f00c6514c7b1822b1d7e3dbc06c843f0dca1fb43c984711eca10247b180631ee610fc37287ed0e8203641bb86170579035e0258f5f00c63db404480991eca514c7b186851eb606ac1bc80d501ae50547ba808f088e4adc134947104c9035e7b28f5f01ae110c7b440d7811205f4307861701ae3dba0bec0d50356018c95940d78d0a024e22986088097026434386890d1602140258ff11f623f4c04981bb04ae2f0c06b925b28fe18ac06c84071ff2193432285b3264205f4a49440784563b441228f9d0793077414d830f80c64b0a06bc0d704af06ec7d88fd304563b4412b947f1fea0c3c1228f9c861f1a1c22c8553096a10ec14d806303ba3fb41cc83dd27a60f2212bcfb1010a403c7fb84450a1608ac768863f0c9a1a2c0bb824504ae0a047f585a1279e3e747e9868d0d0e1a2c7e0828f04d6164c5894281809a496212bcfd304563b441228f9d03ba0a6c0318ff301b24b0a049c04b0132024c7f840d79fee142c7fc8fd30c9a1914344868b0c4e16ac3098e7081273f4c7c18fb1080e08ac76882451f3a077406a81a70536018c04292c28097021404c822b0d0e06c4a29804b0126095c92d80d71db63ed47ee90232032018c22080d90c2a02dc37287ed0e821e4c187817701ca019c0ec936d0aaa0a02187d3bd1fb9035e04c804b01261a1c12b925b0d121a2c31580d709a20c3c2fa864d0c8a16ac30985f08beb193432285ab0c2634fa13cc27906a63062268d453036202147f48fbd2052018c21d80d9016e1b943f6879301b208ac774847181ca019c0bb81d926da) (ReplayFast.packedGroup 6 0x4fa387c15d240d1c2e0b7870b23a51c360ad92068e1701a409f80f9223e03c4903815b006e1bfe06881b10df30214376d3910d9e1b443f687ef0e161bd40c086e78a420462372c7d30e7d111e05081890dca111c373807720d645fc37f816b222901de0f08087053a0cdc37c825d0e661f74369816b00c6052482380d100ee0fe489a46e7853a42248c1919d01a206c419b83790dce05ac88e444780d21bb4223906b22fe1bfc97591148e07070c380c15d23311bfe1bc81ab0df703440ab8f4927211be614e81e101ea0d8a223c1e100d2111c09f46ed853a01a48449183233a03440d8833706f21b9c975911c8dd705748f446e782ae15340e146e583121b940b786e68dd303449c846e780d204fc00c81e101be021c14e808b08824d2a372c0a1031242248c1816f00d204fc07c911d006e03c4371c3370362034402f808702fe1c3c3ee86d300de18560ad91e8888f03c430a40a18142463c22391d68c7f0214078817e888f47cc15382b9810a0784223427d8d6a04fa050c18904fa18fc050806902e24bac15c46058892480215cc06902e23f140cf869306860d1c19986830289028614e806902da051409f810301f2028415c90ee8723496c90242b9819603947e282452372077413882b906ee1b8c1a382f88143066405081dd078d0286034816d027e006407c8103004a051414e80e51f8a09148dc82f90dc60ddc1c8869b0142481406c93490571028688f80e50502481c8ff80a10b2612bc2f185e91c550ae603182b90c0a1d12371c1d906661aa4341c6710d051b7603186050e651b0612c87310fde1d0c31546b581e20d8a328c24521c9193e043833704ba1cdc3d586e106c6000404a462b853a18aa31fc5f103c20a741b180f100d205c409f462b81aa0de415c4615853a0d8a2fac26d04d643922f8c29d08b7091422d918086c7021c0d8833706c509f614e91d3230606c419b827d233a14061bc80d5066e0a74280455f8abe47aa2a6c0870e361c5c3e387ef0e6a1c34a2f4501810e09148da81df04d6274c12e427d810e01a40b6813f004a006407880f9223a0b6c87480cb04da00f413e42db81ca021c0bf87110f8e1cd49a4825a8313062416d91d909a3483423891f8891b09ac12291c488e30a6c12291c508b709ac9c242db85b6463c8eb91f322ba10ee04281b1066e03dc15381e106c70d8c12e42db853a089c21d82db230e455c8778085036203dc17f80b7816e0f1e12291b8816f032c03181dd007e089439587ab0dda1b0438180b7002604dc1e3920085b70a7404381e105b644fc223c33704ba110639987dd0e4e4dea16dc2ff03c2021c031829d05b6436c13688a885b70bfc0f0808700c60a7419b82da88770a748e99183229e43a404381b1066e03dc136842f84b60d8e39b87ab0e2605fa113c363044e461c8ab842f087646840a99206887f481c25f92008877065488f814f240d10be17f83c30e021f1c394829d0827018c1228a2f2371089e14e8227227e0bfc0f0808700c64aec39387dd0e6609641358409848a4602113c1e1010e0a7419b825d0e661f7439381e100c60a7411343c38362018c17f8d3c86c7460c8a780f70362474c19b8087053a05fc38887c70e6a09740ef8279848a46d20c4c18904f24764906919123f242948b083c306c61024893804f035e03440f080850536018c0ca91a7085201dc20980e307ee489a214c1af01a21b4c3ee8719082b147c0e2441381a201dc1e9841104b21cc43f786e70e2e1d0c05b81c5057610e42aa84630c1e1234913441181164d22204c0d103c20a6c03193910d9e1fb4391822686c7034414d8363234e054407b81af010a018c0c0870f0e1a1f743f786d30dfe1b9c03b9417016e0f14910436386c60f0e0aa922886c703dc0d780d1010a065489393910d9e1fb4385818084f3062413c91d723a642248c1914f010e0cdc0d880f702fe034402f8337010e0a7438787110fba1f1c369873504ba000c1b193bf23390d8e02f81951eae447213cc18900c60a9c13c82ff227e457482b9157010a06c4068833703c2097439987310e6e1f743f787ab0da61b9c38b8713016e10e40c184fd06c645d41e1914506f24ab2203c085032a05fc07a910e878703440ca910f22e6056c9c8436381a202dc224916a84f30a9c13c906b231e44fc06881b527d64b948bf814d058f065488a4279854e018c042836303620a9c8f9915721264fac06891a125ca05340ca911e83130b1c13c818923ae474c844918321d20a7404383a5866e034401a826d04fb2d6c12d418985fe062489f4279858e09f41638085036209e48eb91d32112453c874829d066e017c136825b0e661f7437f8d3d06cb05548f44279810a018c153827906c647ca13cc2a700c6021413c8363866e078416dc25d0e661f7439392ba84f30a9c0d8827922ad0b1e8ec920d232247e4852916121fa018c14d808503c203440d780f7006a09b412c87330e621f743f786bb0da61b9c0098073016e0f0c910427da306463c86d918700c60a9c041826d115509e684980d104c74b9412bc155240d08b62a785510936146a0edcc390e21062604282a705fe457482b9157219e034419b81e1006a09b45ad825c827b516402540998fda1c2a025c09900964ae4115813d1db63fc47ee8f51047e0914a2980611f6a3e8c17f81dd044a)) (q (ReplayFast.packedGroup 6 0x78414d80a9009601dc17d816d21b609b412c8733276e10620b6c1e1053605b412e8259066e09b487e40a984b6012c03b82fb01520b6a204c1510de902a6054825b009601dc204918723f2424c0d8848d23421c3c17d91f906f20a6c2f88225000609f22f8d1f906f203443948713038512360ca911f0e1a00dc07a86ff23f111c637484638d9e1b4404c92dd0dce0602204c25b053602a4031804b00ee0bec04381e1081211c48529191234e03440d380b30832449c3928729258e4e0438986d70f360964027813f01a210449f881c501c6118c913447183c20a6c17d84190e4a1ca49c0871304ba0cdc835917f01a20de40d587028813078414d82fb01be102420c872527020964134826b26324712204c2fb01be078414d84190e4a4e0412e8259066e09a41359319230102a612d804b00ee0bec16d80a904b6012c03b82fb081246848fc9187010a03540d383790536018c12291b903ba089439492c70e261e6c21c860524124aac1164409881217c48c8441381ea0d8a204c1e105361064392938104ba096419b848c8153096c025807705f602a416dd20d231e47cc15ec2a3066e0784113c25d02db1ccc9db82248153011c06e825b00c6012c03b82fb05360b6c8c391f9010a06c4113816d00fe02a415e837703b2104c96392ff0f361d0430292090ace481430b8411057502a61e9829b01520364902828123fe48041cb8391a7760dae9ae83ca857b065488f80f50362021414d806308261c9496392ff25fa1e6c3a081810c0a0af427e92090c2e0e4216dc25b0536012c03b82fb03c21064392938104ba09641358471066e102212dd18323b2474c8eb833705460b6c874826d0196096c9ba86e106d6422401a809486d743a406591d304da460c12291b503be193a16dd18323b206c48e982a3066e475c025807705f60b6c84486e3233a0de41b5876927020974006876c8dc71b8c0ca911c8dc700dc8c180f50dc5140630a806e85b7022c8c191d90362474c151833723ae1404023919d032a447407a82da8d7306cc35c464f8546193a3ccc08326651e5e02481248f2b06bc62a46c380ca1b0a1b1c2a306c51e4e0438cd28f1b14ac4bd478b81124d52222c44526811e160d493ea8eff0a849c2407380be01ca037c05f00dd01d602f807480e3017c038417f810a05fa112c06304490276041809c84b3021c12c4181810a06020c2c08503090f3603283cc879701941e54095810602521e8c06507a10f3e03283ce8453018c114413780c204da099c061026504d603081348263018409844178112105a04bc083012d026e041809a84bb021c12e441b8112106a12dc08704b51a0e32d86828efb1f943ec475b8fca1d6a39dc7f10e7512663ee84988d771f7435d47218fba1c8237bc7dd0ded1dee3f694088d671fb4359476f8efa1dea3b3c77d0ecd1d563be87548e131df438440db8f5e036a3aec7af0f391cfe3e987c48e6f1f4c3db46bf8fea1afa2bec76f0af91cc63b787ca8e5f1dbc3df472b8ede1eb2393c76f0f2d1c8e3d587c88e3f1eac3de471b8f8e1e9a389c7c70e351ade3f786b68e171fbc3bf46f18fde1c7a31dc7db0c751afe3ea863a8afb1ec42be44998f32126206dc6f101b5004e35f80128d771aec00946b78d6e004a359c6b3002509f6067805f04f91be619b81b105460daa20cc06308311bd607b80612601109604884248b3b19742ce42f98cbe0be2213c091084d10ae048842a8baf1a142eb423380d608ca133c08f04cd098604782608ddb023c9274265811e099228bc6870a2d176e34285da8a331a1c28c451b8d0e146a28ac6870a2905160348144828f01a40a3407f80ce01fa0a1c0690285050603481408b3719742cd45a38cba168a2cfc65d0b3d168632e85a08bb31a142ec45dd8d0a17722eac6850ba91476343851c827b101409e46d382d64ac2360c66f25311ad61158ee28c7f08ac76d44d184563b5a223c22b1da10626309861723da4f348f340a180ce4c1a03bc18900ee476490680a1234e464426890a501661c8c893413f82ba48a2059c0d5034e03d40ab803727221b4436987ef0fba1bd438c81190a4a0712050c16f0e2a449c8c884d1214a00dc90680d101ea47e40f080850536018c7f78069027e05140158019020a040c28d80a1016606cc91584c7245219640ad93910d9e1b443f687ef0e5e4e1c37a8259150a045c134826b0b020b9c11091c481430284217c15b2451028601b80d101ea1be203bc18900d202842238077231e475c8f9808503620a9c19b81e104ba1cdc3d587130c7e1c2c892816b027d0e96034872680ef0a7421780772306436c8c3917f010609b40f086c080ef06c41d2806300ee424c87791a101a200d41bc870f04fb3d240374077853a01a40f0807704f90e96042829d23a642241d290e8885f10bc8c391d321261c5488f870d01a206c4042803701ea1bb2217c715053a021c2179115230641ac86d803703c203441368bf0885f1c5414e806903620cdc21786b50e4f05bc09f46b5853a078435a442f810e43a488e826d01ea10ba38ac06902ce4baa223c189088e463c8eb91f3010a06c419b82a703c2097439b87ab0e261c2c892816b0e161c54892470b810a232a37dc06902de09f2223c0a10312111c8c391d3212606c438591a106f21bec88f872382d61c5607c871180d2) (q (ReplayFast.packedGroup 6 0x480425784c114c5116e45587d90532116a455c0a92305036606c8501a3ae037402387b723e5036628091d301b24812454c77b25e1036606c804701ba09148dc86170822077414d885985761d143fad3b7085914063ec9183232e078406c82452302185c28047d980da02823d4c4af02310aae51b82b5153d028613c80a900ee0aac05080dd0da6415c1ba87ad0dc5028603b80a904f20aac36980a120ae1ea43d6c153217d1d0e3d687428f5301dc05482790556028402780d503c20a6437187a88f5b10f485a40a1809e022c0d381e100c6028406a8299010e1d0e3cd93750fb1140613587b085570aac0a4850101ba1d0a280c2ab029203540f082990a021b8c3d5907f00a21ea60c487d88e9304cc9be81808a03022c0f08299008e1f6406a81a700c60a64043850085570aac06e90470f521d0e1ba86e385f60c443a19056882b1d249de87d28557078414c82ab082a096413587ad048a1b8a3d6d0470f53056485f46e3a23605648e842ab83c2018c14c80870dc60964134826b0f521eb414082452392446c8e891cb008612bc07a839702320aac00947a984d206ec969907f00a21e760cf86990d260d0c1a3858d146e0ad43ce458d8bb616042c682208dc7078414c8733276e089417d80d50313069c39a87130312070a299c4110f6109e605481e1053209e406885330dc61ea487047d383c21f4a371c53304f202a403b86e303c21fb43fa86d3219e20f60aa91048feb07843f683870da6433c3f8d3030e851fbe1fc91048dc701dc2998279015207843f690c90dc60bec20c92c70dae1ba40a68311219d1fb606882990f53021c136803517e114ce3d4807704f214cc3ed91170da61f968a287dd82aa46ba3edc15b235d14ce3d48279015201dc3ed84632336014406880630532021c3699145235e1f74134931701c646b407b81af07ea4fc4367931301321dec0998181087214ca3eec1e104b21ccc9d593f107ca46a2299c533096a13f42a991b083b705fc0ed825c8fb71ea413c80a905321f2c88b47a984f202a403b87a9070e06543e287d58faa05340ad91728fab443c3dfc15522691ea63df87d500a2037c0f08299070e1ea439293810fb3104412c47a983c20a643d447d582e617d2231c0d1053209ac23147bf83c20a641c381950bea1efc36787d3a5fe1ea23e8c65f0cb60cca3dfc0df032a034411586e927e23cc43df913307ea44d22fac2990bea09ac88d87cb8dd21f2636792ff26f517d606881e10532118c12c911b0e664eac3744279815209e42fa8291848a0a423e3c55503b11f16188836e8dbb1b7412c47bf83320a2c2b481d88f7b178c14745f5a07209b43bf42918bea1dfa146c2910d320a323dbd3170f5f09a43bf4279815209e43d790748f630a6499882588f5f09148cd87ab83c20a64135841504b109e6054807704f2037c3d5826904d61eb698c907e8f570e1c0f0829904b21ccc9db87a9a606089220ac1e105321b7213cc41504f11e9e06f93168f3b18bc54f474388324b9c37a4415808e037c20842798efe02a20c4c37706d902a60c4919d01aa01dc0549089082a43a41368035012a1b7c9d5827900de44740a886d3229d105613c911d0da6453c0a8804f01aa1054134842927e211949c491e688cb0fd48f4442981ee05440d386cf013210a40c0441582a2017c06a81a70532021c20a800304b21ccc9c093ab0e864a3c9f882bb08720f4c232860f23ce1c860718488882b069c06a815101ee01bc36786d501321c4c20a818087130e241b7446383be00e412c944d00dd09e606a81a702ae03d401b846300dd02a60c4919d01aa0a6403b80a921d209b43b68278815346740548149034e05c40ba914f223a47a407b827901aa0a6413581df0082096439987350dee4cb4389811927de04ca054c0d5034e02a488e80dd01160a6404382450da646d48a7826b03be018412c8501a702028494740a981aa0a6412291b504d6077c02082590e664e04390874304060aec2c980a8831301dc0c485008f330bec188914f029a1bd2280d0e9019609b43cc91b50f3a447401e80950dbe4eac1228501211102a630b80a88f3b43a43cc91b50da609148a79089006a032c13680950dbe4eac1b2806e8f33032c13682990edb00fc0ef876984b24dd437080948e071dbc1be41898dc6062403b439f873e0e7432c46ff83661dea145c05105164c5a0c4c2fb062206548a7911d03124224068814d006e1b9e03792e30de91b8e95f8076891b1d3c3a543c7832a185488e425b8e421cca0c4c06701be022c14c8177048a46d413581df0082062412c873327021c843a182030576164c06c80a9a3be0a048f34077809601dc12d80a9231e47cc90681e1054605b619b80b785f6089a054c0a904b602dc0b691f921de46841bc918703620f1c84980350e1e09f21e3d0ef23420de41e3829b05b7032c01f82710f3102de025807704b605b48c380a921de02dc8fc82fb091a0b6c849464f81da121a16dc03501960b6c96386d700e618161fc920685b705bc0d8829b05f6089400681dd23720b6c88f80f905ee17c602a812485b700d406585f10d9e1b4404c938d05b517c6386806e891b0f1c065829b007e077413882250e4a098e9c68094816f47e48ab82fb010a06c407b80b72126032c14d826285b7025c2918180816f0a6c05b416d84b6) (ReplayFast.packedGroup 6 0x6c40d391a68067460c1559089006643a404a919d034e031c01a8188812b00ec8c191d30556422401990e9050e031c01a80eb071610a420480b1016a0a948f6806f0d9e1b4436c8099271a1c9c04a8269049a0b440bf860f0c3e03dc8f3914f08ca059c3e38474881300ec8e982ab00661024874443d8c46188434d4429a30642240638035223a03d420480b1085201ba204c409211110a636786d101324e340bf824d01291026063828b816610f2143c2ab211200cc87480c723a6460c21f91d884fb03ac24384890c4215a2019c03b01c2022c15590892306474c214919d019e10fc8ec827d006600e414391b484fb033c0d3805f010a09f403783770d9e1b549d593130e260714145914f26061022145c069018610e49b382a523da0a2c931855f23cd10fe20886cf00de0004001836288230cdc1518099275e1044006825c850f0a1c98b44298556422401d8195223a00dc21486cf00ea47841f291e8887b09048da4429a30603d41c791d32626026420891d90f320db2208c337036205fa1fac3490bce0a5212dc1df04b2096c10143b18c1618241d2c5870bb50c462ff80c28557091c01d42918e621cb2145c069279909e617d84188387116430541058536184c2fd40a98b02176a03bd35d079d01462c385ae807701dc01d80510152475a059c26f0ed902a68f990f701524274063803501664494369915d07ea055490c40b38166056c90c40b3806a031c1fa40a9a3e643dc12291bf04de1dfa028c03b00ee02a40828051230e078414d90db04da1b72028c051016643bc0e1815702a2447c3699156838700d40d380d5031301bc36886d5271a1c4c0a2c0970a4e071206cc2d7067102ce14d81e1016600d40a240b38166432436991050536035486781510761014606a805121de03648494051834e035414d81e100a2070c000828b031209e2145c1c302a642fc00081e1034e035414d8189831209b412c873526ea4c3437081810a46026a028c05103860a4413cd03920ae00f4369904680a3078414d829101aa40e4136805104b1070e0f0829b028a40e40c4c7ab0ca1051606a826d0ed10416054829b007604148c390db03c209b406581450fda41aa0a2c2450eda4602082c0a9007601dc13c90ef23420624849810504ae455c36981178e1a447a082c189212600d41c380cb1f8e3f1403786d10dae4e3496e871f0386455c188816f0da60e940a2911f0056006407881050206045c04a82e704d209c419991b90cfa19c411086590b1e165c2c091ff05560fc430785c2838700d41c380a08313032c06cc29b048a46e40ee8271007e02543fa86de8153460c05491d2807701dc06c803b23ae463c8f9909d0312468c14581c30822485a20ac2eb0e9a1dcc1bd44118516033c1fa80e300661eda1fac2a10f9201ba145c15702a24494369915c8387033c0d3808503861b3c1fb93f083870a84031877b087a484a0c4d1f3258206548ae9125029a00dc15081890f9201d20c4c3f9243100ee06c80770076474c8c390930312447c3699157035e03dc0ca91a102a21b4c8ab80d103861b3c989843f0265070e30293f08313461c07a8037031246840d3815708e1062601b918701a20e1c9609157029a028698186e680a31ccc0c4932d05f61bd201dc03b01c622ac06c807708b601448358501222a013c369913f02a206a40e140518076116c455807701420144369819b009e069c07181c38822035407181e100c60a6404382590f621ccc9c0860f27564a3c9f8843907a61222028c70b0bea014407187b68077070c06f88ab01b201dc145803b20d6465c28091150da644fc0a883f48077070c06f828b1156036431f8077007602821d8c3f90f924fc21c4c7d30d9d00ee1d886d30076066e0ae815122e500ee1d883f50da61dfc1348463009e031480b91cf22e20bdc3c282fb033610a403793f1071200ec1e9869b246a1664110802f07750ec61d8870b07eb031414c83f70c2e4fc436784150dad0a2e13c917e8387070c0a488ab01b201dc14580d50a6641ac8cb8501222a1b4c89f919903520fd42b193f10daa1c4c0e245338386052445580a10f6e013c02885f4876302cc899428b829222ac0f0829901b201dc1a5827920d645fc231817302de445489f80370dd203cc1d841c39156036431f807708b60a2c8358501222a1b4c89f81510352118c8c0819b0385140614c81570f950a2e22d88ab01b218fc03b80a1051600640278051278617d40ab8151221d0a2e28086d301aa0784145815122e2185c299428b8da6069c06a84630336070c8e7914d07ee10a49f841c381aa0bdc0e193f107ee0fe491f41c381aa078414c86cf0daa4bfc389822503860bec1bb833307120a2c32d869a8a0306ec280870b82ae1bce0ae91348a031dfc134879d0be9116e45581e10532036403b834b04f241ac8bf8387032a44543e28037227e053407984630dd20ec636786d1275e4b7412e939f022d036628080d9008e0374033808b00ee116c8e9918705361f648d081a701aa0ec40a4817502e2447c903915701ea16fc9ac92088b7f157425e81c5187a04ca1e6c13326261bca1d8c07f050209141e991ff2372481c90080450b2607741cb842d0e4a1cb4385929d0e5e0ec41e684d90b7d1f6606e838702ee07640ca82810ace1f14903911f23fe48242659157029e)))) (q (q (ReplayFast.packedGroup 6 0x1f6c88b40958142436c0ca80952229028615081e10142065441e90cf0da61c540b690fc81431f5415092c1016e029202ac03b016a01540198075000200ec05082a103c205241239075037e029c82b86d301f2429419b825d0e6a1dac22d86f8814f091c3d640a183c2091c053405580ea0a840f0803b016a028402a87150da6091c17d80d32149015601d8075014202c402a40a180ea00ec1c782ab20ae0dc407b81e106c6429202ac1e1045100ce000805500660284380917e8143000403a805500660282059c03900e5028606280a10da602ca062c0a1029202cc07c871105f60af406240d3866e089a062c13f234d02ce0cd87e4814302840ab87da81431bcc88b403380aa01d41508001007600cc04a9115032a090486d80b3230102560ad9198806700ec000807500aa00cc97982a1032a028415081e1066e0d8c12e80f70e664edc22090cf016609048a64033812a00cc05887d480670e3c0f0806301d605240ec8567018a449c89b912f0362112401940c581ea056c1b19228812b0e3c04a82a12582034c8b8910f006e1f4c36783f700e5025615081e1018a0254050c24101410256120809481a705343df40c581d6029415081e100c60cdc0d8803304ba10e43998735276e4c34062808b018601a420340c585fe1062052c42f224d015603a81e1000200ec05282ab20d641d4053906b00aa429436987ad20ad015602a82a1034e078403180330876415c0b38069087203bc04580c280ab42f4150805501c2059a02ac2a100aa069c0b382a103c2018c043874280ab013c02a9039016641fa053d075208e052c0c481da814b00ec03a82a1014a0aac0ca8166814b00ec0008075016a0784123904703b602c482b814f217d028687e80b3238902561b1841101ea02cc864407580020aac84480750dd6467203ac2ab2112000403a80c7078e43a203ac03b00020aac8448615223a0654874809523b21b4c03a409585460a2a03ac365229d00ce04382a3066e035a000c03b0066000405380950556424c06780c7234243bc0ca8075048246e203ad11f006e077490083e700ea4b8421640958002029405380c5006600ec05080cf01a6031c04a917f232e436c163803702620e2c3e991950d9e01d41f29198826346441158131227e3dac1c7816f03b20664209413185fe03cc20c92e70261025600080a1018e033c05380330076051487082b9061a43f43698095219d0c360f0833704ba1ccc99693b70786110486742b9a19203d415c90fd071600dc3e986cf0fde01d215cc1e106c5051600080a1019e029c019803b028a0ae40ca8241233600e418942b9828a000405080cf0066078405381950571051600080a1006600ec0a280cf014e0c3488b803706270e1418983e723510c4e1c48074861b029c1c587d30d9e4b041208429006e01d41e9838b045602547a7916b07b60db48b38313061a11960298463873e0ee2214d11b007244bc03a83e52269051600080a1019e00cc0f080a7028a0ae621491a6828b000405080330076031405380d3028a08ac1c782b902de06640ec80b71fde104e2b482890c420b4205bc1e1066e02dc37d42b9814e034c0a2841301ea00dc15c838f03c2028c031846300a648741f880750d9e1acc1cb922088c73fbc11580c508c6066434d86230f5e0b42209d12708de443a0a2c1e1244e104c89940a1807602d4019803b028a0282231c289262d0d7e932856a81430d7c0198001014e00ec12381e1214a0cdc12e8733276e028407c816b08c3106422dc2fb0e21110620c82fb0e290d7e01981e1007608a612381dba14a104c82340a183c2429482b83370786237412e4001807600040ed8229230e0d7c88f86d322ae0e1412091b9007202821afc385230e02c48ab8037014108a6000803303b600ec8fc822921de00d403782a70d9e4bfc12091b903ba10b2114d1f9230e038404582a7036251948ab8069010a018c12091b927da1b3c983877a80ef01dc11441db800200ec1239092800300cc01d800103b60d7c36792ff08320bec551443f809e4c5a1afd3ed27e209041f391ca850f159c0ec41db8002076c01d803306be436c15081e1050e0964137844086bf464421f81ab22fe0d7c367806f006e0b1a1afc2a103c24bfc9d7841906be097221fd191087e45fc15081e108b61b3c36a92ff275e1c4c20c941104b9116e9f684418482460221fc38f23220a840f09465227e05bc0ca9115006e01bc36792ff275e106412e834d06c228f2214c337050e0972208c4132235102631d86cb060d0a1e150844083b700ec0198001087e076c15087c927d909e63ab837a83b709048e24001806600ec00080b5028b091c0a241898162415a0b3d0390166090483f4145870a1b8c1b640e78b02166a058c3850f8902561c587f0800300cc15081e1010e018c01d80b101ce038407580ef20d6429483a9039012a42f419b854d03b6097420881c500024e0436d928f08c2025a058c03b016202d6123906a816300cc15081e1007602d40588095048e429483a833706c610442a680010db60512058c2a103c2091c8528337082611bc12e904720ae1ccc0588714816b00cc15081e1010e018c05a80950556429481c833708de022c12e9057270201a4983928e816b00cc0f082ab214a40e41b180f5032a411a058d3b704f1026603480c2812b) (ReplayFast.packedGroup 6 0xf4c1f383f912f648e22d8c74d05dd16b62d886470b5925e61e9897a900b0fdc402496382a24442455c6751155226e331869e900b0c74402882189ea13a44b7480587be019c85c471f804600542f283ba8a673ff420b43e186a64a8a197c1af0a65029600f92a68007004400180a4863b0cbc18e871f1306019c86283e124751c7e18e845d0dae0cc419780bb00d2019c00f8015101e0cb419481d9119a451c83b814d024a4462197c31d08ba0cc419786d780ce100220ac2d508290c764c1831c865f0cbc410880f09d220622e0c06b00d2019c845915102a2467a197c32f09e213b448b432f92a613dc488431d865a01ac2e091ef00d245ec18e832f01760cc40ec91b302a20c8440282ff06e648ba2e0c31d00d2226c8bc832d06620cbc034916f07ca02ec0ec9149019e057433e80c101764fc436b871f0916183c2e0489b865a0c7425f832f02aa0cc4190806b23ca201417f837324490e1e94c848a865f01a403390c520ba12fc85d431d80d2132c0338979132e267c862831d11f20cbc40e832306e6258c44d432f8176019c0a481c103b241e218ec06900ce4174197831d103a226c0a98963070e41e24cfc32d133d01562d780550b61267e03484cb132225e447c899f139a2074191837311360d648b249cd817601a40a481c103b245224cfc069099623e44bc80bb0662076440e81c102aa46ca4cbc06909962644035806723de42348a98155103a0cbc19188f906e6226c1ac91dc9307030403485510a9e19c424d84ce92f7030405d848692c701a4033905d05fe42a249cc52512c124ce1ac929311ff0dec46fc76f0ff923763a682ec919b245c40781c111d9232e2928818915701ac41ec57f0b5d1b0e361842c8feb041c07e819e8fe307743f7c2a90859011e02380dd00fd1fb62c385dc8fcb180c2c385a88fbb02f430647db87361092287c50f254d06162858184826f06bc07b81368c5b01840db879a8c5318a4348862c8e9306bc07b814b0e911f6664f87d58a5232423e9c56b08de49322e8c4570ba20e8c21347cb8f92148c2908db68f93385c2948dd28f8f14a46e247c582f6101428c47bf82f60cea3dcc0690282009406147b789ce04b48689177086645ca21fc699034210fc0cf47b18afe166a1c4c59d0b3601641c447af8cf213223d6c3b3076a00c23c0c0190f011ea61ac837c874b024404783a486cb0d943dc479d8116023c2f4821b05291e66045808f057e1dee107828c8ed702fc048808f0c8e19bc3b5476d8122023428c46f38a521bca0e6c08b011a07323b5c5db0bba177c30547698bda1a823a1c5fd0c4d1ce6279873582264a7a399c7370ea11c9e109828c8e2b022c04681a28deb0d0c045808d0de91c3e33a84ce8e1b149c435470b84de09ac87a47018fc21d347cb46fba1c609b48de46f981220dd402546f583aa0682379c9330a4a249a375c66d25051ba6128840f23f2455c17f91d28dcf0d0c0458025002e02341958325024a068a2e7c57704a2103c2e746e38bce0a4a370c73f0ec91b761b08908814f110c05346d38cce1b4a36dd27b0ff1194632883068da70c1c34086518d961faa310c091011a185624d851a8b3300942cc8710839b0d0c0e681a08c0b199c16c82ed091a0c1a2fac08b011a073c0d045c38cce0b641a6928c8b33022c046816f02d606722b6c77d0ff1157e45c855f1115158e29788cc8abf0d6447541ef83de07c432c454d86924e22299c0f7087514060f3826088eb16e42da8d9888e31fcc3ef446f80d2132a230c5770b29117e2948dd482db05b4921430b8faa0c2c0a6815b22fa171c8ac430b8616055488585c722250c2e89085c722710c0e18186350615116e398873882ff06bc07b817e8883010c3d4426380de098c368443b80c24e5221cc1df04de3342217c67108531aa493f4419817a1822209c44b07950a26080814681c30a240709316882349e43ba440784a217bc8fe43c786c24a921e1c49b0a2d0f062f786a0876f177c34d438b8d4e1a6a00dc3b700360f021c4c39b07710e1693f86470b390d963aa82ea86c706ec2b7434184360be2189c6ad0596189a186c6af0ad50b1e075835e857b1aac34d42b98d5611f42b942ab85aa0d64183428b8ca616742cd8059073a0ee213ac52b2545095e0e7856c84531d8c93c8350844f17bc2e642258b0217520edc07d0805066e3f08680833316142c180308313059c2b8416d965a0df20b3c1d30185051615a8274827f24e42948962826316042ce411785ae0cfa06bc1e704c9034e0448087016903163f18680816f114424180c2816b15dc2e740b185b20d841a040a9816206bc05440b1816244f40db9192816306d40d881b9228102a60d981b122c9029e1cc83e7014b0f2c6bf8072814303b49ac40978b0e175204ac54b0936145202ac5870c1100ee24d85450a2900ce2f080a8800300ec000803323a6091c84980550e1e468202ac2472126025402a80c7032a43ba02ac095048e424c8c38fc71f8a065487780350142455c369871523f2065c17d82a7048246e40ee822500aa1c949638439271a1b5c04b807307a6117c13e92048143091c12b9092812b091c08b909280eb014c98b4055810a018c15381b1259100ce00080750066015406780c7012a45fc15081e1029202843ee91450da603e48d3833704ba1ccc9db84608143)) (q (ReplayFast.packedGroup 6 0x13ac2778d8897e3194c32384c897d34a2c3504bc38afe2f0a5ecc67109912f0e33785a896b717bc71a4b4589be13d46b045b18b621f82595c49f0cb10e2e32d838a95b71aac2b84117822e4a247cb447188e21a02517ca2f24851fee39f87fb0d412b463b09240959f00f44324aa389d213ac6c94a8784261672488c03d12212a1603e817883d707ac1334a3789d213ac26a8d7a943f137c5314a0d86c24f7c4eacc530d41273627484eb16ed0f1e33583c68b7f06b42df46fb8e161bea4d6c0cf1f71010e031804285eb0f9c17a4185836606124bdc1cf0add25e635592ca8f270a8c3c9478d824e1e323c5c4430f151116032844490f70d649494645810a02247b680871ec24954a17864d0c8a21ea112c5e104491e761a2879c925322ac46b48f9848e18a2455c085010e045a43dc5b3027d204e0fe8276900b14a4434478590d214a4437471f8caa16ba37ec5810bc21672361c0d10007000c36146cd8b6a330235ac6650cd23aaa31fc5b70b763a4213ec27d24dd143e2db85b51b35098e01a8262821304242874135a5ce04d230dc659073e13862c5803084cb07ac1324263818e098a257c4550a22153a237c3490d562b3a21ec08501ee06bc97a405d89b613842738e24807b017401e8069087a0f941ed89d522d110f6034806707a6416c1eb89d320a50f56366869e879b1c94216438d8bfa16b21c1c1a901aa10ea18ec0bb06560b4202ec05d07ce00f202ec05d07c600f20cbc3311319017602e810b07a601a40338197063a05e44e9881921620ea4409431d80ce00f418e90c307aa2754858431d87a6030405d803d032e121c033856708de431426081cf1039065e033803d00ba0f4c05d8149029641dc4ea90b107aa430c18e81d90ace11bc86284c1032d0c760ea897a807b275401e41f78a06060201ec2f500790296120859c807b019c02e8383007a42e2021c08703c21ada01ec3d3007a008c00a8067095e07da01ec06700d241540a7810b063a00f481b804320d20634052404387a6019c0349055029e03cc0d781330dfa4b7408c8043071902960bc8818807b019c034905501e6029483481af079a00f218ec0691292132c2958545063a254c27a896e8707019c1e98383216e42e41f4838d93a642b201ec03d02310e0e02e806700d241541c1838d20e6052c085838d00ce01a485c817914190e36033806920aa159c85d84bd21710e0e033806920aa42e425e84dd09c60c744d642fb80d608ae33a85ae832f25241d4892882e714e4259413d84a24902037c6650d0101760b9813d07ce04f4035805d07f2478a02ec13d00d201741fc916c80bb01bc09e805d07f2485202ec05d027a25e4115852b07a60bec0aa8151226240348d58197071a15a217dc29b027a034402e81b712f214ac972946505f60fe411583d322624034911819707061a6c1c6c63f05e90e0e3578372827b25e402e8067070642e4034905b098201ac77086b50a5604f40cb846f07a60f6485889810c7e16b434d861b0d520e321c1c05d0a5604f40cb846f07a610f431f83e307a610f451b806900ce134482a869b097a1aa43558382887b019c1e2c3e307da42b20cbc693032e15ba09ec067078901be033806f027a0f1682283e3209104f603783e707f244c2037c05d00de05cc349852b07a6030405d81970ade121a037c17300ba01bc347813d07a6030405d843d09110e3602e852b08de01a403383e320b613041c1c9890b76263217ac3f107f248ca037c3d300de28dc55183e7201a0fbc7fd406f8a560f4c037856f12f605ce0b9827d87ce287a0b9c06724dd01be09e80c1017605cc1c781d904fa15aa02ec05d07ce01ba13dc1e1061d01be02e8a1f100a017417a83c504560f4c03580690ace1c7c8b691e323564034067815103520fc4919863f0d3601bc90a829b0f0a519417d922307060dca037c38d0482473401c806b23c602ec03786cf25fe09ec168861f0fe248f213dc27b24062156150937a8e3f0fe402e463f818202ec38f84888acb23d415a8968878b0f9c50f856505eb0fe491d405d80ce49bc40289cd0c7e0f4c0338023002a01741f183ed03ef0ee4856405d80ce42e45438067150a159405d83d3018212247708ad12076008c00a83bb150a159456d82f5069201ac033908b2172159c83b80c9010601a482d81a900ba23e430f85ad218e090442a887b0552112c84081f7061d01760358067211642e4064808300d2416c0d4802105360174136826121290176307805d10aa4ad445583c495b7019c77090b907a61a6c38f8a8695a300542a69389159f179c34d4ac386da428a551c0671dc23b541eb8ed291f3019c47c4a85818201a456148f9a1360f8c84f484f931223e415a884e946f008c00a865d077918fe03390bb07c6431209ec0c100ce008ca4e813d0c7d0f161e2884e900b28dc402831d135a019c4a984ef150a2754543c3d921612a161f38a37900a0c744d6806713aa254c27790b907e248ca517c7e10e9a4a1a50fc3f707f248e24e6c067139a41141e9913107de274c8954a0d89ae20624e6c3d3139a0f6c1f28023002a0ee489649cd80ce27341eb904313ab0f4c4e9c023002a0ee24e6c0672091260e0f281e30d7d20162aa880490431ab4928480593060c74402882107a6019c4bd90c2933f15fc2ce49978ca6191c2674983900a) (q (ReplayFast.packedGroup 6 0x28b27fac52b0ad53fce00a802300ce3fc61df83fe94f7380426c84f314f535ee2738a6e89cb340c2738a2a89af139426b84f109b635ea68cce41154a136c7314a3b9a32136c51d4b0189de13ec53149eb9602136427989ea96032c0427389e89c0338242738a6c95cb380427784d915c9380658084e315c535de70084ef09b235da700cd6b09c638226b9ce0109de13646b94e019c02138c6b14a4d851205e2272ce0d14e213946b744d7949a135c53f4fef96162c4426d89ec958f04b45634fed8e22133a732c6630cca39927f5c6630cce316a5dec5b517793fa60d28fe781c601d27f1c1cf0ae52f165e285b716ed3f7e2bb85c89fbb103c6e34fd99a52302e29085291815385e70b85231b6d3f561ac837a9f830ebc7e04b998a522e625c8cb7f17213f4e00b81250e293f463358fc986b23f227e6c1fd0cd63adc7c982d50eaa13fc31d4e1b8a5237ea6ebcdd71c353f262f782b51e393f16334866b18613f0e46f86a08e070d643818c709c3319bc2144daf817a154a22fc45f0a4236ba22fc45f1c313f061d68d5c9f7f049c1844fbd874e0ffa7ddc5271705303660f852918193ee62928527180d3ede2dc8b5c9ed319d432c84e18b12138230dc58b1ed112ae0fe84aa88e319d430d43358cc611c2062c335018a1fe27dac4df09d62c02230c4f91de90d961b284609f6719dc1188fb18b1216ba6ddc5250a4e36ea7d4cfa91c391cce2928f84896301f41ff419b8cce066a255c4b1095612b43994faf859a12043144fad89e6136453a4fab891a0bb27d4c5291bb13b261ac85ef1d91367e1768d9f09853e8e296871b0a7d23fe15a88fe9f3b07f45d04f9b85aa044c1764f9582f6067a7c9c87b25163aba7c8c5ef056a486a3fdc7fb1f1b15dc2e54f8ba5223e2620882ec82d705ac0b7819e9f0b149c6d84f83833e068402781249f03492c34044f789ee35ba7bec2170b3d087e091821f05f13dee3d38f7980a6068a7bac5ef18e13dce1da859e9ee3192428d4de39bc6389a7b7c2b3055e14b26efc5291bbd2dee292852716f52e065c98529170137866f085250a4e36e26f0ce250a5237827b6c455084d36ae2938daa9b6b149c6da4f6b8afe35fa7b4c22f0b5d3d9e11c83fe9ecb15fc2cf4f6385aa0c1a7b0c6770b5d3d7e2f2899e9b9717942d147a7833e1e9c0d14dad9b9636b27aecd4d0a4e35927adc2190b453d66492852712a53d467a88a369eaf13ac27784f314893d4e33586a09ea313b42788d8a9e9f389c27a8d709e9b30fc2748c029e93088c7a3c2d50cce0c125d9cf471a0d27364e68b77176613a45ce49cd9e92273427a8b6c9e932dc42778b929e8f13d466e4b45983e13bc5fd4a37951a29342748a70901f00f440744dd9e8e28dc5a284dc9e8f3d347a48f469e9b380c71284e31ac93d2626c84ef1ae93d1e6c584d71ca1137670684dd1add3d0e331866718a13d062c2820b0b41245e01e890b0a4e245a79fc4551e513cee30485a89e734c5c0d24f3589f2137c27a8a429e6702e40ec92d49e633cc427384fb1ae93cc652284e314e93cbe0e581a501ba05e206fc19f0346037c0ec4f2b856a0dea08cc11925be0712794c39b084d3c96331929e913717bc44d4f239876109a790c1d107253c7647f86a09d2b31c41ac88fe9b3f1d343d04d919b3e16d42dd8d909b3f3a542dc8d9e9e330ad40fe84149e2f1c442694f138fd6490a6e6c5270a3e3732788c35906693c3e16a929e9e17149c60c4d1d9e1633d42918d1c9e17147c2938cf287e70fcc1f683e324613c262c2820b0b391ec62f287b09e0b19d432c47338e661182780c22f0b1607ca77fc44f08ae18a277ec0d507913bde1ac8ef50ac2155c1be88df25253bd61ac9243196a1f7c2ad9247252530ee2f28c3a9d2317947484ef1980e148c60e442b8bca10aa777c52319dd3bb670a85231b65386e70d85231b753bae70985231b613ba61ac84149c2318a42d6823d080136be2918db89b5b36b4291851f1b5d36b66d685271c212e465c88ee78a462dea693c5211a4d3b8e29085291b993b7e6ea93769ba314842948dd096ff14845bf4dd78a4214a46eb442b987610aa0cdc2d50fae066a5bfc52916fd372e29085290a4a372a6f1c5291bc53b6e31e86410b513b5e23e86289da314a457e4ecf8a621a7a765c52917052e362948b8c8e671ccc1774ec991fe31c2763c67125313b0e24d87ae9d7f15fc6d0c6771b4134ae0fe8d299a52490a46dc2d511b61a023dac5251a5512c634087e10f6a1d3423084b105dd3af627792429d730ab43144eb783fa3abe16a82ea9d231a9c3124e77933e08d62d682350c5139d626c84eb1c9939ce0fe82ee9ce311f43124e6f88ae030a735c2c3051d392e156828e9bab113c2b54da1846216ba6cdc17b0785362622784269b0f11f46474d7f8cea16a2381c7030ff9351e109828e9a7b00f448b4d2985aa236a2d9c66f0b6534961a882ed05aa2f52691c6750b6516c62d8868099a716d42dc8b7499a316d42db8da099931d8c062c6630189062e0c5856e99770d340b64cb7807a247a476c03d11d932d61ac816c996700ac1334cb18cb61aa434d4cad893a00c2652d2530d01323e355856a990f0b0c14b4c718cd60d643504c6f846216b262ac675099130f694480d898770e8c1cd859a83e307c40f3859c987313ac2778d86986f) (ReplayFast.packedGroup 6 0x4c4355804d0c4e18bc23d80751d7e183203ac1310d561794026862f1fce49d403a911108560cca231c5a70cb110ae1a181d5034901d609886ab0bca01343178fe7090611ec31385ed1cc210ac93a828b0cba397c0e7868d00ea15bc29584630216015c87c83b9005e160c172859d0cb207d43308dd708e219d434f87f70e9a0bbc5bf8b9688e31a7c3fb874d05de117c5bf8ee71ae5118e0e789d3033a0d7e04680c280eb19742f281310d5601343178fe71cbe073c31385ed1cc210ac03a90f91bae15bc29583d508bd05f6295856e80eb179409886ab009a18bc7f3848308f6189c4e98e61039e06740bd865d0bca397c1a185ed0c1a121c4cf81f51bae117c94b8f810fc22cd41ac835321ce3f645e6404d93a604c493a82cb059a013403a8471063e1a3488882cd0d56179432e817d0482167432a864708c6005c1af4487833a023424344718d56179432e869b0c9a0e2480c404d859a01d409886ab24ea17940268219077200a40118471222205f41afc16708f60d7a0bec5730ade05f40ce44718d56073c2b980b70add01361668075059604c435592750bca19742ce864d0caa191c15e8463009a015c19981cf033a11c45264487818611ec2a38ada88e3073c0c79000826349d473085e5051604c475f8471217a1a4c24380bd0fba18a47f3864f098e17c40d092a7178e3d4433c813b099d121e2f281311d7e11c473090bd0d2619746678075098e0c7c24344c78bca3afc85e86930d121974667859d0caa191c2318057034a0c7c80e447182623afc1668e6100ea0904238448783b217c2238c2cd059649d42f2828b0cba167432686550c8e118c00b801500ae0c7c238861d0c1a17448858515222511c60619113200641142434131a4ea1794145865d0c46333c1b7858503ea08642cb820b11da0ee41c482e5005204c402586590cc219ec26384711ea22f1c6d6467b939a13a47a68b451f26123429581272119131e2f286230b0a165c1c48131217a1a4c145865d199e0dbc025927504160b9432c8dad178e19ec263866103ea09141998bb31e5e042c6f085b116f62ec25d9d01f1765161632e85e5133e167432686550c8e1614231804d04660922667c3430d5a408c31781d101c6333a311c2411cc20b342f2828b0cba267c2ce864d0caa191c231804d0c46174430e910b0a2a36b2311cdad090e188c5d9c27d159f3d7429285291aa5121e88586250a2a113c24348ed959e23b465b803d1246223c69e83591f260b54694855d0d892d165a28bb2841b1614106859c8be306940d080fb0be14076801864f2039444e8019000a223015c092510f8c4241e4018510ba03e189422c860ca12b42546a54e5f8d56073c66746b58d6a397a864c347034a068408e90c897d30d4c5f48f96a1f3015c0c983b9073a146a0c7c54521e2063c2b750f18a8a0f0a777c5211ddd439e5a7852916994396135837aa1a317f42eb50cf84d60362595c675165543260468030a18f1bb42d6413183ce04c2822c6930349047e2f2859c80b7047c02d4d279a4e344277fc7dd0c51378e37d91f121d609c48db4dbb9b76378a61dc091208910ae2158c3b1eda2f1e2f2828b0a2a3bfc791426d84da47d487c826f238109b6136826b04e243c2136d0e704da46ea55bc35906a62ada5a4c35306752cd63b0874d16924f7c7cb8b3496932d246948bc6a18b14942938cee9ff3061c7fc4ccf999e1a6a730ce61026142f681187dd0c4d412602c859a9fbb04043884e618bca16041c481e69c9339247ee8e60999f333c0d05045873600c263dd04518f613bc64c504589d64112098c5e50261258e85e911912c6412285fc0f3026542f65fd905b02ae451a5fdc14b029a41da212d49d00950e861d08424968b2d1427a8bfa8d8b1b1417550b7a526313a856c6530a3514263b087d70a120cea817d02f1665427e33582aa865f1304197509599b20d3462e508d89961372816c35306f9079e2c085e50bb6079c816508b88460892840c3d9217141e6251818720ea3db428d50758a2a145c213818724cd1236757848d05552fee5fc8bfb09d6300a811c62f2046189a328c6630ca24a5a823c2511ff9403e33b82e10cb138968078e249e6b0d4c5e44f319e6a3cc2822c4f518f1410e90791c704d647ea81dcd1106a63282817ceb104a23362816c2610bb540a62ce86550b06161417c9027823a00c2812cae709d62b8a171c2dd05be00c2170c2e105c5408e229848685c70b8c018501f88a2121a80ec60d0c5129165228a4109f23592522c4f309d629127c0c6631f013d462a8845908a218a21eac66307a93896639836117e528de295851489ef3d4451b84f71c4940661b8804aa02f34042938d3094770d4c3518c53067913962728a3a9e9f19e424f82e30cb1068e95381a29e9b406480b8f4e99d70d4c4ea833c979f0d4c1ac8bce97673d3461444e9976633ac68884e91a5d2ece5d984ef09d6338a80ccda91c8a13a4745501789de13ac6c6500b98e2402c350501586a60ce2809cc6306c22f92807c35920170d4c5ee50078eb61fe207ec0fd01fe19627e2c6631f89400e05e81d88397072c0615001a54e06727fecf9706a630f2543c5810bc62a1a6bbc103099d119e2338d769ff3128c28b4d77875213a491b4a3b9476344253dca7b1aee3fde0e782b889cb139426c84e509e6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4060808140908b03940ec46c98fe21cb439785bc8a9704a43d144978bc234f21e6c06100c60c22021c04307990ed608988dc8703151c6ea851485570aac11acafd07022bec2da8af515ee15fc1da859f03ea08d455d831f108908d61558afd07022bec2da8af515ee0ed42bf859f03ea212c11a8d2915590ed61558afd07022bec2da8af515ee15fc2dd8ae11096152c5778665046a2ab41d383b515da125c55d86c913ce01f42928af3039e0b54694929f03ea042c2ce8699149a1e9a24bc2ab15fa0e0457d85b515ea3afc57b438190960aac57e854b15de199411a8aad07022b842dc8af5108e2bda1c0c2ab15fa152c5778fab13ce125c56b92450fd61dbc2308af310920ab41c081bb057121262308af308fa125c1558afd15ae212c31485ed15fe3e041a98acc908b0aac57e854b15de279c11a8aad1096199451b85b0892f08d455682ab15fa3d9c425854b15de125c57a85e50b4607d403787e10e9a3e2224bcfab13ce125c18d8aba892f08d45568faf03fe07e42c8854b15de04b411a8aad05aa0aac57e884b0cca212442292450da61f7c3a78309054e10b4392819b092a125c35b4faf846a2ab442582ab1a522bf27d5cfab06562b5a7d5c84b0a962bbc1558afd1ece01f42018af300de0c7c55d87df248e3c4457f4f899f2e2b327b3c2ab15fa2bb41d3884b0a962bbc11a8aad0d92279c2928ff715e51b26249811309661b2403748db8926066c2c88d289097152c57782ab1fde2bf22a5c54b0cea2bda2a5c2ab15fa152c570884b09de2bb2425c54b046a2ab41558afd15c216ec57d85b915ea2bdc57f8663108f3d7c0fa88db1d7e2aea2a5c2ab15fa152c57d8af70b6a2bd42bf85af108e3d9c2cf48479f121a2c1558afd0a962bec57b85b515ea15fc30d865d108e212c3d6849f1aed3e261558afd0a962bec57b85b515ea15fc7aec5af046e16726bbcd770cb1152e2a58af695f311f44bc82470801152e423884b0a9618040618af1890201ec200454b95f2194c2648faf108e212c06185490a963d745784af99f122bd41558afd046a2ab42d485af0bda17f4111823115fe2be455d86630aee0b545768fd907aa1a040cd852b0fbe1244269874f1f7d3e261558afd046a2ab42bf8f5f0b5e07d41188aed15763f6469442ab85562bbc2178af3046a2ab41988321065a279c55d8ad705aa2bfc1ac8f8b146f044c57642ab846a2ab457683310642279c55d81130cda2bfc16a8331065a279c56b812d1f560aaa11ac23506522bf2230c52515d908d657b831915763e2457a85b50b722bec5708a37064a2b5c57f9001046a0c9c4f340c589be031211ac46115e611f411a50018bda2bfc1ac8f811fb22bb251bca37064a2b5a51bcabb146e19d457790010ff21f8c9218fef89b22bb251bcabb0cce28dc5768fd924861f7c923874f1fde16ac111895315993fbe2f68c7115fd28de55d8aed0aea194c51b8fd924861f843f487071fde2bbc26783ff07fa049c036807d08fa279c57981c102c53fbe33384930fae0b645664a379fde19545768fd9146d3fbe7f78aeca00319d45778aff1e2221ec579852b1b0d3fbe3338fd924861f7c3a78a370c962b344a982230b5d28de51b8057068e0be251bc3bf07360e7451b4fd989d613cc5798ff713cd28de92187df248e14845788aff146e21ea7c4c3191576197c423884b042e15fc2cf8f5f0b3a0e9c57d868b0d3216ec57083b507660b8c57682f9064e042c4f384f324861f8429c84b30922124c32c867515dd3db62958932880711f42014f5d8a3e2bca7a8c6530a2e146c1d18f6c8adb15b43514f4193d63fba3d1c53f03024bf43d14f3388621862797c2310cee3bfe2c385aa9ddf108c28a41fb83f63e5a773c05918753986335848c8d870a6c36146db8cd61b6c9494e5f811a03b4997409b8886019404481af251e4e3404d4d7380be507a07ac0f5034e06026a9c55d035a26b22e9c5d30c1134f62c085d697672ecc3b94cf381a201ca667c66525410d3e1a7837a95b70d2c56d4c3980d616b25e3d28b06a11efe16c87be97671d845d8c2d706752d160bd93de924b24c4292852712492cd629289308d7f0b5c35f495385b20d3418242c58bce1ab41628626926324c4294895295b701ac03486771ec2195418b49d383de099a4e6c5df21a1087e1a3821e8fdf1aa44bd420d8bd2083235cc0850d710dae1b587ee925f17f42134917809201fa476c59b1e121eb240fc3450d350ee602b83b8902b03b49e647dd9f1240b2346c60d0c491a2661c8d6b09ea388233dc05300ae0672026c65d0bca01341a382170b3a0c94193864d0caa0af410f8f33122e40a2311c3531e39187604680910a35174617a90812161165e11b831688cb0234048822d0ed901362f2865d009a0d2410982c30b46167414b864d0caa191c23245859dde33cc2948d04898f094406c44878a4214a449744718b4616742c183b88263251429189a080eb2054291881e809b1794730804d0f6204c42438e610bca01347ad87b10262131c32e85a30b36193423890bd0d2601d480e85f0898f4c5c9c48efe80eb179402687b10262398432e828b1e823d6c2d1859b0b060c7c326847103ea01d4243c6ab0c4e18bc23d860c88e30d0c35682bd217904c62f2804d0482168a03ac8ed1b5a41e483a910f24ce1542026ce610bca) (ReplayFast.packedGroup 6 0x10e2688091011600a400b8043015240c482b80cd09fa04dc1df9052826f0e6422183d9086a14cc1e540a9807e02a431080cd80ca25cc4dd84d10052005c1df894507fe0ebc49083e3216102a605f8091004a02340a38553062a42b47b0404380864d7c01f404389a20244046904b20ba415c28584490732010c20b878f26c60f4425d905a808741740489057011a412c285808b206210cc82c80430eda2682021c66f017e02e470c8386807f1344048808f011a00fc1908599084a0cbc05480432096413c82e90570a1611241cc80cd0f16106c82f85c5224d033628583370f224c340c14065817e153c217855280870c842cc8425011e0234021906f212e0cdc032878325fa05fa032c09121820e642218029002e0f2c1e983d9077642ca021c1b50cde02440148017011e023422484c1008641ac8498337054601941e883cf072e0f4c1de90ae80cb02440479093011640e4224806501021e0c9b1938126ce10e4065907f04824272021c08b011a11143c192fd019a010c819833701ee0612066c4450f0e1c6c93484c1089206d4047808d20c603dc285813708e60d842a14043888a4d8c22481b500ca02fc040808d0546010c9b380cb019a4194836823b0b5a187c0284425812202348529067065e414402190a8865f19bc2148091017e00a4212808d0459010e0d780f70a1611145888782807f134405f80b90122023c4f1803f0cee239c11886e7063e3d84482865506a60c5c852908f210a1ee4221839910aa12d4868403f93c61344459866b0122022c040808f011a1b9c4828359206a4294833908f088600fc440833305aa052402181f50d8a10547c9848d01920a641974043807e023c847808b20f61d1c14682c311ce166411d8042807f024485283990886023c847808b206a22cc17383270b3220bc828812d07a21e0c3c486f1258e21548428237047641ec37d803f03be0802021c091011602343c99035214a419c828908520f60e6407b82a103c200fc02147938122023419b906120d6412c221839905fe229445785b707211c469ce8bb088e7023c0469063209e425c222847303091346388808d20d2023c84884d111ce1e4c4d8c33721451e4e37a83708e23023c848808b065a0cc419483210f2608ec11b871121360a3483e826b10051e4e0469069011e424400b8027210e078442a8725270226c483e822104d21e4a4d8c08f212207840469069011640dc13787938f262b0a388c02506420cc43889055011e424405c808b047608dc84d828d20fa09ac41d812d10a210bc4d881d920e526c60a990b88a6300a485e44d193c6134405f8091011a26c4116808d20d2024485d8acd0a6226844c7849b0a39449e05f86090d821832892c02f005a0b921c5c5e7071544760478091006544661a2820f051d3f0e1a98fc32059443e34786950c5d2ede5de8bb68913038c22784888fa7443c0e987d2a22f07542b747d38d1e1f4c06150d587360efa868d35d07a13fc614d842c87cb0f9488e4dab8d1e1a543134a9b8cba006a09dca9b222e04ec567865d09de16e427a8e1c827743446d58a9b1fe2435431e8643099e132409d8599016e4492868cdab1536445c7f8810b0c7a1a5c32190d12232291489284cf099215142b392bd033d449686a868f0d2a15ac2b9862f0a92525a88cc65d09de446288bc65d222e0f8c1f6911ca243006c769511d80363fea88bc65b095a35ba7f8d117095a197432d8ff0a22f197425691170b72446e2dd8e2c949713cc52585b5148d446627d85b914d1445e32e90019ace16d46b64ff19c5e39042db8d6e953736ac86a90011fe2434487c8a9b0cb638da3e9c5490fa5443e86a868f249a15ca87cc65d21f213cc88982c7221e2a4287cd0f9058e445670f84f914d5444e27584f31515443e87c85b509e62a627f8d0d50cba190431e86430b5216bc26784c9046211643888599003200b4061807b1fe1442e2938db29f0b3e1470e50f98cba38d4873c5b51c5140068008daaa1a3042c868500180fa4354085863d0c86132420084512001435631e864300d2133a868c6970e2942f600b83bea0031a5c38a81cb0d2e1c540d280dd018536ae32d8dab095a38326d5c4ad0cba38142da85b91c1635844a68949058e36ac70142c78d1e1a541634625a0021892163c47d12f20b1c15c50b589e629da54dc65b0cbe2a6c0898bbe81bb038c06e840083af1a3c23f81d70ae5423625f84bd2021420633b8316a0eb0b5c19fc251067d41162f190238b0e175a725c34d24820dec1258e4aa03f17a410d899ea03b3eb453350198426400e2f4859ca0031164a4b4fef849201f419942db88b2115404b429d853a0b6a7ecc69903413efe343869a823303cc0d481189f5f0d8416c83389f57116430449cd8b0e273240ac08f102915360ce854d033d3e2634b819e9ecf0a9c9dd4391854e0e42794c6750c363ec40184c6d9a8631b41b08bee9bab031c0394b29a4820d345944ae591be1ea2028c60900a2182a225cae510b50dae225839707ae0daa69ec44b06d51d1e4dd885b03fa22020e3c1c70e261d1a588d2fd03012bd607b813295df03dc0c04aed868606820f7c1ef04c12b3685d850b21692b1e1cc8443079529362278f2886770b6419d4a37810e021486a48dd8542010a425c9ed158e2c42424c3490bc632c2423c6a90ae5)) (q (ReplayFast.packedGroup 6 0x6720c1c8c1199e24b2012c02502ff121c4a78523124d033600085b9123900960dd8001012200a40128017011a1db4310851b0a56050432486530cae02e40ea856706e205fc7e98699019a0c5c2cb8231047e16741df827d07fe24720bfc001017207543b685670a5618840dd8319019b033448488eb116e20cc4ca812d0b85033601281410122022c066813111fa20343db88f282632b9443d40cd912614a444c401d803a022c0148025002e009c864812481731a1c05f846481531c3443a405f8586189a01fc5e30749000601f800106522722000c03f065200fc000808b011e239c18c88b300be16b405486e710b60dd4482834d019a274412880b921d50336048808f0fd902e601a80c70122023c8fc80a723ed02a6045808f041e01d611d828c80cb192c32a85a880bf000401f83191166239c17380910116023c02f82690f320d14107879d120a0db4146829513760d3416185e313b627444a285b700ea019412a818480eb26ec04590e30a62164c87d4065818e00d46ea86d10de208048e180a72389017e2cc88b311ce017c05c80910116023c04686e710b60dd4482834d00ca276c16882b5231a47c490590f5241a456c127824d08860e640638035087901962f6808f139a27444f182511f5e314c638403f800200fc03289c904623d84329861d02610196000803f0152241445988e7069a0db403289db00ea052444080bf0172022c066817f056a185c42d826321fe0d242fa848a82ff022c04791f1082a43d43858262819b02e416883490bea3782032c001007e220445980a9120a005c01380650586239c1b6834d02fe17942ef8221019a27420bfc8b30586216c1568091011e05fc4d0818304a2274488e85db137615d47e689e283070ab4594417f8122023c046851b0ca6176c4e880cb84a22ca2032c001007e032c054869911662414473836d06920d344408091002e023c42d806503ea163475789d10e9609449ce92408197000401f80a9120a22cc4408017004e032442d88e706da0d3403281f504423abc88e874b13a24e7426340c98116023c37140a9839a01d204dc3b10bb101d6000803f0dce0cca01fc0250662022c00b808d007e04940ce403f8dce02e401281d9085e1aa40a0927f0cde1dac064803e80870b5c3ee403f802e00940928075017e1834048808f06162702000c03f0642272401f8ebf000100fe000803f00861b9c2bf901901720b441208f5e80870dd401f8247008500fe1ba8001223a02440458081011e0234373803f01521ffc45989d1120a1664473817f069a419c8479035214a4264828825304a2032c22181af01ee026c296840f261a0602054c0010dce060c05489008307000401f911d017e02a430681830d4e17943134183817e18344e289cf114e27042f78359215502a688e80bf178618242f280a88087000488e8043138105fe047808d212226c483440a98afe19bc7ae403f8152069c0c1822d06a600fc12280658116023c6f1403f834e060c032803f107501960bf822d06a6166401f8065019249fa032c0b9002e01944298233066201fa119c07d0d06200c428812d0a6a4592116c8b7045a00fc42f422d869a44744eb808b011e094492090eb23e21d8c1389279236e3abc10b888482ff1be488e80bf0122022c047808d0d221a4c35486a7052608b43048519178608cc45b89df10be275c1a682b502fd08ce4e2885706a6023c15a8407242226a4297899a8307069c37c911d017e0244045808f011a23840c186910d261aa43538293045a234c475860911ca210428c85631f21060e01f81a71082060c2f288e5056a222c2cc808b011e0cc4122868310122324096914b22aa09bc86641a78dce22e4373911d1206223401f884304a223cc36e80910116023c8758185886e47e20c1c245070905fe12891f081531b9c0bf88b2807f022c04787268003000401f80a91166091c1ba86e702ff24140c1808b011e09140bf4183869a239a0bfc28d1bc6216a09bc64b0e3d02a6198832901520094123832d0f2e005c05c807f011602340ce884512f21a6438a40c9812202347b840a98122023405486490192146c03240c9804a02a433881470cde1dac046808f06ea1924048808b0a3a091c122828d004e08cc048808f13322364453893b13821ba442b40a98df202fc048808d24fe08fc35480a9045a1464064403f864200fa064c9a70a3e266201fc03f139219dc11880a8807f023c01f89cd139100fe00089e313a200fc06488e706a60c6404788e70116005c01380cd0442090c2f3834905250336045808f07ea023c42d874704a246da064c37706e100fe18d89048003000401f83211391000601f84d1019a000406489c106ea010a064c091011e1774329861d1276148c4cc4001939e229c3358027046602fc048808b0102023c04685ed0c1a1714000844306ea1b9c48088d906b23f0c81a9067211e069c06482a104f503360138233011e0234841906106ea421437383370abd010e2cc80bf011e17143068043019a229c4e7836111b1033684785c72155010e01382330122429482b908905fe229a01fc03f008619dc1ba40a9817e0152021c137019a010c093803f09a202a432984d306ea0c84048808d1342263c26090c10a0e41ba054c5af015200fa09bc03f0122023428d86490ca616bc054c23106e9) (q (ReplayFast.packedGroup 6 0x128401847f389b235ea3f6d2611a451f7604792628dff021437f47b99aae36cc1d68de48f6f490c9248c708f332e9c26c8b9e8f271e4c3cc8a1109b2281a3ccc4db09e630c23c9ca051836139c61447918d223f8a296c52d1d551e3e043808321d908762f4821d041a1eb23c5c4bb097a457a3c4c455255200b4a4e47878c9619542d5478384be07ca269c4d306f91d7e1a6875f03691dae0468c808eaf2ecc1be47478d2615ac2b9852b0e8d1d2634987730fee0df438583e08c0b0d3416c860505da1d2c3a6874f273a1dcc7a3837d02a616923a3c1bb02611c9e82081552219166e0a9903c843b08742cd471f8496411210ec199043a168a386c207042200c2385c1bb02f91c063f9874a8df70f8462986b4899b126c26641b5869a0cea099c1b502651be66698bc48de7332435a45338a664a5a246c34d05b2123443d46e98bda0ab431346e39a6e33142cb8e9c8dc300f446646dd978e0f8212ac3530669094e1298254831743c42a2818a8d6b0d4c5d845a586760ce42d292e710a91a0e1b092928ce3199c3318c328b2f07042cb463f8cd23b3a315c3431e41189606893f083ef06cc0fb45cb8056172a207c6af222d0cbe33a840e81df03bc19746218d0a212230ec0351ba9185633a8fb08ba7115c2e9450f8cfa143a073c5e101cd182e0418a368beb0d1c81445f1a54642da2ecc601125d172e00c9078831f1a4c0c740a781a2029a2e3c14f17f5143e33186b489af143c26b45bf89d63eb22d2c1af15e902a60ba80a88b43054c2df459988f217943008e768b2f40b459684c68b1b0d340a3458b8eb60c121c5c34907150c8e2bf8fab0b51051e16c86ea8283050419181468ac7042c7ca455fa6fe17c22a7c5f1052d123e350848f0c31150e4a9877f248114ce596902c8a632e645c3452d9d4e17bc751451f8b0e162c133410382060b9228ece0f09e62a0228cc60b0ba9143e28784e31601143e28784e709e63582287ca4109b2290a285c6250c5d03ae07581d88a0f133c07c8fec89ef04b418444d5844649da0f0c1e111b9134e3ab830489a315d431887690bad131e27c9296891b1b6c3fb87fd0e9a1d843b78351205a1d245a4448b8e024a5a243c4df00dd11d616786ad066d11ce6b384f3148d11962db85b51b51118e6f485291c59070e22c81c3087a183222dc1a9038911060ac844080bf1a9c02f444b8bde3e32222c34d06c233b2027c1a1009e067a07fc0ff19590eee2e586e10671086e0cc821b077510f635583b68873115c3ed4315862a18fc21c85b91d1d10e631f8ea6886f179c21f44358332167a219c5e70422321a1dbc685076d10a64768f0903321eb47ad44259d5e4a2c638441b868a0b8c17c44178afe3dca209c349033d103e2c485a8880714a46a843cf8a52358a02ec05d079e13cc27c8e0287eb02440358e6e87a3444c88a43cf80ba394402e84ed1c190f2e1e58a8d14e2135453f43cba03a13ac50f429185420a421a0c34505be04741a043bd8cbe207a1ddc5e90b410ee606a92b487630c1c25e929287330d8416c812d09ce19421cbc2511f5d0e4675c837a870f15dc0cd437985aa0ed43f0924486e317a4109899e85ff035417f433786860e4a197c61f05a10c566c784750a1e3692185c4df09d6340a001c3e700050bfe14f936685df178c14b42a587ce104a151c0ef279904d62d2846280e3033c0ae807082670bfc09a8f6680ef0bfc1f384c10722004403b400f801e004409992e708590a56099800d08590a4e01c80a684b30a9412c845b0bf50a46043827a84fb17ec0e3c291085906ae31583790356071a138c4f704df29147ab84fb09ea299a136c5e705864462131cd0906a6326a12acc4b1a760d34663425384a62fb41b08c6a84a70d641a98bd4849f31b41ac835317ad09361268ab915960d8456f424d956e2b241a68ad48487389484a4233a486312a116c36118d108060aa815b02ba44220e6ca5702262e0a0cec0530307197486a417f9e964034796908d027503a62fe8efe819b0d4c1ac8bd2815303a448b408d86b23cd2045cc2b19460d3468940298a522fda013cd71004b14a46af401d87d648e200bc9110a52242a000c001003a0d1c090871480030244045808d033a042c1168fd902fe1db429586150a36194c00b8091011e176c0008025004e00a446284d9119100a61a8874b248e00a4100896c80531364294892c804f07344384025804a02a40008ccf030614a44a64025918a14a44604017802e0234048861501163f64047851b0ca6176c00081a1069200a42cd80cd004e0884085876d0a562bb401286490d2616a405c82331072214466788408467022c04785730c3e09b2066c08b011a06841a480010cfa19fc1198a7b0572112c06685b909de2572066c867123212ac48a4029802e022c04680910a36194c24886151fb2042c01483a7077e0ee42ce81f5019a0ae411940cd81520bbc3a9875d0966253433285b0815321c4294886a804b0074000859b004a1d54066807d080608cc05483510306149c46940cd819a26d2012c001130a19943fe89cf004a1a8a0cec19d045b08b437989570a4e249a119c23309b213ac4be4233929a137c4ab422d839e0072100c965113625da0e6c4d910e50676045808d0339069e15a8b28830b490c9409240804b23641a98900803b0094045808d003a) (ReplayFast.packedGroup 6 0x17e40df85091f4504861a381208d731ae42798529147d1ae635583c70e1614ca090c1cf0242067c0bd93df0ece1ff40be92a28ca306b422685f9037e14847d1407789e601da244cbf9109e01dc500402980522fe2235c2510ff50c7638f80d883ef035435c418f8d5e075419b4025871a40041b981f7004a11ac014831d0df216d4328884d09b230dc0e78d79031e151401d840f04ae33a424481a502161812328c36105b2198c340929f0ca21f843ef81130ec21d3c46d85a51e8d13b62a2840e83ef07dc1c6c4ed1add07de1b981f7064e21320fbc46503ee0e32148c36105b2198c3db924319761f843ef87eb078e06b43b0874f0ede11347d7830518ae035414848518fee0f020fbc66b06c20b6434086d3078e1f843ef87610e9e0cec19c830501ee215439292fd03ed213e5fc84f3140121365259000909317b43f6438d871a2ff2232cd9508ca369a422cd711ada33745718843856a3f523b5c60301851116046844517c1185e30b922c888b02342228c5e811b1dac1a6808d180921061288f8c85830b04061483182120c32415cb7713de139c5b740558cda01523eec2c90185005600a87dc86bf00541af47ff802a1ffa251c01509451c3600a870c843b005410e450b802a142a21ac0150869106e00a841a8437005410d40ff802a03fa0c4c0150311138600a84e0904b00547b44475802a11d2188c0150621207600a8ee6854700541514819802a403a0ccc01503311f4e00a87d2902b0054794480f802a2052163c015058d1eb600a90f88f17005472f4429802a10a20e5c015039517d600a85f48e07005461d42e3802a0b8a170c01505c11b8600a87ac8daf0054a4b4167802a059a05bc015016d028600a80a08d87005493142cf802a0b3a34dc01524c9030e00a80c28c3f00549264031802a00c222ecda51aba030422e8d8a8807148420145c18a52336a1dbc65f068e0eda2b2c1b91ad913b62948d5c891f359c235c5291aa911762359236888731ec63f43cf9546360a1c6cc010b6a300a02fc5e700bd0dce63b852918f10c7618e8d510a42353218ec523079d0a1e6028d2b15d506e62948d5a818335bc7e08d92817700542518eef006100f62f1869a803f00540919026802f1aac7384015802a0cb400b4015802e0054060801f007a0c94092403d802e0d0c01e82bf0176005479c801703aa249201ec03d01830cac00b403d807a030449280170176007c00a812510a64c5c21540c1864a005a01eccb7002e00f4488832b06360c94407888f10ca13cc3338113254222ea03bc113254101ae295840e80d304ac0dc86d280cf178c2eb4055825a0b546cf405182f606d2011d2ff0d9e33ca010c2d50cd60d6463887f70ff21c0c3a6875b08160c1a00bc021004601ac2d68017007a210406080bb00d2019c02880550cee19d41b98077123e20ac4f088b1131a10041ac812d22c641443c5815d22ca0a1c8a14077802e015403585ad0182014433b83330cea182418e89dd104a26242738076863b19d400b831d071a212440e438d802e139c26c8818863b19dc03b85b5137a065e10b86fc80ef01ac2d685ed10821edc7c08353110d008e49b852912c1008600b803d00ce0c740108923139620c41ff84010dae30e40cb861f149a0e32010c017007a008c36b8cb7101e246c010806b0b5a17b401e88410f6e3e0456d888e8047005c01e80bb00d601a4033893103b2008c65b880f0dc2246c27c85ad0b82451c83b91ab0bda0f547c0844900ed008e4988017018201ac0338023080224e40cb85ad084e187c465838d802e02ec0ec8931007a21040e0838d09f213b44b7438d80ce170483b91ab235e469422186c2863b00f4360891b0dae2492110c34d21ca4902010c4f31221005e18f803d0042005a0cbc06b0719008618e8197108a0cc422e802112b225bc2da896880430054193831d004221140cb845d04420904404892488bb0c9c0fa821308ba1b5c7ac445d908221b422e8ee912e90c7618e8ff712490c76198819712de065c18e89690b6a25641b88960863b0c74247445d8aca21320cbc06b00ce065c156845d049120d62f48e4a891f01ac033824888bb11747fb8b3488bb24940fa845d032e0ab4420806900ce073c0bc812110fa214c41a445d908211740cb82ad108a01a47578d290e9613649238853109e132c295887b13ba0ad442e445d8662214217dc3490bd232c20cbc843032e0ae459a4197864e065c4228b35066201a403381cf02f2042c17d89d910fe271c9438c390ea210042f686c708ba186217dc49300ce136403787e10a723ef4259419785f6065c1988845108201a4265852b1266278217dc8450cce210417d8989130226441ac806b00ce10042d6845d0bda123a17dc0690996265c29582fb108224cc4e54835856a20d2429c06b00ce09241098ff28daf11f436b48518a5225021dec6ab0779212627984e71291211644a85291121210e0e78b3480ab0304035866f00a90ef62f383bc908323d429488ee9077015c7bc41ef83de176a41cc5e50d4e0e12419cfb5161e1364581482f9cfa094465c450d9b223a5c6688eac803b0f6400e44558106022486d43a18a1a11541d0481f8bde37fa338c6650ce120360438083011243ba404c5e712f10f2e02e83ca90071a442b947ff8d0e1964251c4a30ffd104e0e784128fff)))) (q (q (ReplayFast.packedGroup 6 0x6f402286ab0df205f60be83d48df303a424385b903f235f2379c6f313e6139c5c746f389b213cc4fa46dd971a2e7a1c8c76f07211b362438e308d870b0c404451d8a3a13642738a728d73383c2948dc88ccb011418d8079000208c429e85bf82ce0ae229ec6010b5914d65b885b9175d13a65b785b9174503d65b685b91729034e5bc85b9177501e603c80f501a60c645c940f580f2034c07a8319171d03d607a807901a60c645cf407980f2034c68184e900f2034c68380f589be03d2274c079202d078e2938d0080f30c7c069807903c614d42748e4d0b7235d2274c4e90b72358229acf3101a603d429a85b91ac914d60698e1c81eb4a5c3ef924701e90bfe74085b91b19078e03c80d3037b35c42dc8e3081d32a5c2dc8a4e80f30c7c33e83cb063e01e406980e9037a380c5318597192d06f694b87df248e03d44a88c9914ce255408840f583c618fa074c0d301d232a4726859714ed03a6022860f07a616f43dd92fd252e1f7c92380e919721bcc2998ccf0a6a03d2074c263018901e618f80790696034c7138e0f00de1fac3b792910a4e298203cc31f01a6383c7138a7300de01e43f081f50e9a3e5c65140d38636034c07483190a4a2d8a074c0d3037a0c7c2df80e90cc64a5c3f082ff18ca01dc51642ff892607e417f8a1281d328f40fc8d1a81a706f418f80450cee08c407483190cca14c4069834b0b7e1ae47c081e38bda31ba069c2310aee16fc35c8663252e1f843f587c10ede034c29289f717422d54249835304aa14cc62b87d723b63e04226853d037e0a6c0f1830e8d7314945da46658a4a16fc3328a751ca6198c32746658cca07e435c8a1a837b0c640de86c31f762eba361c1131cea14947268ccf197106f618f85251511011602281bd0b6a38d42da831f15323aa427986630c9e0c645de454b8a4a3a0a0dec54b03791afe71185271b6d1aee29492728d73124c26c806f05fe1f8229ac53507c106f618d80450b6a06f418f8a7d0d7213cc70546b98b6a29f418c8ba51cca382c327c11302e71a042d8929f0fc2164c31c8172837b0c7c0de8045063216d42e1cb9b0b8314a45c441bd837a0112088c4e7022214ca0dec5b50fe606f217fc74d05ae3e5c2c887d6837b16d40de8a391a1e07e624981130cca01bc3f085390b8106f62da864f037a327c2998e42837b16d4327896b12ce29bc7218c9f022306f403787eb0ede1f7c92387e10e9a19949508f9707c20d4c62b85c3022204340fc853b0d420bfc24a86ba8c9f01bc3f085390e9a1f7c33285b50926170c2e08113144117062e085b08b873e5c2c886be8b83164c2594045808a3a3c18d8045063e2a446998e930d9a14242798e28808b01142a5cda118de161c7d58bf088c7151476144218002187c942441189ce1364534435d977638c454b8077198d0d6e7cb841118ad011602284631caa3a4c18d8d33063e2a4427385090d9901160228462862f14a452b4045863601146848045063e29a418b8e051936139c28443179c620116210831b008a0b4e2948cf6808b0c641188677090e13cc28492970fd61dbc3f487070fbe1e7c3f085390cc616ec46b8b571952044c1da8493099a1f342d884b305a60d2c1ad835d008a0c5c09384c302c214ec6b9450986a61332243c5291bd9108618d8486883b151c28a830d083a10846c44487890e0c7c5194487863e2a5c53b84d9099a0d4c50e41638e663ea203cc4870fd21c1c3328fb3046200040e08ca5055a0924036807902c60b84093908089d3149c6df44cda52e1fac3b78f810913184c1bd444589c21ffa21bc0ff1e09103e24e8824879f052c08c43c783ea10921b9c02507190c4e165864f0c510a662fe83128243151426640698d5615ba013c2230bda348a012cacf004e0094373806902420dcc19583610cce0754356829909ae103c2b9852b0a92120c35182cf0fee1b0c3138761168a10da14cc06b078d09d62948b6a824332046b8832b149e048416c832516f20de429081131afa360417690f10e9605ec3884069804e01a45e4412186960b2c0c74069980a0cac3318489064a2cda013c0290cce1114012802706e601a414c812109d2338c1e38681018a14ac29787e119be33843b087bf0785048613a8d650b2e03140908d61079e13762b08130879f14ac2ae852f0ebe366c6b14275879e13ac13884dd064e2dc42a587f704ea14222a5c74d0ec23adc7cb8faf15ce07d412585e7069239aa284c2d90cce1d643fb8953060e1a841118127109236121e7c2d924860f1c3db85330da604843f0844d035a165c1cc81290ec214843d18b488533359c6728d83079e165c090406986e600942228029004e123c03485c119b907de2a2858480d301a4355855505b207dc5b683330292073c2b7852b0db624cc09886dd1f2603540ff811883ef1aac16c86670d7205240e7812109b215bc29586a30db61fdc3fc87610eb616944a9412185b2490c1e387b70a661b4c3f087eb089a1d843b78faf1692315c14c81f680d31aac2aa82d9076e04842848a2719ba13cc1cc9243078e3e0436980690fc2113409485210ec21e8c19d45098aaa0b6435c8913121e35ac52085770a12152c36d81530261152e1cc86ab0aaa0b64333852b0ade06ec6a68fc30b861d7c291844d0f2a152a284c39905b2199c92183c70f6e14cc03487e1089a) (ReplayFast.packedGroup 6 0x42fc84f4533866e0cac255c2d31a1111ce0228c2108170114143c529181d0256022809509560a1c0de80e909e60cdc5908e991896331c12883250b610a1e25580f50956025425a8337064a0956022825304aa11cc20582870aaa14cc14882d28a6731ac38888d711aa1edc65a8651066909565f68a0b114622846108c4517aa09542cb85330ca23e022d8c1851a7512ae193809488e7011433e80250b72326c14885d8881734d41488cc2850f1ed41488ef51971025604a81bd01a60a1c33f84ef1b2a368c2558aea850f034c24380450b720a1a04ac40b012a03d619b831308e502562058095066e16c476580f48b63011419b92970fbe1d3c1a583350a563e042f686750b623d1c16a82230da616ac09392608b072acc1cb86f888170254195804506dd0cde022867d0b72009204ac0450cfa02541b941218cfa009204ac121096a01142dc8313252e02543ef9247066e03d44fc8531168221e443b8b650f6e32d443d8ef50ca10cde02284b50b62198c16a929f252e1f7c3a787e10e9a01141298f81066a1b4c2c1840b022632d42ec431389f613bc5344095808a16e42dd8663012a07be5dc8c471c5a07bc54940958d5a0b2c000818f066e0b3c3148313089e02546d645b1a52e1f843a683f994163084118c1131a490486022867d04620dcc33a80450b7213bc1f683f909ea308470e832b0bb2006c6d88359214205c429181211c2508c6022867d06e612d42dc8149008a4a5c3f087df0e9a1d3c19582531f020cd4287858304621be22c1cd291e8e0b5469287f10da61ca40db9269217d143e5ea8bed1682122e03c8ac0884316ec2dc80450cfa14346238b1d072e3312118c29116c907be16a873483cf05ec83a404583de01140f383190a1d079e18c81ef03ce08c45e0848b09e60c6c5b3850916b1079e0f781e70b060c64210450f9d7e2e5a245c23103de0c7c18c89fa884307bc0f385c083df10840a4848b03de08c4426850f1c723274284831b1a15168e12890750f8a1732287c50f00ee14a464644218b46122c1188a6b0b7635a46d985270842387a2d1c2310a520c7c52c454b8a523702245c1ef03ce011473285a30dfa07d42a585b11c86382c273848b193d16c608984f30b61168e2d181e70462152c0f78e431c762d6c70584e71f020c6c6878353193d168e2a581ef03ce399403b87d48a97079c2a5831f14dd167e26c87c68a97079c294831f14b9118e357925084633afc02241ef83de0114118854b0d7d07be35f81ef08c60c645bf458386322e6a0f7c04504621afc43281ef09e6152a0f7c8650d7e011411881ef0a97118c77641ef808a07bc11885290a4237d40898663252e3c942d887e10c7207d429c84b3074e168c2cf86910ca6160c2a58dce90cb0114118831f10a629aa427c54b1ba52076537871f8a52297235fc0450462199638f86648cf31afc2928dde83df19e432e80010d0a16042f086fd01ce219c80c8f090d1a20741ce81ee846319e4118883c8d1b086410580308a9700ec1c08426859b152c71a41e7808a17940f3884f12f20b3423e8017000221ac18886ab10ca1a32435c2cd0b32030a15ec3470579219622c856a83cf213c02285e5000210a401681e7150e21aa0f3c86d000201142f2884f0852219443886fd03ce21cc122840090e711e492b85511ff10986130849690e3011442780010bca10a4016886a90db011442785e5000210a4016886710d7172c6d648678cba1a142c08f4e90cb372c42fc24507fd1f6e27584d91b7917fe2ff87da90bb325c26f8c9890af13ac26c8ca71742411c727430b8616345426c8d06909f0114327c67d009901e694b87eb0ede1f843b083530916433c62b4045808a01e43278e289013005c3d7c2cd0621193e03c88248823104485a8e04808b0c6402245499c7204462948df4808b01e440480450f5e3fdc2a4884d109e143c0888e39153a193c5e04111909a0444399484d909a381c2738a6a822304fc42b895f1c0e29ac0888c9c90af193c429c52914b1213e03c831b1a1614a467c454988fa1aac000856b0a9216fa426c4f309b229e2404c079101220ae71488258a523792404c5b900f21efe6b485291aad1ebe3d780790cc91eee2dc8e7a8f5f01e438f4733970a14a45cb471f8a4a442a332cddb0a52387a315c057077d02de23e856b0a9202da30ac04f262e2bb2167c6ad0bda18047c082cf01860d2c315453d8002030a201c60101850bfe23c8481018502de3558001016e030ca37862880f308c403c85ac84df13bc2014079808a09bc35580010c0201e405b80c303a615ca03cc2ff00f10d8e1b1837c85ff08c433b8665099109be17f853d063e09ba2ecccdd0b72342226bca330b72289a17fcc6f008a0bfc03c82310c2a17b430085d907aa14ac355800109ad1c4650a85b9143917662ec803b1bad0bfe11882ff0b59156e94b87eb0ede0df42ad833485ff01e411885ed05fe0f54332852b0f5d19963298f6085ff14f417f8525037914f602282310a7a01140008af1018501e633e831b0cca01e418f831909d21c7c38884e310551c7e7db8b648e2301e4332831901a631bc2f68f8106a61be65a585b916ad135e0c4817d8906030a03cc6650cfa01e418f84d680f30114118853d008a0c6c03c86ab000231bc2f6816702fa0c6c03c8665063e31bc2f6800102ce)) (q (ReplayFast.packedGroup 6 0x179c2dc8e290586084c19bc297013e11c2169c3f91b39062e1d487b881d303a40c582d304eb09d45b642d38cfe02541378c7d1ad213cc524832b1b2e2ba408c8ce683f7011433e82d2831703a404a8b7301d2062c04a826f18fa07ec04a826f0cce07541a18d9702fa2ba2169c04d004909be0228bfe83f7365c5748c7d06ba339a074c095008a03a433f84ef09f62e5c5838c9d184638cc53581190656342a074c0e9012a1cca074c5bb031602540fd866701d2332c5918ea106ba34fc0ea834302f903a60fd867d01d201342dc809516323a34660835d1a6507ee04a804503cf308c0dcc5291821046612882d524820d3459487630ec20acc93c875b0ee60d440fd830706fa12b42b0811883172b3c04a818b0b76025432782cc831716e471485250f7505f6950868102161f840cf876103cd03a616580cb8cce1a043ef874f031e0d2c7a382231a523c3c0fa810b049230b421540c58cc61a8204ac09506e2031402280e902fa2fe46b58ae31ada062c66e82b5019631e20c5c325018a03a40be804517f22db40c581f51d5e1d343b9884502fa03a45b6804517f2062c0fa8eaf0e964e74694834306f21abc0ea927d0656157a0c5c0e902fa01145fc80c51ada199c6b580951eca267c348818b19ba35c4422835904dd062e93a8acf05a60cac888417d81d203142dd817d008a309c71d8b09064e29bc27d83250316343a0bec0e9018a16ec71d8b09008a309c4b58967173605f468786790aaa06e40fa8eaf1a521d3427d87731c863ba47c984250f520acc15781ad0bee22a20dcc095018a03a42dd8045184e38ec0be8d0f0cf2267c34881b909c613ec7058a6f0cea073c191856e83732c240c5c35d193d05f606280e90b762e6c0228c27012a05f40fa818b1a5105f65cd8c2705aa199c7b2899f0d2219e40be818b89f60cac537417da53e042c16940e9812a06e410b817d01d202540228acf031614a466d8ae11ab22fdc1ae8c768373031402280e902fa0cdc33f81b90a622aac5ae8b3716ea0ad45bc83f986b23f54137c8df078106e619b867f018a03a40be80450a5212b40dc8bf705aa0bb43a5924719b635646af83590781062e29484f309b23d944cf869104de353c51f818b070f1a640e78fe90f210cde0be827501d205f429483370cce34a434087e10fd61d843b78ae119b6088463b4337808a2fda0bec4ef02f903a619b80e886f319f43448f4d204a0e5c221433789b213bc2948acf04de13b46a742d3a4fa3f9c21542558a523052074c0c502fa011407485291ab2357c5fb85ef1f020d8463b417d818a16ec02280e99fd61a0429487e1182a37f457d8df70ec20e5c64840d38e961d3c93b40c58c9e025604a80450cfa03141b9850d0b7216ec0698e9d1cb238b462389b9136e03a4134817d1a6e06f61ac87b70a660cd20becc47064a2ee41bc832b152503a6022867d018a0dcc04a80d30ce2011433e83730b7616e474e86810fc21d8421040c5808a0254062812101a716e427184ef1c09031619b80e90bce025402280d302fa30840de8e050bb20b0c1ac87b7018a17b42328e1c82fb0cdc243809501d20cdc069840b0bce09a430780450ce20b0c34087df248e14942948cf70f6e21ec2f686270d5639f44d289a30a65034e0be832b064a034a07ac493070d03a619b80f501d20114239825307f2095416980c5066a14ac148816d037601a465c42d389ae0e6463540e9864e03a207ac32501d30cdc074804501ea0b4c1fccd3b1d322c84663835d84a20612169c045012a19c407486810fbe1d3c3f08761066e03d41298f810bda0b4c2c1853085a73d1c0e6c2230b5903d62878c4a81d30cdc04a832b01a6011494b87e10e9a03a416980f50a520732169ca691c0a0e6464d40e987f22d02069c0451cb606f406980e906f2312a07ac0450ce20d7434087e10e9a34942748b410df20e644fc409581ea0254022867d066e0dcc1938312812b03d404a834905a612d410783371b2a16ec74e85e7091d12d6022867d06e60cdc07a85bb096a13d2299c5f902e513d60228c47198a0c941488d36896b0b4c07a80950692179c107848f858609b414b804703d609221afc0ed06bd1196355862685a70c9c07a4173a4861fac3b787b7089a32d47ea81ad077103d60b980f5037a034c07482d3008a07bc62542d3808a16e460281ef8cce0b5439c40f582e603d43318173012a011433e833705a60dcc2dd81ee85a7119416992970fc21d343ef874f14d22e540be814b0bb10b4e23282c30bce183c0be82d316ca1edc2f686270d563bd429a42d3a52e1fac3b787df0e9e491c3f0874d04d212d4169887b1f36165a232c0450cc62d045058c2100ee2f520a5d287213e052c65a417d80020b3c1624173812a19f4000848f037a034c0b98f4d09de11942f382c302f905ce24380450b72368c60285770cce05cc254819a891f0254022867d0a660cdc24783730b7613bc716448f866e179c161848f000213bc27a817d1c3913762ab84dc82fb1aac313862f0c0205f2299c149012a09a425a80450cfa0cdc1958473252e1f843ef87eb0e9a491c3a7876f0a660dcc2dd85b11a6d14ce19b809508e64a5c3f5876f0fbe1d3c92387e10e9a052413484b50c1e14cc2d8c87b0b2f1edc2268cb51faa06b406a829f05761d14996859710f221dc95a4597a50e) (q (ReplayFast.packedGroup 6 0x4af433d40f580761514238825680e701cc07a802500ba01f4942847100761f2a144c4330cea0c8c12b40f5808a017407a84b509ba3fac01280730b860b542748e3b1a1e382c7168577051210247214289839e3fac7878d2b02162c245428289082513a602e80451fd612d407a85c30b3e0b543408f0f1a521f8425485290fae16446f444b580e60094022805d01ea3fac00085c305aa05ac0858a2f05da1d2c923874f0b3e12d20b5c1cf150a0a240b586990d2610a42b980190a9913761958072896b382c72183b106c2327a07ac32700e712e402e804501ea38d4039867503f2385a039c05d01ea382c0398a6f096a0d7226bc001096d03d607a807300ba011433e85210a5249cc6e9849d8cea07e62a2847281eb01cc02e804508f2135c0fc8a0f153e2a4c53e80f513f907e626b805d00e6127423c8045168e311c0fc8c2e893b135c02e849c89af01740398479064a137426b871e89bb0174022825489af017433e92430fbe1d3c2948dc519fa163493844d580ba19f435d407380ba01cc33c44b980ba19e211ccf6b012608e2167c18721e101ce03980450002009416784b78d5e187c93e44b59c860e6464f449d83de1702039c04500ba3fac2c7802507a600041a3821705ba087c17c810b023a10d40cc83a70dc2406425a822f0b7a02540f9872f08f2092c36c86810fc21fa439d85390e0e12746138a6f1c162c24096816102be033c30e8073007209da25ac001004a0b7410f81c30d22085c1a382f9023a10d41d983a702160c9402e84b5096e12e42798e348973017440e44b780ba01147f586810fc214e471a8521096614a4248884e896b011402e8feb08f21a043f087df0a721d3c24e8c2714de343c705858d193d0b7632a82dd05be1b847be449d896614a42498dc4847315fc32e8001080219d404a83fd0c3608e4370899f093e1a2c6bb448f84de344a20bc219082d121e16a85ef07f231c421282ad0ff207d4124875b09a9120624d854518a910261ac8481097a12dc20444818ada12e436d44798fe6382c2798a7c8313062427584f9140911d60228c4c8867024c7b544038c92194c79d439185aa2f6a1aec045184e16d4610405d804a2bc402e80250d86199402e82c306ba18a4000840286ff3e5c7578bd486bb009423c853c861b0d2404f8432859b14c45b08b51155e04f459e41398236072c09c8a84849f3b8c77541f7993614a464541c38002085c2fa4189941213cc60f405d80ba00940fb81c303123fdc20541c380ba07dc012847503860b345938ea51a860d7466641c388fa0d0c18682cb221e070c31441f780ba0094240847508fa1aac243837f0ad60ae40dd852b008a19f412785f10ffa1dbc0fb87a9066d07de3c9837d03ed0dfe23a802508fa121c355805d008a093c1c892971f020cd43f087eb0bda14ac3b0876f0c5215c415681bb06fe09bc0dec52903790e4602e8045252e3e043f585ed07222fba243c6ab24f912060128ff708eb01743324471949a0ffa127c045049d110e71884f3152d102e71c84f315390cde68584f314690b360228c50831338e42758e8480bb0094000805d0b3216fc02e80250f620ecc2f280011b5a172c21440cd8bca197441040b796f62e0202ec0250002017423e844280bb02dc012840b004a02dc0c4867f008a36ec6d682d300ba19d424d81d1250a0ff43c08fec80bb19f4185805d019a20ca0e8c479090214f20c4c045000202f416640cd89ba033442e8e2102322e4a066c4d91cea3e7442b40b7804a01140668ff7016e19c40e8832503121a043f087df0ec21d3c197c421065e0cdc2388529161a38fc09e8ca288e329846e4858d1929108660c852918550cde5fa8d1b18ea051c51e432f811614a460c8d01069a32520c4c025019a11f400081890c52093611d85ac83a30094066842103a1062635585ed0c020f54295818883a301140128ff7059d02de3558001057202dc3008166819b36ec238804503a2009400086631b5a4a5c3f087df0ec2491c19780cd049a1a82197c045000219d419785ed05fe0f54942852b08e50b4e7dc8c0c849b17b42d682ff047618a2066cdbb049a0cdc34e82d31f7203345f54471808a0744012800105fe11c2239c49b1ff23c5a238d285059f19f419941d1804a00046dd82cf03a1110e2df86011c210b4e951887b05a510860ea82b88817011433e840b064e0f2a205c0010cea186c1bc8327081600b424e8fec881708541df885e86f30d1c193834b05f2048c07f85068697195c16f8fec85a709bc169824c865f19d430d85ad046e0d1c000832f00ca007c17c4337866e2f3c31f80cc866f404c1698be70c7e2faa169c52903f5074616581d0859b0b2c000840303a3000407440bd817a07441ba847484df2b6463183971a1907ee630839719f503a617f8628812b19d441e4025812a1efc04a80250b7637c42948e34804b07ec07480450cfa0004137802483f703a400081fb04df179410b85f5023e195410f41fb812a16e441541bd9bde304457b8cf906ba3232074c0450cfa03a40de81fb06e6084c16682ad057e025413786671b32365c1698ce6859b0d242f4833683f707ec0dec0e904d2025402285b90b7604fc1a58e8f189a38d475089c30cba17a480c84ef0c9a0b342318d3f037a3aa21a5c0e9012a19f41a5804d0b720254412434b8692) (ReplayFast.packedGroup 6 0x79c27c84f31a0d08760fa82768437302c77841db88fa076a106ce3109b2396a101c52915e507ee2938c8283f33b2c5ca412f86ae04bc18341f3a18a341c2948cf48337066c50241e7945613ac51841dd89e632620dec687077906ce0de85290a4a37720d8c64b069506ae2948a5a83031e742f481810b39066e2948a02833314a44f841818caa087c2fa417d9a1e14a467e416b8cbe0af209ccd030a5233c208cc79d06820872016c02d0b950436042845481eb19a41d840cb83661e8a04ac0d5035501ce00087ac80df038c061406b88a6030a02ec2b518ad009680383c08027011400981e7004a017404a806f00d60a240228327039e004c0008371065605ac08d84290d221a643c8856f08fe14ac21f817b0ce2108403985291812304c59c8abb179613640be407396762f3437d8be480df004c02281e701ea0114012806b0196004c02e823900de14a459c8a031812044c6678bca80df01cc009806b004a017402280cb01ea08e41b88c1b184a2cec6038abd00de148c3f087df183a1d843e09247084217bc44d852b0b462f3207ac025002601ac02e80450cfa08e43c940cb808a004c0f38001008a0094039801300d6032c80f857f042e0b740708f7d133e0c941d383b30d320be4085801f045e07cc338842104961a043f087e70a721f0436380f50a5212cc2498c0881eb30946038abd17ca17bc11382b51e65032e33e80e10f250256022801305a501ae00980730b6a0174022828706b9004e03580730b6a058c08c806b0cce01cc2da8025012a2e54715801300fa0cac0ee401380d601cc2da80951c52004c02284110cea07e4775409580260464035866700e616d402e802509b203d404a807d0656032c72b8ba31a2e121c72d40f5808a10440cc849d0271032e03e81cf000219d494283ff08ee03d42014013823201ac03985b501963e1433385210a4a2ebc4d189a51cfa34a45178681008212a408787e103361d842bd857900261acc986871d040632e4417907501b206c40c040cb823201ac33380730b6a0094065807d065604345ca8e2b03bb34242438e30821b16d42948de7065616d408640cb823201ac03985b5004a077471584d70195077603985b500d614a452b852900e601ac2da81ef170506665db8e2903de2a4208cc11900d601cc2da8f850b6a14a42928dd88233025408c832700d6199c03985b5008a0004208867503f204e47158e310c360c941bc8d09041e0fe415a8b04827314842798a82823301cc03585b5023238ac2948de6823316d41928119019734240658e30823316d4192810d8a5233dc6f680cb8bde1eda04ac06b00e616d471484d500d70094065805d00d6199c02280010cfa0dc40868dad016e06640ee8149012a20cc0fd885d06560c2c08c813883f714a43ed41dd879619d419184728333043401280cb00d602dc1b884170cce1a045178d290fc2042c0fa8761133e1a643d3817b033214942948ddd15e641d46444199833206f66da8e208333066429382ab20ea320a0cccb0320ea326209cce0909be388204ad285012a3dac229822f027212c2086c02501960dc42bf806b000219f4193821705ba3df44cf83250d320be408580e10796086a070c2dd042e267c34c82f90d16105c2bf865d012a08bc21b40cb8cca01ae012805d0332043411c837100e60114000806b039e0cac0b5810b023610a434887910ade11fc23b852b087e05ec2a984fd019603840de874b248e4e740ee81fb10f609ba0fdce3f1946344c09e8b0c83bb14a426c8dc919e2123464240e18a621e6444d87f70ec20b349ef84d9169d032e3338a2f0d0214c43ef924711361b72035c02500ba043411c83710cce01cc000867d00d6032c4f5851d096e139415a83f91c01032e012810d00ba08e403581dd082e0dc469481f5133e032c33380730d021f7c3a787e10ec2011412a40cb945e042c21580e1019501ae0ee8025021a017411c83710cce01cc29481ef0556294c52d84d914c21a042f787e10f6e0f543b0806b03f507760128199021a017411c841706e2199c00085310de61a043f087df0ec21e7c0ee8b8f13e62e7c1cc8b4e83bb14a45bf8aad13e22df40968493098614ac7fc8429024a1a643d38b4d02f60b6419f410d804a06643338073021a0cac03e873303ba03d477685851bae121c6e841dd80e60664012873305aa01140e7800102d6042c08d82ed145e10a43a58691248e15bc29581dd1c66226c71c41dd8a5213646e0410d83320114399820d1c663bb408690f10a8a3f74265410d94d60b5409f8667109a34a4517868100821f843ef874f079a381c086812d0dd60c240ee82a7085a1c9435b8579092a1f5a106c52903de29620dec2d50afe0bb4757810b03ea3d944cf9003070d0666012821700020b741a382f9023a087c21a86e10332070c348810b041a0c9419380730cfa06f4117809503e6086c27289eb056a1474499852b0ade15ac40785ac8437199c03980450d021f843ef87610a721d3c10d8255891e0cbc1ac84cc84370e9c33380730a5212cc155849319e2370c7e48dc8837b199c03981bd066e102c10d8e331f922c1a10dc4f310a506f63338073008a1a043f5876f037a342c58388431c71083610683410dc2086a09cc1390dc101ce25c805d008a01cc613804500ba01cc12a44038f02100c79d870f09c2))))) (q (q (q (ReplayFast.packedGroup 6 0x78c19a852b1a3a0c347fc80ba80f701ec332409381ee032a03dc3870039009e6968a35098e350a00ec32706520c9400e821700f6004c0498ead154a352462c8eb319aa009c2968c710fee1ff43b0876f072e0d1c41a8b2e804f335462c866b0afe0dc459783970ec61d9c3ad87fd0b1a254c80580271cc5024e192807b003a0ca407680a90232024c04b40a9864a01ec0098329003a03b41218371080e025c05480e101ae3f1406e88ff201503b6192832900f6007410b80ed0302025a076c325003a085c194807b01da0604049c0130486024c05440ed803a0c94194807b0026090c1b880970152035c1a080dd056a0dec3b987770ee21d843639247081218647ba8469180503767688b0a81af17bc197845c8153004c6a28bf300ae17bc33589d48127004c62783b1164a0d6447f407f8a5230a203dc197003900fe651852919290076194801d007e019671b85291be500fe194801d064a0c9c1ba806500f62a6471a84751a7e00fc665407b8b6a2a446998e2909e61332032c08b0a5210d201fc4f3052100be194845e803f29842948a72803b0ca400f8013003a195c3258655026e019479d841907ea116428a845e804738bc2948dea803b008c107834505f2048c00f8001007e01ec00e83bf005e0e741cd82670a2a146c2a3819105821dea00ec01d003e0ffc1fe823f012501ee194801f081d00fe194801f07e5008e192801f002600741948327007e0dbc121807b01ba0c94194832707a60bdc1228241046e035c0114057802635145f98add072e31ca011c057004501ee1928329003e004c121803f048a0dbc2238097080e0bc411b8215041207d403d80a90039015e7a084e500fe0ad402b91228153197c40a82cd0b5a127c2ba85ed18aa0ffc29583a70d4a1ecc2ca409780262ccc66c8eb31a96317481781a6807f0d1c1928329003e004c121840706de007419380a9045e08ec11f8265007e0be416f81b10286037404b8f4109ca01fc39382b500af056c84c403f888e0d1c32f811d00ae050c06e809708020f2c01f85eb0ad102a6192832706520d1c00f80130486101c1b7807b026e0be4091811d102a050c06e8417049202a47a0879309ca01fc15a837b237a47548ad876f0b220bf41808255094a18ea06ec289083e3f1455340578cea141c1ff805701fd02a61e29163241e0a0430b82bc812f410c425916280f7004c1a583df1d362c7c6248e9f1a7223fc638403f807e05740a99050807f41c40aa9142803f0d1c00f803f041e0be400e87150c96178c2c3807b083616bc11d82ef01ba025a03dc347041e0be404f82ef047604da01fc03f046e091410a8347003e0074200937f0b5a180c3d3835f034900fe1a3801f0e2a0d1c00f82f9007e08fc09b403f864e00741a3801f05f206c416f864b0cae00fc171840100ca4e243f283ff0736068c0d2816707f100fe193834705f20c94032860307fe014c20081a501da059c0ec4023a3b644a490790a723f600dc0118854803f0074054803f003e01ec11f8356803f0074054803f05e60bdc22a801f0cbe178c2c3868507fe0e741cd85d50c0604d41d940ef9b8e14a470640a985e60bdc00e80a900f608fc00083568153047409186850cbe100405483ff077e0de41cf40a9864a03ba03fc4791a310076194831504e20c9c19482f5048a08fc1a3801d0556012403f84190b5900761a38047003a069417c871503a61dac3c3401d8152007222ec81f1bf10bbe1a282ee85eb006c17a44558b0e08bc3c142f586520bd41b943df9a7231241ac8e9e87670b0412440ef81de09221bcc587045e1bb42d387030bb903be07785ac86970de474d42bd87662a92144caa1154a17bc553427186520c541938329064a0a24122823f068e09c4155c13705f109c613883730152006c15582bd0b7616e43718e7e83470d1c1a5805303450a26194832705110aae15583a9246d062e1d4818b07bd10de0098b3300263ac466c8d4b027a3172203c013017e101a21ac43506c20d64630443597960d4c5f144098812324a219c9e70a5227a2215c1a911510d2e16f834a883f2a845118a95154e11ac4f644178b5a1064168440f8026117a205c5b50f95101e304808f06de274442d88e713c6276c1218406881333fc60b8afd027a37e211cce3d04723282201ce3916b638ca1fcc51508b2154200ec01b003908b60458dbb05a614941ac822c803b0ff400e837287e7004c6f043eb8cd61a842c587f887bf16e4714401d87e6007491b83df24650eae72085ef1c890ea61d583a91c5d0f168e38593243d0ef62fe80168117022c809835306b22f321d8c0130a5a3aac6a08c71189d0ea61d483ad1bd50eae1d583ad1b710dd61ba8eaa857b0ec415e43b398b204b473143b18b7616e45494387939a17f486343799d3e17bc74b43759d5216d474943578ed616b21a5d2a70f4d0d061978df8867f386c72043379e861a02197c5291c790c8e52f852914e10c2e14682970bc6274a144c2710511063e1ba818e85eb174417a83c486131a142c382cc8513121400d828885bb177c31742cd9656103c018428985120484242845c85130a241f583f12185024e04985ac857b2a942db8a94812f1dac04b841f01850aae2368dfb1c82119c7444289a46e0fdc858426f88a215ba12ace0d025a30a211cc2511615089e2948ad883cf) (ReplayFast.packedGroup 6 0xd3401340cd803a02dc01881f301720b4c00c841506f607d43b986fd0ec206cc09e8026817301140de40318062011405c86791b5a00641348031068602f40b1804b0416086400080130b76199407384a30bc202ec56782db0852046c0c3855103ce3dea05cc0311b5a1a1c066816300ff011405e407584a2013e2f7833907761d9c31887fd078100c61968de08033006403f832d1bc2011405e804e80330064018807e80b700745ca40319bc200c4027c0c902c500c600980010b6a16e43328679159e17f416180e88033006403f402b8fee06ec09040199b5a095400c402783f6009c64440198cca19bc00c802b03d6147c2d7402b80320c8400e802b1ff200c432b912505ca14540f681e880630c8400c802b1ff202e4337865b009e00c410884448063013c1908019005602e41b8866f003a1a1c32d81b302c619e416980b71b7615dc33582d50bde00c432c87ff0922027c3eb877d051a1f3c3fb87c3055a18647ba869f1fbe15642188cf480633fe4329858909c2145404f807503d100ae0158031009f081c7804031817219bc32d804f0b123d440c380310e1a027c1468fab0499013e1a486870cb21ffc084809f042220ec9b5804f051a016c075402b803a00ac01682e4805719bc30d4019864200741a486870cb6178c05c86650cde161c3f281470032176c25783a10cb2037c01582070f7a1b5c1988f828033178c00e83490d0e097c06f87ff0422006206fc2e5020e1fd407e81cb01bd00661a48019013e0b9414b86590dae04240d0414781720994160814684cb084410380ba828f178c1a482970f7a027c0a3425b8aee1fec31a83ba84ab01fc1c586871b59092615a8ee881af035c07341cd8cba0732061c451018508be33e8045017a0cca116c3a50ed5089e15184590ae1047e280811e843f30f41a84217825a1bac36d875b0a561dd41b142158cd60c148039292841f0b541ac8f8a8413186421885c8840707d402540258cd6009418241e9884e115c2d6410383d2040a07dc1a5034203ec3cb41fb8a4a07ea0b9c63702e61342019c501006508060fe82d706c9079e33a850683c7258c10081e30b8e056482641e38402166c81f40f78e4a06bc07b8b1083bb0d242a741d988a614620e6c6850bc2118a0e1c47d0d560ae42858d86838337fc1d78e44837b0c846f041a3816e07f403f414784be02ea01ec6850079046e00c818702361e9a090c74d0ec2068a05ec01d017902ee7fc80ba817b163c05e85b909ae048205ec0130002051c0e082c5017a0c420a3c0130b7200040e086ad06560b2c0a382dd07a20bfc0de41c18b6a19e20decae917fe34ac5b941b181f23e0a0d1c3510ac62ec203fc07f04062c0a07fc6f501fe187c418419785ae0e420c4d2470e9e03d20c0c5ed208905ce125901482cf177c3a1415b808a310a0a3c5df0531050e16e848308f6030a09bcd9d0b723a4a09ac2d90b49048e1a98748823b00747f740bb8eda02ea078c0f10b4104663b080d881ff1bd420e80c28127113404940ed95fe14a4586405b813e016a070c26f0ae5035e2c085e10bb617fc24b40cb83aa0d0c30a40c9950e004a060c2a104b502d63558fbe8153177c1de409788fa1d1a03fc52708c101ee073801280af0ea4060404b8dfa004a01dc22715ad007618c801c805f0b641a686d2804f14a464c401d803a009c10b811f0caa179410f81c2804f0c94017801d004e0ca404b8242805f009c192836f003a00bc2f3804a805f02a400e80270d560c941938329005e33645538e9f18ba2ccc1db902f086e3ac46ff87630eca1d6c39f8147016a173c7338405007639e2017c329015200bc60b832900fd00be00e8027065202a403d80570aaa032416c80cb037600bc034852b0a8a1b6c09680ee81970b64335837d0ebe04c47e187750a0611343ad8147060e04a406540c9865202a464985291941012e32f8347087a1aac0b58fbf0096111c9b482470c5d01ee02b80a9004e155400e83270652197c51189ed105a284441482d90cd60d1c21e8aa1083e0e5c12885f90bee1d8c3b08b290eb61dcc159830708560df202bc027003a0ca419280a900ae06f46934057804e007403d8325065202a469c8add17e631cc16c8d4b0cd6351402b857704a21d8c1dd875b0bda0c140e68d408153009c00e8097802601ee34285df02d5009e19483f3064a08b400e807b04da092c1348329064a183c1938097004e3a2c65e8c3f135634bc54689af0cd6490416c8b290ec61d9c3b0875b0ffa1dcc4a98307252631c41be82a9025611341dc4027812e007403d826d04960c941938027015232fc5478c410cce03840c240a9864a0c9c00e807b04da092c04b802704d2183c33180a90192035c0c480e1a4820b643b187610eb61dcc18380dd82a60df206bc6631412490416c87630ece1d6c3fe8953060e4a8c63880f51516088c093852b0bda1fb453a40c9864e077450d40a9866a3e0494b844d0fc21fac3b0876f06fa0dec06a829f05761d040548185067a227437f40a997a6233c4688172804f34c46348beb1462198c1cc82d91f5e34543b187670fc61d6c3fe8307060a4a8c3508027024e088c2958848812f0ca46f0807b003a09b412f824b068a0c94193809709f213ac0548a731dee0622054c327064a079a04bc2c30192025c2ad8f0b02da06140e08a24812f)) (q (ReplayFast.packedGroup 6 0x3e668586c11a22006407c80a9002503e63608d11003201a42ec40e1803a2ad2003c007115102de0038efc8163001c7d140af800e3dba056c007079102ae00383828147001c316409b800e10ea04ac0070ddd021e003879a810b001c1874083a0460192040c2791e8d01ee025845e805b1a3c34b83930fa100ae1e88064802f02dc00c400b8cd62832004c3c100563f0a003c007008a002c4748081010e00b445a92410ec649e40038b2901c2199c3ac89530146002405680170b6a3adc42c4017810e001c01688b524821d8c0c389be8017005c0058085010e00b4003866319d617b407087f707c21f843b98083252e315c81682ad0c261574456889f0bbe1192005c085010e00b4003866319d603843ac80830b8a002405780ad12a6002c59440178106001c00b85e10bbe235c2da88e2802f006407087f7005a222443d852b18e217b4003807b11ae16d42dc88e3002e22f203dc083000e1604112849700f603e40f880e10fc2001c92180830176230c92b84f30032095c0bc40838026001a016c007012a026c05e801d005a21e443088631106001c041808701561d94372813f06e2012c10e8836805b001c04a809b017a0074084813f000e00b433192970026161c08680b111ae228c3b1876705b20d843ad87fd0d4203d42f68d7f12fd043600380850106021c1b8804b03ea045c444883f030e1cf413b402d800e021404389bf005a23a2084c7e101c300743b080e1118622ac43740e18ec214a443488ab117d02c649488788157021404380b081370c6c04a402d805a012a04ac8f10a5223da044cb1b18ad020600e8882805b07d408b4007835e001c00c40278226083a005c1c70209001e0e580a3000e02ac0428089010e1554354809b0c420d240a2838b1962002c142802d230e06440c6911f23420384903857307a6056401381c521261c641fd86f7088247fa016c6210d52078c3108145069232c4142838b010a021c01680810a2215140a0913b230a021c0428e190c0e46248c584bf080614a449540818d521884040818d03cd0206354856e801718840a2838b05f6020c043800b0c1620343c780810a2614445ec87ef21e6040486584c111f625fc46389931316261c1a985ef04b5020640686a903c5002e31081450d520204005856b0c3e06ca005c0830112068408683490c420514658828304fe43dc134810921fa44040418089220a002c0f590e88017155404480830016025487041098cb604241b686730615002e00580090112020c0e98567002a440c88383dd1a7906861a486210012021404181bd034243640e981eb21a607a400a8f3f21ba437c1b590d683d3188435481e78ad64da46c484a10a2d078ea3b8ede837b188435e85130c421aa40a2838b0ba607ac1c08427074616cc09f41458106021c3228145037a3be20a2c64516d206341338645257202240438f451f8e1e343c48fce8137072c00e809a81c31aa40c6884701c21c8204dc7850662026c21781e2813720140a28113013614a445f41458106021c4058801100e22ac3b286e5102605144118069104d078e47b881b1296230c45587630eb61634190889683970cb40d741bd99664aa20d9c2fb071606cc489895b0b6e25aa0d9c529121a24d42db893c835f25c42948942813708a4455402f89ce04b401740918b6a06ba047c08f012202fc04d41af803a170a0adc15b0b6a06bc23a415b82b604b472a41af825a39720d1c199003a03340898e3521ce38da0ccca991522064e2da8064807b0d2401e418b803a0cca019c033009505e60bc8a16830f49e41018eae82f314a450c417386c23d4a0b4c6671ec5058e2e28012826b06bc5774133826604d20a3c3d3031504be336812e82871cec24b824b04e504f61a98172824b080c774411b8642041e022838c81f71d8418e40f186c201d205ac68d0095029600c806980d203ec190804c80d3029435585730cba179403480b506861a1c0b580f1005a1aac052847d08f60134791842f0516146c0a08193070a07d4122817903c6090431385ed023614a4083411b93e628ac53984251409041e5148a6113e2109450140fd8a52299207cd0490b3901a607c80a500d103e607c80fb814a0ae207cc0fb0bca1aac07c80bf0aa503ee217804c81f336bca34869a814b179435580a50ace000428540a58d5615ac23e804d0bca03ec07886ab0d8211ec07c80a50c1a189a07dc5e501e21aac74891270a16323a07cc6ab0c8e49fa078c0f10d5644740a140f1a23a179440480f90b0203c207cd11d0f5e0892078c5e5071103ae00e89fe808f011c07d40e9887e0684071857081bf386400c40d3833227ca066cbb7177d02e61ac8f1c816f15540e24027806e009a024c43904c100c607c804902d200c2038c2d501a64a1a018c01d0249009e03886d50e2626b200cc0b905a6007405b8019006207cc06681631d6e1d2c9ce874d0ee61d3c923826903460b546dd802706b23ba4949842524ee40b47fe88ab055e0acc0d6844d04f50336000801d016e00c40f980b905a60b5400c80df019a0ad415986790bca3c240748de10026012c07381f51b7601343708d291cc23e4c07886c481d3006401881f301720b4c06f80cd056a19e441c8019006207cc05c82d301be033415a86790bca0ab435386270bda007405b81f5084a36ea06fc03103e6) (q (ReplayFast.packedGroup 6 0x198c00985c5055e0acc01c802b018a2fa43fb826b023100ae111801304a634dc2e18cc51d1e161c03c85ed1a4600ac72c874b09c61b241bf403987d6134c10a844d0bf606b43918086806b311c69b8035002500de33e80d91ffa1d8c0fa875b1e92047201ac6630b8a3a3c2c3802d0062036410f81850ec61d9c3b0875b0ffa1dcc7a381690d424a8c07a837d0536053c079844d015500c62e2824b0bae17b45f487ab07d500b63318f1d06b62ca4499844d03be0962015c5c31cb2311c0cb8188802b196c0158015005a00c403e8edb00e60192018c035006d00b600a81010d2a1a3c313802d002a00ac32e86410c7a196c01b807d00623cdc11f85ab034500de00a802b0cba190431e865b006d00b600a802b0cba190431e865b005a00d401bc315047e16aa01ac015020236aa016c01502021a3c34a86271eaa04047f08015205600ac32e863d0cb6190c30984cf1db6019403e815b15310056015823f002a190431e865b0b5e019200ac02b005a06ec0bb8015006e00ac036865d0cbe011411780351c622a5c5dd8c4b022605943848f12806f00dc2f68f81005600b40bb80e50cba196c34a8001002601143e88039008e065479b8311045a068a023c37702023f8414e8f0c807300ac1228fa4806f0054015802d02ee00d632e863d0cbe190c11784c908210056015802d02ee03942f681010cba1a3c32d86950a5600541ea80190026159c317822d00e60c5200ac02b005a05dc32e865f002a08bc221401582021a5c34a802b005a09140728015051e05dc32e865f1fc23e947e5826b045e2c82016c02d006a054429585ed0cba00a401b83d50b76004c2dc81370bfa3a7201bc4e3027500d6015802d005200d40ba8f3709de19742dd80130b7238b42fe8e28806b00ac34b865f008d00b6015802d02e205d4542402da59e0404022802c805700ac0ab81d100560404887402b805600d42008028806b19741e98035224200ac01a8edd07d23b8201ac02b07ee051a015c15707fe00ac01b8035203500de0ce815c806b00ac77081011fc201647d28039014e4032015c001020201bc029802b00d6033c7bf80a101a23f92015c1010d2e1a5402c80351fce0a3c0ab80e30cba1e04029806f07a60004320863d0cb600dc01c8cf3014e1b5438980b3018640440bf8d531f0e0264407816f08ee16a401540b381c606547c38d530186404201bc0e307a6000432f8f9f014e00dc78f9111032a05247bb86250daa1c4c0618d531f4d00d6029806f00b2055c063806b01663e7c7798035014d02ce1e9803919e61b449c680a703923c0a035c05902023f5c1498f9880a701bc02c815707a60004080865d0166038c0ce8053200a3e847ed83bf007233cc1ca86cf25ee0a940359020816701bc02c815707a6031c080815d1f423f6c78380b31d0e07220aec65d0d2e0e6c0ae406f8cba1a5c0378ed9073606740aec1830c5620ec3c581a480df0574000806f02ae3b5402c8ec502023b341e98eb503921b7c9b18ac683232c842da8b3082bb3b5477086410c7a196c34a8643089e114c2288ed90baa3b942648515002612ec72441578cba00a40ab8ee1201a0f6c00d8ffe82af00a432e81571daa0f5c8904157805219741f783e4829b0eac71e40d1820203440638fd7032a12ec09d8f26818f040406880c71df50166320863d0cb608dc2d78065029a08dc31e864100b216bc0c180130c821a540ec85d482a31a3c2b78018829b0ffc0c8802907e20fb4770414787ce4022080c151020200a432e86410c7a196c0a68ffb07e23b5411e85af028d0546080802907c60f647ff814d9536040600081af0366091c0cc81a1029a3b040ab810102a1055e123814d03663b040d7819903423e240d881519d76054c770414d835e06cc0cc81a102a205340d88f3d02aa3e3a0a6c6971e36067c0a681011e7905460d781b30332068434b815102ae05740cf81011e2905760d781b3033205740a881a11eaa06c634b865f020206c20ccc65b064608ec32e86410c7a1a5402280130fa20b2c1648199045a16aa0d9c23b0c8218f42d7865b00ca06bc32d838f008a062a0d7c07d035e006423b8400835f006416381d706560b0416841a18342190431e823b0b5d068600081a10cba196c18a87d300310686123800103420b1c00c41a1805219740d0801b0321068632e865b028d06460148ed307ce3fea06fc66906c24a0a014c7bf01be00a20c6c35905aa0bb43a6812f8ee604bc1be41598e160df20a2c35b0dd22fa2097c3590eb21dcc3fb92770dd604bc1bd887b18e20aa406a853b000d046e15a8622820f3dd4803909e811b0d6410b4029871a004c014810706e500a608d804d028a15940ac82b5071a0074014804b03ea023420a827482b30e3400e81450052159402581f504262aac57584250c263ba20a2c019039a336c29480f8828319ac1b0812110a104fe10c804a8183061411080c112a5047e7578f971795035e08f80d6813706dc04d40ad98e221ec226835905aa1dbc3aa86cb06f60df4757927701aa06b4056410d8a96381a084c0f9021a042208bc24b1a8d043602280f882130c8468840f981f2042468840f981f22f9402581f5003a2d7c16a8cef1a52061c2918eaf0ff234143a58d0b0e9e344c00c84811a06022c07a40f99a12042468880f90b6a343a084c0df1a15) (ReplayFast.packedGroup 6 0xaa406a8063020900fe1ac80130b8a199c16c80670eb6254c1838795016a00fc00593df0ebe0aa43b387610ffa1dcc9518c57089a01ba05ac66700ce1d6c4a987e305b24a5c77b809306b21d6c18385030a0a24cc098877d01aa054c0f2845b25de3fc2033c3590ec61fe4033833b2546140c01c406780260d643b187750ff20cec7d7837d254603140bd824b037614ac2f685170032194c03385d70d221a64074409385b20d644a983070126315c1be80d50536054c22d87190e2e4edc97e842d10aa04d400685a11475024e16c87730ee21d849238189012604ca017c019002617140178359016a00fc0bd90f101c24a8c29585170ca6171406f85ed01c6092c2eb8691092e0d6407092a30a56006414885b512f61042071c6131651038633387f70ff21ff43b0875b0ede3cac2a140df85b20d6433386a102360fac3fb877f15a102d6009802f06b2199c05a86a1017216d43fc82b503ee00740648187155102d62f68613126614ac3b68ff90b6a07dc84580b4807f002c9ef87610ee6184c62b402f8b6a1b3401f834d0032199c02580c903ea037c0da817b21e21ae401780ed1e560ad43ba84150fc603ac34083270f31037e3b18761030e1dcc79580e081af0c6c15f818e811317bc1bd8f1d0ee61ddc31887c10d8e082201ec0890d69005600a803c81a3005418440c7802a11ba061c015087902ce00a8818815b005432c40518cda13da024c0290b72001e0248029016600742558149015a21dc5a08bbb172a0d642778ebd02da0cd47c087e10fbe1fac29581ad089a1d84923876f1faa035414f80071e2214bc5d18039078601445ab40ad802a02b40a4801304a6030c2778019184238c45828c9b039e031c3b981231e5610f471640c78e9a1d84090837f24821a4c1358f6d0add030e12980130b8a029c3f087df0fd61d343b0874f0ede0dfc692804105d20304625848b17a903061be837b01aa199c0b48f47079a06a414d80c1198e3bdc3db8335016f113400340ad80261a142f1834904a602dc05387e10fbe1fac3a68761248e1dbc1bf837b03ea0ab4147824b01b22f540568cc6816f0054277801908de446a059c04900520c4c05480ab803a07e2054c0a70fbe1d3c3f0874d016202ac0548c2102960422055c0a70fd61f7c9238a0b015a28ca024c02900920cac05e80ab0163312c54b81ef1c6102ae05e80ab015f0c5c53440ab817a0c4c05580bd049d02ae05e80a70fc21f7c3a792470ec213f400c85550156308416a8093193502ae05e80a9814e1f843a68230814f4a5c11940a18a4200e2024c325009202f401485bb1771012600a801900261a142ef8462807300e419680490b09021e16c80f0809300745c88049066200e2024c049014e0062024c0191c2a012410d80390d52021c0508dd6814f386401c40a385aa0d6436240a180fa3e6a043c0fd14a901ce06a80b080930c8401ccdd700e6117c00980a7007209a404380491cd90266156806c8093117c009803904d20e1c0394039814e00e465780a1014500e605180a7009200e405080988093029c22f80490192347a051c0a708be004c0398087162500e601c80a708be2c540648e6c80730d4c16b80a708be028c0098073139a092c80a8ffd0ece1d840fa87fd0ee6012c1f080c518ae40b45898c35089a06b405b8038814f0054039845f00261a1400c846f014e0e1c58a40a7802a01cc22f80130d0a177c00c816b014e11bc1c38baa814f029c22f8049002601cc00c86ab0bbe198c0fe85b9028a00a40548d20814f117c02480a3002601cc00c86850bbe05ac3558bd118ce2d4c03e8eb68147011422f40a18192117a04cc01d175101ee0b1853080e7117c00987cb08be01cc00e8049008a16d468f8c351752375c736866705aa0d642c3807b16260ad4795808101721dd43b882230bda1f8c3ad92471a461a0407a8e4680f7117c02280730b6a30d400e8ba90092347c6eb835905aa09a40238cae80e701242c287c900f607d422f80730132375c05082b5008a0d6c5e840a188be03240228abe813300740228b3e80e7375c22f80c9003a0d64039899d175a2c5c0c381250eea1fe4159837d18e221ec0d6844d015e1c4c1018e611a52054c2ae845a80e70d6422f866701920074039812515623cac05c804b0ee617b40fa814280e7117c064801d056a2ac40c387f90c2631c2024c049013202847348099009201cc18d8c3480e707540248099195e00745d4845f1bae198c1a1836102421d643f087f71e8e05a4340868302e639b4111812700e614ac2f687ed1c8d02860248dcd013301fc22f4049881e073400c4033809600cc073820b0091024e33583610d06037c9ef86a101260c1a043c58101ad020e2f6808280fb0d643a5874d248e1dcc0ac887a80f30eb401440738cd212f4351406f81aa17ec031c7310e4602540518063060501b62ef897880b3198c1a982d700b20bb4035c74b0e9a491c3b984890d41016628484ad1841014e1ad861317d1011e33185c5006a34cc2c3803904461dfc11580d91a2e1d8c3b387e30eb61ff407a868080733d1c1f587590bda03ea01ac0350efe3d1c1f5875b0c264a6a01ac0d916521d9c30987fd018900ae12980130b8633140cb802b163a178c01a402b988e170c69b82530cc600e478e802b010100e61298d370b8633146238197136e)))) (q (q (ReplayFast.packedGroup 6 0x16c00e8047006a01dc017806d009a015a03bc0590032148c05480c680db00ac0068269014a008c0fe8ffd06b6006404c8076808f02dc0238019018e14840544047808e02f4052802300f600641d78079018601fc0898e730ea21cfc03682ad06b6004a036c06d1dae00cc2f688410025011e1d381f51b96008c1d7804681870e9c03481db0185032e00e80a0812714a401640458a520112029c99f00c900fe01f80450096024c1248052819314a401740c58bde0f049628fde814f029c18d818e816b00b4294802a814f02d411d838f0dce1abc3ee80a70b59030e03c80228183003405fc529002502f62948234817714a402940b98a5200fa05bc01d013902d61968064805313c40144039884600e2058c545007102ae24d803881531a1c01c40a7817e089a050c035013b14a4025409786b204ba02dc0450a52016a007c2d705aa003a049c04b008f07f411a4033806614a4023409186e20192000c001067d020e000814c8047000401140818002020a03fc00106450196000806480f700040e040578002015a03bc001047101be00080ee80d700041214067800240ea031c0011289016e0008d1080b300046dc40538002305a025c001171501260008dc6808f00046fc4045800233fa01fc0011bf500de000893e806b00045ce4033800238f2018c001185100be0008b0a805b00046ff402b80023912009c0011925003e0008bdc801b000465040059c82000600280c900010016002800f015e003c36680310cc6003403b800f03ed003600c800d000209a4018800f1936098c16b80450092004c61086c3008e38b2006c01901ae0002002c001019201140028031065600ac006800f1a520a1a015c001069200640e7832b0026171400281490062003c01580a70fc21f7c3f5874d0ec21d3c3b782531a4a048408a82e917aa0304635402b86560014006c4d90a5212b4018800f03ee303c3028cf6800f035414f80b6800b00040648005001e011400340058656003c00080c91c6209a40188d0900321b0c71680451842004c16a83590b8a00d464d40018032000400981cd0002004c02581f5008a0034002803100ce016c2958529023e10d4380400d800a00040188045009607d40068bdf1a5213640098cab199a1204019400d800201140258219041607d4018801d1f2e1d543f58013223a00ac340800d0ce2034432b81030e1d00ae0008013223a178400284ef09b200a42148033059e1ae2002c045000a00040348e431856004c01981cd005e0422002c001000a04240e68012800b004c000866300d200c4002804b03ea01146138053179900160188069030e0d643b187f918e217b424b824b2482012c0fa802d193d0006018800f00022c1471880371a1201140248c2100260b541ac8019005638b415a8f2b126600143ba402b812e030a000c0450062003c01b8001005602a42798179141600fc519402b8002011401b8049003200c40078ff700562f54623805917d900ae00c804500923fdc0008045001e00dc00e802b0a4200e4294802f19ed0006022800f006e094c024801900622c840588c4b1a7605247fb8e9d056a3cac0408775005e000201bc0450032063c00c80450092003c16480cb01fe093a018c01d0dba006400e807b003a00c42e1803700c607340848045167600bc5c8406380c60282033c0c90065018e00e81630a62018c2f680370096125c064850080c700dc00c801d00c614ac0b18531039a15141ea804509b22cf409c803f16a1018e00e807b00b704fc05d820b009500de00e800f03f100c6007801900d202aa016c66300d63aba007c00f04d2163c33e8045009202f400980190d0a178c063805b0b6a02449398feb182a37f467e858724e20d6416a85c5005a00c4156803680b714a402d8045001e004c00c8685018e02f42c780f90b6a0d7401f8e4280b7003c00980190d0a031c29485b5193d00ee24080388023145401c400f80fe011401d8011001e016c0fe85b5032e3fac175874b0e9e4e740318c5b1bfa335c1a6924112a60c1c0da852301ee2152031c03b00220064007805b0b6a3fac0fe819705d61d543f586810e961d3c2c7855500c60d7401f87d880c714a429087d90126305202dc00f012100ee00785b502f9004601d80450021005e158834e8023003c2c785b503222b4c01f8ac4801f01142c7867d009200647fb818a801b011419b40018002088c009800d0bbe070c00c400d8072199c3f18681002619f4205800d0022003c2c3822b00b6136400e8ba280231d6c93c92870216427c0938521003229a40e78a84801b19f4106800d06e9003e00e80cc801b161c11540058cce1f8c94b875b24f200fc1ac8ef70026171493b8307036e12f4006837d0ee61dc43bc873b248e0314226800f09e6053c0aa8129250e0014008898309fe12643d2853e800b11341548085085a1c94394872d27024e34378871b0e62097429f85fb020a148c27f85b50c221df406d857d000a02741028272801f113415484bd036e003a006c7e3252e199c1ac875b060e06dc93b815300c602e406a800d1fe21ca43898016801b00342d040638fc64a5c33383590eb60c1c0a984bd036e49dc77b80130b8a0aa422680631faa1dc4007c00f0a7e1e9499693b70529003e22682a9097a06dc27f877d130609f42da800f085a15f43964063889a) (ReplayFast.packedGroup 5 0x1d2c3cf874f05aa01f401a8661009a04b402a86eb00a213140af816106aa11240df8002809b006400786b8806300c401a404b88fa23e42004049805a011e0078018800f028c7c98e61084a3ba40d68061000d011661181131685010e0198ff4808300c401a803f80660062000c2fb000100f602f8000800b0014045403b8c42000201cce19000100de7638000806b49fc00040338d520002018c66f000100be0028be2805b001409c402b800a0422011c00519f1005e0028a2880270014483401186620002007c42f00010036002836e80170c8400040098cd20432000c001000b029c00c4001816a007400580090192030402380010066005435885e3011e002402d80050a46019418f83530142003c3b987f70019003e2f183490ec2048406c81d3049608b4822400d8b0e0d4c2f1868518ae40b415681bb001a077405880ab013e004401c80b280130004019868500b6002c023800500b2012c0098063046a0d4c1a485e3002a1ac42908009037604843b987f718ae0ab403286770b0e003418f80b10156077400880ad013e00e4170400d80de3cbc334876880130d4c00b400180b6002c0008009001a012c00982350a420d4c1a48019001e005e3ab804302f6042c089841300fd003e1a981bb02421fdc1e080650cd200ec024400d8a5200260078023000217bc02d800b006a003402c802f00ce0d242918019032600ec03786690011003e02d800b0002003c01a800d00b200bc03382d7069217a404482ad022e013a007c00b0a52024411a400b80b6000415a80cb01820d4c16b835b00ea07d40fe80330dfa008a000c047000100160658047001e0304035800b000a00ac08480310cd600642aa80170692014c01682ad056e00f412580370066020c0a081bb1f8500f680a8ffd0ec61d84020875b0ee6427c1e7902c806f178c3de8081078d00b67648b291d2a00cc125818100c9005e0178249010e3c64026400b808e02e402380cb0182002c05d804505ce024c3358529046a00fc04381a70236008c019824b0bc20202005c04500d6011c06080cb001e02e405d834900321494294802d006e014c0858113021e01fc0e78413024205ec3ac87730fee025c01e800b213e005c43d82b70be6026a029c66b069209a41a880430e9606ec3a7939d0282150a026c02303ea00cc2f08052808f0064026804700ee00ba023c04d0056007401a806900461aac02d804703fa0034100835b00660ab40b38064809b007404e805b008e01343a8874b0e6e491c9ce80bf00d2008c29485210152031c016823503fa08042ca80330bbe04f2026c0bf00d2008c7cb81fd0a4202a406380bc808f)) (q (ReplayFast.packedGroup 4 0x29b40838025018a112c20680f303c1005e0158529002d004e40e8003803a002c0028013003200cc0188003022638e2009c019000a000c089802b0066003c01c804505aa02340864003803a000c002c01900721cca001c00b000a000c0158529005d001600c8005000614a400580391821001602380130006002c6138c1b0cd200145e6821f06a2092c3a5874d248e1dcc35083c100ba17b46128c23208a2af2009c00300161082001c2d5000600ac0248013008e00b4096866d0926136c1da87050eb21e840af81610dd6014426184c5035a033c1538449012a1cac29085250a810126001802b00921d2c7cd40498cd6000c01582d50e9e1e7c0248019001e00b409686eb00a2124c1da84c306d20d9c4c187050a76057c0b080cf01090126001802b09b60122001d2870e961d343a787730006013c001804d09b60064294800f1b91013e84f835901b9000e001804da50e1d2c3a78019001e0134096858d213e328a026c0190aaa4a1c3a687730e961d3c9238e0f1c16251c84f80710cd621ec63887cd006a04ac29b84ff0552260c0424003a50e1d4c3ae874b0e9e0b5429080190a4a003c00184b30c66124c1e686b9006b4a1c3a687730e961d3c923909f00e221ec638835902561134154837b00e60df2001c4a7003200cc94387530e0e) (q (ReplayFast.packedGroup 3 0x1c088800d13662a440098c42801b06e400d800702220d6403c8011001a487c01488528027044c01385210025005601f80148027063401a4007803200ac01c85290045000e05280018022000c00f80130032155400b8003003a034c000800b004a07d400389e5056a0d6c0bc40258016000c01280170026000437e802d08663f440cd402d835629b2000c025003240643268000802f000c00b40258026000c00e80d30016005c00c800f003e02bc2aa802514a2280c529881105aa0d643358493012e3c643eb89e70aee00ec52d40258aaa14a4502881714c60b541ac866b000e025c78c81ff0e9a1f044f492870076) (ReplayFast.packedGroup 2 0x70082000c2a48019000200dc23e800b0012010c57c804b100617b40dd8fc302622f5a001c01d000601040068005002229aa002c00d1c7238a400380050016308c01085ed002600f458381fd1cc20064096800f0219004e0038e3918460d6471480051c6a100c78c8015160d00360058011000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35439 : (runProg 6 (evenMask 217) (s35439,get4 s35439 0) p35439).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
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
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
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
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3397 := (m.bitC 7 4 (by decide))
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
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4005 := (m.poolC true [11, 37] [2] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4009 := (m.poolC true [11, 41] [2] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [2] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [2] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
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
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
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
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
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
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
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
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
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
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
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
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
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
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  intro h28 h30 h46 h51 h52 h64 h78 h79 h84 h87 h92 h93 h99 h102 h106 h108 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have good : Claims4 f s35439 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3983,(R Z6616 u108 108),(R u1 Z5 1)⟩,⟨(R Z885 u20 20),Z4801,(R Z7667 u99 99),(R Z885 u20 20)⟩,⟨(R (R (R Z1869 u99 99) u108 108) u116 116),Z5451,(R (R (R Z1869 u99 99) u108 108) u116 116),(R (R (R Z1869 u99 99) u108 108) u116 116)⟩,⟨Z2857,(R Z5753 u106 106),Z2857,Z2857⟩⟩,⟨⟨Z194,Z4308,(R Z6802 u108 108),Z194⟩,⟨Z1108,(R Z4875 u127 127),Z1108,Z1108⟩,⟨Z2075,(R (R Z5531 u93 93) u127 127),Z2075,Z2075⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z5842 u127 127),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4452 u51 51),(R Z7016 u99 99),(R u65 Z424 65)⟩,⟨Z1361,(R Z5268 u106 106),Z1361,Z1361⟩,⟨(R u46 Z2297 46),(R (R Z5607 u102 102) u127 127),(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3427,Z6072,Z3427,Z3427⟩⟩,⟨⟨(R Z621 u14 14),(R Z4602 u51 51),Z7314,(R Z621 u14 14)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5366 u102 102),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2538 121),(R Z5686 u127 127),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3642,Z6308,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4022,Z6670,(R u65 Z26 65)⟩,⟨Z915,(R Z4823 u93 93),(R Z7776 u99 99),Z915⟩,⟨Z1911,(R Z5467 u106 106),Z1911,Z1911⟩,⟨Z2920,(R Z5770 u106 106),Z2920,Z2920⟩⟩,⟨⟨(R Z296 u102 102),Z4345,Z6848,(R Z296 u102 102)⟩,⟨(R u7 Z1141 7),Z4899,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2126 121),(R (R Z5549 u93 93) u106 106),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z5863 u51 51),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u78 Z478 78),Z4508,(R Z7114 u108 108),(R u78 Z478 78)⟩,⟨(R u92 (R u84 Z1429 84) 92),(R Z5302 u127 127),(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,⟨(R u62 (R u46 Z2354 46) 62),(R Z5627 u51 51),(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3491,Z6116,Z3491,Z3491⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),Z4644,Z7428,(R (R u78 Z702 78) u110 110)⟩,⟨(R u65 Z1703 65),Z5383,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2611,Z5703,Z2611,Z2611⟩,⟨Z3718,Z6378,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4200 u93 93),Z6739,(R u1 Z43 1)⟩,⟨(R u92 (R u84 Z1007 84) 92),(R Z4839 u106 106),(R u92 (R u84 Z1007 84) 92),(R u92 (R u84 Z1007 84) 92)⟩,⟨(R u7 Z1987 7),(R Z5493 u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2951 121),(R Z5786 u106 106),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4380 u93 93) u102 102),Z6871,(R u71 Z329 71)⟩,⟨(R u84 Z1220 84),Z5216,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2207,(R (R Z5572 u51 51) u93 93),Z2207,Z2207⟩,⟨Z3325,Z5970,Z3325,Z3325⟩⟩,⟨⟨(R Z541 u79 79),(R Z4546 u102 102),Z7185,(R Z541 u79 79)⟩,⟨(R Z1473 u61 61),Z5321,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2425,(R Z5645 u51 51),Z2425,Z2425⟩,⟨Z3545,Z6180,Z3545,Z3545⟩⟩,⟨⟨Z777,(R Z4696 u51 51),(R Z7518 u108 108),Z777⟩,⟨(R (R Z1764 u102 102) u106 106),(R (R Z5411 u51 51) u127 127),(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨(R u52 (R (R Z2691 u20 20) u51 51) 52),(R (R Z5720 u51 51) u102 102),(R u52 (R (R Z2691 u20 20) u51 51) 52),(R u52 (R (R Z2691 u20 20) u51 51) 52)⟩,⟨Z3803,Z6460,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4255,Z6766,(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1070 u87 87) u93 93),(R (R Z4858 u102 102) u127 127),(R (R Z1070 u87 87) u93 93),(R (R Z1070 u87 87) u93 93)⟩,⟨Z2032,(R (R Z5510 u93 93) u102 102),Z2032,Z2032⟩,⟨Z3018,Z5812,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z363 71),(R Z4408 u93 93),Z6940,(R u71 Z363 71)⟩,⟨(R u121 Z1276 121),(R Z5247 u102 102),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2249,Z5590,Z2249,Z2249⟩,⟨Z3378,(R Z6014 u108 108),Z3378,Z3378⟩⟩,⟨⟨(R Z570 u28 28),(R (R Z4570 u51 51) u106 106),Z7259,(R Z570 u28 28)⟩,⟨Z1566,Z5343,Z1566,Z1566⟩,⟨(R u46 Z2467 46),(R Z5663 u106 106),(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3591,Z6248,Z3591,Z3591⟩⟩,⟨⟨(R u1 Z823 1),(R Z4730 u127 127),(R Z7612 u99 99),(R u1 Z823 1)⟩,⟨Z1825,Z5431,Z1825,Z1825⟩,⟨(R u126 Z2803 126),(R Z5736 u102 102),(R u126 Z2803 126),(R u126 Z2803 126)⟩,⟨Z3859,(R Z6518 u108 108),Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z3996 u93 93),(R Z6634 u99 99),(R u1 Z13 1)⟩,⟨(R u84 Z892 84),Z4806,Z7675,(R u84 Z892 84)⟩,⟨Z1874,(R Z5455 u102 102),Z1874,Z1874⟩,⟨(R (R Z2875 u87 87) u127 127),(R Z5757 u106 106),(R (R Z2875 u87 87) u127 127),(R (R Z2875 u87 87) u127 127)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4315 u93 93),Z6812,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1118,Z4883,Z1118,Z1118⟩,⟨(R Z2079 u102 102),(R (R Z5535 u93 93) u102 102),(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨(R u126 Z3195 126),Z5850,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4468 u127 127),Z7038,(R u65 Z431 65)⟩,⟨(R Z1365 u28 28),(R Z5274 u106 106),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2308,(R Z5611 u106 106),Z2308,Z2308⟩,⟨Z3439,Z6080,Z3439,Z3439⟩⟩,⟨⟨(R (R Z651 u79 79) u93 93),Z4610,(R Z7339 u108 108),(R (R Z651 u79 79) u93 93)⟩,⟨(R u92 Z1639 92),(R Z5370 u102 102),(R u92 Z1639 92),(R u92 Z1639 92)⟩,⟨(R u121 Z2547 121),Z5690,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3649,(R Z6324 u99 99),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4041,Z6688,(R u65 Z30 65)⟩,⟨(R (R Z941 u20 20) u51 51),(R Z4827 u102 102),(R Z7783 u108 108),(R (R Z941 u20 20) u51 51)⟩,⟨(R Z1921 u102 102),(R Z5471 u106 106),(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨(R Z2927 u116 116),(R (R Z5774 u51 51) u106 106),(R Z2927 u116 116),(R Z2927 u116 116)⟩⟩,⟨⟨(R u7 Z306 7),Z4354,Z6853,(R u7 Z306 7)⟩,⟨(R u7 Z1148 7),(R Z5194 u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u46 Z2143 46),(R Z5553 u93 93),(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨(R u126 Z3302 126),(R (R Z5867 u51 51) u127 127),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z496,(R Z4518 u102 102),(R Z7141 u108 108),Z496⟩,⟨(R u92 (R u84 Z1435 84) 92),Z5307,(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,⟨(R u62 (R u46 Z2365 46) 62),(R Z5631 u127 127),(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3503,Z6128,Z3503,Z3503⟩⟩,⟨⟨(R u7 Z710 7),Z4660,(R Z7468 u99 99),(R u7 Z710 7)⟩,⟨Z1723,Z5391,Z1723,Z1723⟩,⟨(R (R Z2660 u99 99) u116 116),(R Z5707 u127 127),(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩,⟨Z3755,Z6392,Z3755,Z3755⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4211 u102 102),(R Z6744 u108 108),(R u65 Z63 65)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z4844 u51 51),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u7 Z1995 7),Z5497,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2956 121),Z5794,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4388 u93 93),Z6895,(R u7 Z336 7)⟩,⟨(R u84 Z1225 84),(R Z5221 u127 127),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R (R Z2236 u99 99) u108 108),(R (R Z5577 u51 51) u93 93),(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,⟨Z3337,Z5980,Z3337,Z3337⟩⟩,⟨⟨Z546,(R Z4554 u106 106),Z7199,Z546⟩,⟨(R u126 (R u78 Z1546 78) 126),(R Z5327 u93 93),(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨Z2432,Z5650,Z2432,Z2432⟩,⟨Z3550,Z6200,Z3550,Z3550⟩⟩,⟨⟨Z783,(R Z4704 u51 51),Z7540,Z783⟩,⟨Z1787,(R Z5419 u93 93),Z1787,Z1787⟩,⟨(R (R Z2740 u54 54) u61 61),(R (R Z5724 u102 102) u127 127),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3824,Z6476,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4271 u102 102),(R Z6772 u99 99),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1076,(R Z4862 u106 106),Z1076,Z1076⟩,⟨Z2042,(R Z5514 u93 93),Z2042,Z2042⟩,⟨(R u57 Z3030 57),Z5817,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4419 u93 93) u127 127),Z6965,(R u71 Z367 71)⟩,⟨Z1296,(R Z5253 u51 51),Z1296,Z1296⟩,⟨Z2253,Z5595,Z2253,Z2253⟩,⟨Z3385,Z6028,Z3385,Z3385⟩⟩,⟨⟨Z574,(R Z4578 u106 106),(R Z7268 u108 108),Z574⟩,⟨Z1572,Z5348,Z1572,Z1572⟩,⟨Z2500,(R (R Z5667 u51 51) u106 106),Z2500,Z2500⟩,⟨Z3608,(R Z6268 u99 99),Z3608,Z3608⟩⟩,⟨⟨(R u65 Z845 65),(R Z4774 u106 106),(R Z7619 u108 108),(R u65 Z845 65)⟩,⟨Z1829,Z5435,Z1829,Z1829⟩,⟨(R u126 Z2816 126),(R Z5740 u102 102),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3863,Z6532,Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4005 u102 102),(R Z6642 u99 99),(R u1 Z17 1)⟩,⟨(R u84 Z902 84),Z4811,Z7702,(R u84 Z902 84)⟩,⟨Z1883,(R (R Z5459 u51 51) u102 102),Z1883,Z1883⟩,⟨(R u52 Z2884 52),(R Z5761 u106 106),(R u52 Z2884 52),(R u52 Z2884 52)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4326 u102 102),(R Z6822 u99 99),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1125,(R Z4889 u51 51),Z1125,Z1125⟩,⟨Z2083,(R (R Z5539 u93 93) u102 102),Z2083,Z2083⟩,⟨(R u126 Z3201 126),(R Z5855 u51 51),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z454,(R Z4474 u106 106),(R Z7049 u108 108),Z454⟩,⟨(R u92 Z1373 92),Z5283,(R u92 Z1373 92),(R u92 Z1373 92)⟩,⟨Z2336,(R Z5615 u106 106),Z2336,Z2336⟩,⟨Z3446,Z6092,Z3446,Z3446⟩⟩,⟨⟨(R u78 Z683 78),(R Z4618 u127 127),Z7364,(R u78 Z683 78)⟩,⟨(R u92 Z1651 92),(R Z5374 u106 106),(R u92 Z1651 92),(R u92 Z1651 92)⟩,⟨(R u52 Z2564 52),Z5694,(R u52 Z2564 52),(R u52 Z2564 52)⟩,⟨Z3666,Z6340,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4046 u127 127),Z6714,(R u65 Z34 65)⟩,⟨(R u84 Z952 84),Z4831,(R Z7798 u99 99),(R u84 Z952 84)⟩,⟨(R u46 Z1926 46),Z5479,(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R u57 Z2939 57),(R (R Z5778 u106 106) u127 127),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z314 7),Z4362,(R Z6859 u108 108),(R u7 Z314 7)⟩,⟨Z1191,Z5200,Z1191,Z1191⟩,⟨(R u46 Z2154 46),(R (R Z5561 u51 51) u93 93),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R Z3315 u127 127),(R Z5871 u127 127),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨Z514,(R Z4526 u102 102),(R (R Z7154 u99 99) u108 108),Z514⟩,⟨(R u92 (R u84 Z1440 84) 92),(R Z5311 u127 127),(R u92 (R u84 Z1440 84) 92),(R u92 (R u84 Z1440 84) 92)⟩,⟨Z2407,(R Z5637 u127 127),Z2407,Z2407⟩,⟨Z3519,Z6146,Z3519,Z3519⟩⟩,⟨⟨(R u7 Z719 7),Z4668,Z7476,(R u7 Z719 7)⟩,⟨Z1736,(R Z5398 u51 51),Z1736,Z1736⟩,⟨(R (R Z2664 u99 99) u116 116),(R (R Z5711 u102 102) u106 106),(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩,⟨Z3774,Z6416,Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4220,Z6755,(R u65 Z67 65)⟩,⟨Z1032,(R (R Z4849 u102 102) u106 106),Z1032,Z1032⟩,⟨(R u71 Z2012 71),(R (R Z5502 u51 51) u127 127),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2960 121),Z5800,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4395 u93 93),(R Z6913 u108 108),(R u7 Z340 7)⟩,⟨(R Z1232 u87 87),(R Z5231 u93 93),(R Z1232 u87 87),(R Z1232 u87 87)⟩,⟨(R (R Z2240 u99 99) u108 108),(R Z5582 u93 93),(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,⟨Z3352,Z5996,Z3352,Z3352⟩⟩,⟨⟨Z551,(R Z4561 u106 106),(R Z7223 u108 108),Z551⟩,⟨Z1556,(R Z5331 u93 93),Z1556,Z1556⟩,⟨(R (R Z2452 u79 79) u127 127),(R Z5655 u102 102),(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3568,Z6212,Z3568,Z3568⟩⟩,⟨⟨(R u78 Z798 78),Z4716,(R Z7553 u108 108),(R u78 Z798 78)⟩,⟨(R Z1791 u51 51),(R Z5423 u93 93),(R Z1791 u51 51),(R Z1791 u51 51)⟩,⟨Z2757,(R Z5728 u102 102),Z2757,Z2757⟩,⟨Z3829,Z6492,Z3829,Z3829⟩⟩⟩,⟨⟨⟨Z163,(R Z4276 u106 106),Z6784,Z163⟩,⟨Z1088,(R Z4866 u106 106),Z1088,Z1088⟩,⟨Z2052,(R Z5518 u93 93),Z2052,Z2052⟩,⟨(R u121 Z3047 121),(R Z5829 u51 51),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z387,(R Z4427 u102 102),(R Z6978 u108 108),Z387⟩,⟨(R u92 Z1316 92),(R Z5260 u102 102),(R u92 Z1316 92),(R u92 Z1316 92)⟩,⟨Z2257,(R Z5599 u102 102),Z2257,Z2257⟩,⟨Z3397,Z6044,Z3397,Z3397⟩⟩,⟨⟨(R u92 Z580 92),(R Z4583 u106 106),Z7278,(R u92 Z580 92)⟩,⟨(R (R (R (R Z1603 u79 79) u87 87) u93 93) u127 127),Z5356,(R (R (R (R Z1603 u79 79) u87 87) u93 93) u127 127),(R (R (R (R Z1603 u79 79) u87 87) u93 93) u127 127)⟩,⟨(R Z2504 u110 110),(R (R Z5671 u106 106) u127 127),(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3614,(R Z6280 u108 108),Z3614,Z3614⟩⟩,⟨⟨(R u65 Z856 65),(R Z4788 u102 102),Z7634,(R u65 Z856 65)⟩,⟨(R u52 Z1834 52),Z5439,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨Z2828,(R (R Z5744 u51 51) u102 102),Z2828,Z2828⟩,⟨Z3875,Z6580,Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4010 u106 106),Z6656,(R u65 Z21 65)⟩,⟨(R u84 Z906 84),(R (R Z4816 u93 93) u106 106),(R Z7719 u108 108),(R u84 Z906 84)⟩,⟨Z1895,(R (R Z5463 u102 102) u127 127),Z1895,Z1895⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z5766 u106 106),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨Z270,(R Z4332 u106 106),Z6830,Z270⟩,⟨(R u7 Z1132 7),(R Z4895 u51 51),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2105,(R (R Z5544 u93 93) u106 106),Z2105,Z2105⟩,⟨(R u126 Z3208 126),(R Z5859 u127 127),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R Z462 u14 14),Z4492,(R Z7078 u108 108),(R Z462 u14 14)⟩,⟨(R u92 (R u84 Z1422 84) 92),(R Z5298 u51 51),(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,⟨(R Z2345 u110 110),Z5623,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3471,Z6108,Z3471,Z3471⟩⟩,⟨⟨(R u78 Z692 78),(R Z4632 u51 51),(R Z7384 u108 108),(R u78 Z692 78)⟩,⟨(R u1 Z1672 1),(R Z5378 u106 106),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2605,(R Z5699 u51 51),Z2605,Z2605⟩,⟨Z3701,Z6358,Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4192,Z6725,(R u1 Z38 1)⟩,⟨(R u84 Z999 84),Z4835,(R (R Z7823 u99 99) u108 108),(R u84 Z999 84)⟩,⟨Z1977,Z5484,Z1977,Z1977⟩,⟨(R u57 Z2947 57),(R (R (R Z5782 u51 51) u106 106) u127 127),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4372 u93 93),(R (R Z6865 u99 99) u108 108),(R u71 Z318 71)⟩,⟨(R Z1203 u20 20),Z5209,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2193,(R Z5566 u93 93),Z2193,Z2193⟩,⟨Z3320,Z5960,Z3320,Z3320⟩⟩,⟨⟨Z523,(R (R Z4535 u51 51) u102 102),(R Z7169 u108 108),Z523⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5316 u102 102),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2417,Z5641,Z2417,Z2417⟩,⟨Z3525,Z6168,Z3525,Z3525⟩⟩,⟨⟨(R u7 Z725 7),Z4683,Z7506,(R u7 Z725 7)⟩,⟨(R (R Z1760 u102 102) u106 106),Z5405,(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u52 Z2680 52),(R (R Z5715 u102 102) u106 106),(R u52 Z2680 52),(R u52 Z2680 52)⟩,⟨Z3783,(R Z6436 u108 108),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4240,Z6759,(R u65 Z71 65)⟩,⟨Z1046,(R (R Z4854 u51 51) u102 102),Z1046,Z1046⟩,⟨(R u71 Z2023 71),Z5506,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2964 121),Z5804,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4404 u51 51) u93 93),(R Z6925 u99 99),(R u7 Z344 7)⟩,⟨(R u57 Z1248 57),(R Z5237 u106 106),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2245,(R (R Z5586 u93 93) u127 127),Z2245,Z2245⟩,⟨Z3359,Z6006,Z3359,Z3359⟩⟩,⟨⟨Z559,(R Z4566 u106 106),(R Z7234 u108 108),Z559⟩,⟨Z1560,(R (R Z5335 u51 51) u93 93),Z1560,Z1560⟩,⟨(R u46 Z2456 46),(R Z5659 u102 102),(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3574,Z6232,Z3574,Z3574⟩⟩,⟨⟨(R Z809 u79 79),Z4722,Z7599,(R Z809 u79 79)⟩,⟨(R u52 Z1821 52),(R Z5427 u93 93),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨Z2769,(R Z5732 u102 102),Z2769,Z2769⟩,⟨Z3837,(R Z6508 u99 99),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4291,Z6790,(R u84 Z183 84)⟩,⟨Z1103,(R Z4871 u51 51),Z1103,Z1103⟩,⟨Z2062,(R (R Z5522 u93 93) u106 106),Z2062,Z2062⟩,⟨(R u121 Z3060 121),(R Z5837 u127 127),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4434,(R Z6988 u108 108),(R u65 Z415 65)⟩,⟨Z1339,(R Z5264 u102 102),Z1339,Z1339⟩,⟨Z2261,(R (R Z5603 u51 51) u102 102),Z2261,Z2261⟩,⟨Z3417,Z6056,Z3417,Z3417⟩⟩,⟨⟨(R Z594 u108 108),Z4594,Z7284,(R Z594 u108 108)⟩,⟨Z1614,(R Z5362 u127 127),Z1614,Z1614⟩,⟨(R u57 Z2524 57),Z5677,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3618,Z6296,Z3618,Z3618⟩⟩,⟨⟨Z873,Z4793,Z7654,Z873⟩,⟨(R u52 Z1838 52),(R Z5444 u106 106),(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨Z2840,(R Z5748 u102 102),Z2840,Z2840⟩,⟨Z3883,Z6600,Z3883,Z3883⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3984,Z6620,(R u1 Z6 1)⟩,⟨(R Z887 u20 20),(R Z4802 u102 102),(R (R Z7669 u99 99) u108 108),(R Z887 u20 20)⟩,⟨(R (R Z1870 u108 108) u116 116),Z5452,(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨Z2863,(R Z5754 u106 106),Z2863,Z2863⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4311 u127 127),Z6806,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1109,Z4877,Z1109,Z1109⟩,⟨Z2076,(R (R (R Z5532 u93 93) u102 102) u106 106),Z2076,Z2076⟩,⟨(R (R Z3118 u108 108) u116 116),(R Z5844 u51 51),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨(R u65 Z427 65),Z4456,Z7022,(R u65 Z427 65)⟩,⟨(R Z1362 u28 28),(R Z5270 u106 106),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u46 Z2299 46),(R Z5608 u106 106),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3428,(R Z6074 u99 99),Z3428,Z3428⟩⟩,⟨⟨(R Z623 u14 14),(R Z4603 u51 51),Z7326,(R Z623 u14 14)⟩,⟨(R u92 Z1633 92),(R Z5367 u102 102),(R u92 Z1633 92),(R u92 Z1633 92)⟩,⟨(R u121 Z2541 121),Z5687,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3644,Z6316,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4027,Z6672,(R u65 Z27 65)⟩,⟨Z917,(R Z4824 u93 93),(R (R Z7778 u99 99) u108 108),Z917⟩,⟨Z1914,(R (R Z5468 u51 51) u106 106),Z1914,Z1914⟩,⟨Z2924,(R Z5771 u106 106),Z2924,Z2924⟩⟩,⟨⟨(R u7 Z302 7),Z4347,(R Z6849 u99 99),(R u7 Z302 7)⟩,⟨(R u7 Z1143 7),(R Z4900 u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2128 121),(R (R (R Z5550 u93 93) u106 106) u127 127),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z5864 u51 51),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u78 Z483 78),(R Z4510 u127 127),Z7119,(R u78 Z483 78)⟩,⟨(R u92 Z1430 92),(R Z5304 u51 51),(R u92 Z1430 92),(R u92 Z1430 92)⟩,⟨(R u62 (R u46 Z2356 46) 62),Z5628,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3498,Z6120,Z3498,Z3498⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z4649,Z7438,(R (R u78 Z703 78) u110 110)⟩,⟨(R u65 Z1704 65),Z5384,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2612 u116 116),(R Z5704 u127 127),(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3752,Z6380,Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4204,Z6740,(R u1 Z44 1)⟩,⟨(R u84 Z1008 84),Z4840,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u7 Z1990 7),(R Z5494 u51 51),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2952 121),(R (R Z5787 u106 106) u127 127),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R (R (R u71 Z333 71) u79 79) u87 87),(R (R Z4383 u93 93) u106 106),(R Z6874 u108 108),(R (R (R u71 Z333 71) u79 79) u87 87)⟩,⟨(R u84 Z1221 84),Z5218,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2212,(R Z5573 u93 93),Z2212,Z2212⟩,⟨Z3326,Z5972,Z3326,Z3326⟩⟩,⟨⟨Z543,(R Z4547 u102 102),Z7193,Z543⟩,⟨(R u126 (R u78 Z1542 78) 126),(R Z5322 u51 51),(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨Z2427,(R (R Z5646 u51 51) u127 127),Z2427,Z2427⟩,⟨Z3546,Z6184,Z3546,Z3546⟩⟩,⟨⟨(R Z779 u14 14),(R Z4697 u51 51),(R Z7532 u99 99),(R Z779 u14 14)⟩,⟨Z1766,(R Z5414 u127 127),Z1766,Z1766⟩,⟨(R u52 (R Z2692 u20 20) 52),(R Z5721 u102 102),(R u52 (R Z2692 u20 20) 52),(R u52 (R Z2692 u20 20) 52)⟩,⟨Z3805,(R Z6468 u99 99),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4259 u93 93),Z6767,(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1073 u87 87) u93 93),(R Z4859 u106 106),(R (R Z1073 u87 87) u93 93),(R (R Z1073 u87 87) u93 93)⟩,⟨Z2035,(R (R Z5511 u93 93) u106 106),Z2035,Z2035⟩,⟨(R u57 Z3019 57),Z5814,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4411 u93 93),Z6950,(R u71 Z364 71)⟩,⟨(R u121 Z1277 121),(R Z5248 u106 106),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2250,Z5591,Z2250,Z2250⟩,⟨Z3380,(R Z6016 u108 108),Z3380,Z3380⟩⟩,⟨⟨(R Z571 u28 28),(R (R Z4571 u51 51) u106 106),(R Z7261 u108 108),(R Z571 u28 28)⟩,⟨Z1568,Z5345,Z1568,Z1568⟩,⟨Z2472,(R Z5664 u106 106),Z2472,Z2472⟩,⟨Z3593,Z6252,Z3593,Z3593⟩⟩,⟨⟨(R u1 Z825 1),(R Z4732 u127 127),(R (R Z7614 u99 99) u108 108),(R u1 Z825 1)⟩,⟨(R u52 Z1826 52),(R Z5432 u102 102),(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨(R u126 Z2807 126),(R (R Z5737 u102 102) u127 127),(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨Z3860,(R Z6520 u108 108),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3999,(R Z6636 u99 99),(R u1 Z14 1)⟩,⟨(R u84 Z894 84),Z4807,(R Z7698 u99 99),(R u84 Z894 84)⟩,⟨Z1876,(R Z5456 u102 102),Z1876,Z1876⟩,⟨(R (R Z2876 u87 87) u127 127),(R Z5758 u106 106),(R (R Z2876 u87 87) u127 127),(R (R Z2876 u87 87) u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4316 u93 93),(R Z6814 u108 108),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1121,(R Z4884 u51 51),Z1121,Z1121⟩,⟨(R Z2080 u102 102),(R (R Z5536 u93 93) u102 102),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u126 Z3197 126),(R Z5852 u127 127),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z440,(R Z4470 u102 102),Z7041,Z440⟩,⟨(R Z1366 u28 28),(R Z5275 u106 106),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2310,(R (R Z5612 u51 51) u106 106),Z2310,Z2310⟩,⟨Z3441,Z6084,Z3441,Z3441⟩⟩,⟨⟨(R u78 Z679 78),Z4611,Z7342,(R u78 Z679 78)⟩,⟨Z1640,(R Z5371 u102 102),Z1640,Z1640⟩,⟨(R u121 Z2548 121),Z5691,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3651,Z6328,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4042,(R Z6698 u108 108),(R u65 Z31 65)⟩,⟨(R (R Z942 u20 20) u51 51),(R Z4828 u106 106),Z7784,(R (R Z942 u20 20) u51 51)⟩,⟨(R Z1922 u102 102),(R (R Z5472 u106 106) u127 127),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2928,(R Z5775 u106 106),Z2928,Z2928⟩⟩,⟨⟨(R u7 Z308 7),Z4355,Z6855,(R u7 Z308 7)⟩,⟨(R u7 Z1149 7),Z5196,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u46 Z2147 46),(R (R Z5558 u93 93) u127 127),(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R u126 Z3304 126),(R (R Z5868 u51 51) u127 127),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z499,(R Z4519 u102 102),(R Z7145 u99 99),Z499⟩,⟨(R u92 (R u84 Z1437 84) 92),Z5308,(R u92 (R u84 Z1437 84) 92),(R u92 (R u84 Z1437 84) 92)⟩,⟨Z2401,Z5632,Z2401,Z2401⟩,⟨Z3505,Z6136,Z3505,Z3505⟩⟩,⟨⟨(R u7 Z713 7),Z4665,(R (R Z7470 u99 99) u108 108),(R u7 Z713 7)⟩,⟨Z1724,(R Z5392 u51 51),Z1724,Z1724⟩,⟨(R Z2661 u116 116),(R (R Z5708 u102 102) u106 106),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3756,Z6400,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4212 u102 102),Z6748,(R u65 Z64 65)⟩,⟨Z1023,Z4846,Z1023,Z1023⟩,⟨(R u7 Z1996 7),(R Z5498 u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2957 121),(R Z5795 u127 127),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4390 u93 93),Z6905,(R u7 Z337 7)⟩,⟨(R u84 Z1226 84),(R Z5222 u93 93),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R (R Z2237 u99 99) u108 108),(R (R Z5578 u51 51) u93 93),(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,⟨Z3339,Z5984,Z3339,Z3339⟩⟩,⟨⟨Z547,(R Z4555 u106 106),Z7204,Z547⟩,⟨Z1553,(R Z5328 u93 93),Z1553,Z1553⟩,⟨Z2438,(R Z5652 u127 127),Z2438,Z2438⟩,⟨Z3563,(R Z6206 u99 99),Z3563,Z3563⟩⟩,⟨⟨(R u78 Z795 78),(R (R Z4706 u51 51) u127 127),(R Z7546 u99 99),(R u78 Z795 78)⟩,⟨(R Z1788 u51 51),(R (R Z5420 u93 93) u102 102),(R Z1788 u51 51),(R Z1788 u51 51)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z5725 u102 102),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3825,(R Z6478 u108 108),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4272 u102 102),Z6773,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1077,(R (R Z4863 u51 51) u106 106),Z1077,Z1077⟩,⟨Z2044,(R Z5515 u93 93),Z2044,Z2044⟩,⟨(R u57 Z3031 57),(R Z5822 u127 127),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4420 u93 93) u127 127),Z6973,(R u71 Z368 71)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5257 u127 127),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2254,Z5596,Z2254,Z2254⟩,⟨Z3386,Z6032,Z3386,Z3386⟩⟩,⟨⟨(R u92 Z575 92),(R Z4579 u106 106),(R Z7272 u99 99),(R u92 Z575 92)⟩,⟨Z1574,(R Z5352 u102 102),Z1574,Z1574⟩,⟨(R (R Z2501 u108 108) u110 110),(R Z5668 u106 106),(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,⟨Z3610,Z6270,Z3610,Z3610⟩⟩,⟨⟨(R u65 Z849 65),Z4775,Z7620,(R u65 Z849 65)⟩,⟨(R u52 Z1830 52),Z5436,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R Z2821 u102 102),(R Z5741 u102 102),(R Z2821 u102 102),(R Z2821 u102 102)⟩,⟨Z3864,Z6572,Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4006 u102 102),(R Z6644 u99 99),(R u1 Z18 1)⟩,⟨(R u84 Z903 84),(R Z4813 u93 93),(R Z7712 u99 99),(R u84 Z903 84)⟩,⟨Z1885,(R Z5460 u102 102),Z1885,Z1885⟩,⟨(R u52 Z2885 52),(R Z5762 u106 106),(R u52 Z2885 52),(R u52 Z2885 52)⟩⟩,⟨⟨Z247,(R Z4328 u102 102),Z6823,Z247⟩,⟨Z1126,Z4891,Z1126,Z1126⟩,⟨(R u57 Z2086 57),(R (R Z5540 u93 93) u102 102),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3203 126),(R (R Z5856 u51 51) u127 127),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z456,(R Z4475 u106 106),Z7052,Z456⟩,⟨(R u92 Z1374 92),Z5286,(R u92 Z1374 92),(R u92 Z1374 92)⟩,⟨Z2339,(R (R Z5616 u106 106) u127 127),Z2339,Z2339⟩,⟨Z3447,Z6100,Z3447,Z3447⟩⟩,⟨⟨(R u78 Z684 78),(R Z4619 u127 127),Z7367,(R u78 Z684 78)⟩,⟨Z1656,(R Z5375 u106 106),Z1656,Z1656⟩,⟨(R u52 Z2576 52),Z5696,(R u52 Z2576 52),(R u52 Z2576 52)⟩,⟨Z3689,Z6348,Z3689,Z3689⟩⟩⟩,⟨⟨⟨Z35,(R Z4048 u127 127),Z6715,Z35⟩,⟨(R Z969 u87 87),Z4832,(R (R Z7799 u99 99) u108 108),(R Z969 u87 87)⟩,⟨Z1928,(R Z5480 u127 127),Z1928,Z1928⟩,⟨(R u57 Z2940 57),(R (R Z5779 u51 51) u106 106),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z315 7),Z4364,Z6860,(R u7 Z315 7)⟩,⟨Z1196,Z5202,Z1196,Z1196⟩,⟨(R Z2160 u58 58),(R Z5562 u93 93),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3317,(R Z5872 u127 127),Z3317,Z3317⟩⟩,⟨⟨Z515,(R Z4528 u102 102),Z7158,Z515⟩,⟨(R u92 Z1443 92),(R Z5312 u127 127),(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨Z2412,(R Z5638 u51 51),Z2412,Z2412⟩,⟨Z3521,Z6148,Z3521,Z3521⟩⟩,⟨⟨(R u7 Z720 7),(R Z4673 u51 51),(R Z7483 u108 108),(R u7 Z720 7)⟩,⟨Z1741,Z5401,Z1741,Z1741⟩,⟨(R Z2665 u99 99),(R (R (R Z5712 u51 51) u102 102) u106 106),(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3775,(R Z6424 u99 99),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4224,Z6756,(R u65 Z68 65)⟩,⟨Z1038,(R Z4850 u102 102),Z1038,Z1038⟩,⟨(R u71 Z2013 71),Z5503,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2961 121),(R Z5801 u127 127),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4396 u93 93),Z6919,(R u7 Z341 7)⟩,⟨Z1235,(R Z5232 u93 93),Z1235,Z1235⟩,⟨(R Z2241 u99 99),(R (R Z5583 u93 93) u127 127),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3353,Z5998,Z3353,Z3353⟩⟩,⟨⟨Z553,(R Z4562 u106 106),Z7224,Z553⟩,⟨Z1557,(R Z5332 u93 93),Z1557,Z1557⟩,⟨(R (R Z2453 u79 79) u127 127),(R Z5656 u102 102),(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,⟨Z3569,Z6216,Z3569,Z3569⟩⟩,⟨⟨(R u78 Z799 78),(R Z4718 u127 127),Z7572,(R u78 Z799 78)⟩,⟨Z1818,(R Z5424 u93 93),Z1818,Z1818⟩,⟨Z2761,(R Z5729 u102 102),Z2761,Z2761⟩,⟨Z3830,Z6500,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4280,(R Z6786 u99 99),(R Z164 u20 20)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z4867 u106 106) u127 127),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2053,(R Z5519 u93 93),Z2053,Z2053⟩,⟨(R u121 Z3048 121),(R (R Z5831 u51 51) u127 127),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4428 u102 102),Z6979,(R u1 Z389 1)⟩,⟨(R u92 Z1317 92),(R Z5261 u102 102),(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨Z2258,(R Z5600 u102 102),Z2258,Z2258⟩,⟨Z3412,Z6046,Z3412,Z3412⟩⟩,⟨⟨(R u92 Z584 92),(R Z4584 u106 106),(R Z7279 u108 108),(R u92 Z584 92)⟩,⟨(R (R (R Z1604 u79 79) u87 87) u127 127),(R Z5358 u51 51),(R (R (R Z1604 u79 79) u87 87) u127 127),(R (R (R Z1604 u79 79) u87 87) u127 127)⟩,⟨(R (R Z2506 u108 108) u110 110),Z5672,(R (R Z2506 u108 108) u110 110),(R (R Z2506 u108 108) u110 110)⟩,⟨Z3615,Z6284,Z3615,Z3615⟩⟩,⟨⟨Z859,(R Z4789 u106 106),Z7637,Z859⟩,⟨(R u52 Z1835 52),Z5441,(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨Z2833,(R (R Z5745 u51 51) u102 102),Z2833,Z2833⟩,⟨Z3880,Z6584,Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4011 u106 106),(R Z6658 u108 108),(R u65 Z23 65)⟩,⟨Z908,(R Z4819 u93 93),Z7731,Z908⟩,⟨Z1897,(R Z5464 u106 106),Z1897,Z1897⟩,⟨Z2912,(R (R Z5767 u106 106) u127 127),Z2912,Z2912⟩⟩,⟨⟨(R Z271 u14 14),Z4334,(R Z6832 u99 99),(R Z271 u14 14)⟩,⟨(R u7 Z1135 7),(R Z4896 u51 51),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2121 121),(R (R Z5545 u93 93) u106 106),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 (R Z3210 u110 110) 126),Z5860,(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨(R u78 Z467 78),(R Z4494 u51 51),Z7089,(R u78 Z467 78)⟩,⟨(R u92 (R u84 Z1425 84) 92),Z5299,(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,⟨(R Z2346 u110 110),(R Z5624 u127 127),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3472,Z6110,Z3472,Z3472⟩⟩,⟨⟨(R u78 Z695 78),Z4636,Z7405,(R u78 Z695 78)⟩,⟨(R u65 Z1692 65),(R Z5379 u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2607 u116 116),(R Z5700 u51 51),(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3708,Z6360,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4196,(R Z6727 u108 108),(R u1 Z39 1)⟩,⟨(R u92 (R u84 Z1001 84) 92),Z4836,(R (R Z7827 u99 99) u108 108),(R u92 (R u84 Z1001 84) 92)⟩,⟨(R u7 Z1981 7),(R Z5487 u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z5783 u106 106),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4374 u93 93),(R Z6866 u99 99),(R u71 Z319 71)⟩,⟨(R Z1205 u20 20),(R Z5211 u102 102),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2194,(R Z5568 u93 93),Z2194,Z2194⟩,⟨Z3321,Z5962,Z3321,Z3321⟩⟩,⟨⟨Z529,(R (R Z4536 u51 51) u102 102),Z7176,Z529⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5317 u106 106),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2418,(R Z5642 u127 127),Z2418,Z2418⟩,⟨Z3528,Z6172,Z3528,Z3528⟩⟩,⟨⟨Z758,Z4688,(R Z7508 u108 108),Z758⟩,⟨(R Z1761 u102 102),(R Z5407 u127 127),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u52 Z2683 52),(R (R (R Z5716 u102 102) u106 106) u127 127),(R u52 Z2683 52),(R u52 Z2683 52)⟩,⟨Z3794,Z6440,Z3794,Z3794⟩⟩⟩,⟨⟨⟨Z87,Z4248,(R Z6760 u108 108),Z87⟩,⟨Z1047,(R Z4855 u102 102),Z1047,Z1047⟩,⟨(R Z2024 u99 99),(R Z5507 u127 127),(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z5806 u127 127),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z360,(R Z4405 u93 93),Z6926,Z360⟩,⟨(R u57 Z1254 57),Z5243,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2246,(R Z5587 u102 102),Z2246,Z2246⟩,⟨Z3372,Z6008,Z3372,Z3372⟩⟩,⟨⟨Z561,(R Z4567 u106 106),Z7239,Z561⟩,⟨Z1562,(R Z5336 u93 93),Z1562,Z1562⟩,⟨(R u46 Z2458 46),(R Z5660 u102 102),(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3575,Z6236,Z3575,Z3575⟩⟩,⟨⟨Z811,Z4724,(R Z7601 u108 108),Z811⟩,⟨Z1822,(R Z5428 u93 93),Z1822,Z1822⟩,⟨Z2770,(R (R Z5733 u51 51) u102 102),Z2770,Z2770⟩,⟨Z3841,Z6510,Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z4294 u51 51),Z6797,(R u84 Z186 84)⟩,⟨Z1104,Z4872,Z1104,Z1104⟩,⟨Z2064,(R Z5525 u93 93),Z2064,Z2064⟩,⟨(R Z3069 u127 127),(R Z5838 u51 51),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u65 Z418 65),Z4435,Z7001,(R u65 Z418 65)⟩,⟨Z1341,(R Z5265 u102 102),Z1341,Z1341⟩,⟨Z2262,(R Z5604 u102 102),Z2262,Z2262⟩,⟨Z3422,Z6058,Z3422,Z3422⟩⟩,⟨⟨Z599,Z4595,(R Z7287 u108 108),Z599⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5363 u102 102) u106 106),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2525 57),Z5678,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3619,Z6300,Z3619,Z3619⟩⟩,⟨⟨Z881,(R Z4794 u51 51),(R Z7656 u108 108),Z881⟩,⟨Z1857,Z5447,Z1857,Z1857⟩,⟨(R Z2848 u51 51),(R Z5750 u102 102),(R Z2848 u51 51),(R Z2848 u51 51)⟩,⟨Z3884,(R Z6602 u99 99),Z3884,Z3884⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3990,(R Z6630 u99 99),(R u1 Z7 1)⟩,⟨(R Z888 u20 20),(R Z4803 u106 106),Z7673,(R Z888 u20 20)⟩,⟨Z1871,(R Z5453 u127 127),Z1871,Z1871⟩,⟨(R Z2872 u127 127),(R Z5755 u106 106),(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4312 u127 127),Z6809,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1112,Z4879,Z1112,Z1112⟩,⟨(R Z2077 u102 102),(R (R Z5533 u93 93) u102 102),(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨(R u126 (R u121 Z3155 121) 126),(R (R Z5846 u51 51) u127 127),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u65 Z428 65),Z4464,(R Z7023 u108 108),(R u65 Z428 65)⟩,⟨(R Z1363 u28 28),(R Z5271 u106 106),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u46 Z2302 46),(R Z5609 u106 106),(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨Z3433,(R Z6076 u99 99),Z3433,Z3433⟩⟩,⟨⟨Z625,(R Z4604 u51 51),(R Z7336 u99 99),Z625⟩,⟨(R u92 Z1637 92),(R (R Z5368 u51 51) u102 102),(R u92 Z1637 92),(R u92 Z1637 92)⟩,⟨(R u121 Z2542 121),(R Z5688 u51 51),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3645,Z6320,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4038,(R Z6676 u108 108),(R u65 Z28 65)⟩,⟨(R Z938 u20 20),(R (R Z4825 u93 93) u127 127),(R Z7779 u99 99),(R Z938 u20 20)⟩,⟨(R Z1919 u102 102),(R Z5469 u106 106),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2925 u116 116),(R Z5772 u106 106),(R Z2925 u116 116),(R Z2925 u116 116)⟩⟩,⟨⟨(R u7 Z304 7),Z4348,Z6850,(R u7 Z304 7)⟩,⟨(R u7 Z1145 7),Z4901,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u46 Z2137 46),(R Z5551 u93 93),(R u46 Z2137 46),(R u46 Z2137 46)⟩,⟨(R (R Z3235 u61 61) u64 64),(R (R Z5865 u51 51) u127 127),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R Z490 u106 106),(R (R Z4514 u102 102) u106 106),Z7122,(R Z490 u106 106)⟩,⟨(R u92 (R u84 Z1431 84) 92),(R Z5305 u51 51),(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,⟨(R u62 (R u46 Z2360 46) 62),Z5629,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3500,Z6124,Z3500,Z3500⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),Z4651,(R Z7440 u108 108),(R (R u78 Z704 78) u110 110)⟩,⟨(R Z1706 u99 99),Z5387,(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2652,Z5705,Z2652,Z2652⟩,⟨Z3753,(R Z6386 u108 108),Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4209 u102 102),(R Z6741 u99 99),(R u1 Z45 1)⟩,⟨(R u92 (R u84 Z1010 84) 92),Z4842,(R u92 (R u84 Z1010 84) 92),(R u92 (R u84 Z1010 84) 92)⟩,⟨(R u7 Z1992 7),Z5495,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2954 121),(R (R Z5788 u106 106) u127 127),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z334,(R (R Z4384 u93 93) u106 106),(R Z6878 u108 108),Z334⟩,⟨Z1223,Z5219,Z1223,Z1223⟩,⟨Z2213,(R Z5574 u93 93),Z2213,Z2213⟩,⟨Z3333,Z5974,Z3333,Z3333⟩⟩,⟨⟨(R Z544 u79 79),(R Z4548 u102 102),Z7196,(R Z544 u79 79)⟩,⟨(R u126 Z1544 126),Z5323,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2428,Z5648,Z2428,Z2428⟩,⟨Z3547,Z6188,Z3547,Z3547⟩⟩,⟨⟨(R Z780 u14 14),(R Z4700 u51 51),Z7533,(R Z780 u14 14)⟩,⟨Z1770,Z5415,Z1770,Z1770⟩,⟨Z2719,(R Z5722 u102 102),Z2719,Z2719⟩,⟨Z3806,Z6470,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4266,Z6768,(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1074 u93 93),(R Z4860 u106 106),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨Z2036,(R Z5512 u93 93),Z2036,Z2036⟩,⟨(R u57 Z3021 57),(R Z5815 u127 127),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4412 u93 93),Z6953,(R u71 Z365 71)⟩,⟨(R Z1282 u93 93),Z5249,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2251,Z5592,Z2251,Z2251⟩,⟨Z3382,Z6018,Z3382,Z3382⟩⟩,⟨⟨(R Z572 u28 28),(R Z4576 u106 106),Z7262,(R Z572 u28 28)⟩,⟨Z1569,Z5346,Z1569,Z1569⟩,⟨Z2488,(R Z5665 u106 106),Z2488,Z2488⟩,⟨Z3594,Z6260,Z3594,Z3594⟩⟩,⟨⟨(R u1 Z827 1),Z4769,(R Z7615 u99 99),(R u1 Z827 1)⟩,⟨Z1827,(R Z5433 u106 106),Z1827,Z1827⟩,⟨(R u126 Z2809 126),(R (R Z5738 u51 51) u102 102),(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3861,Z6522,Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4000,(R (R Z6638 u99 99) u108 108),(R u1 Z15 1)⟩,⟨Z897,Z4809,Z7699,Z897⟩,⟨Z1877,(R Z5457 u102 102),Z1877,Z1877⟩,⟨(R (R Z2877 u87 87) u127 127),(R Z5759 u106 106),(R (R Z2877 u87 87) u127 127),(R (R Z2877 u87 87) u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4320,Z6815,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1123,Z4887,Z1123,Z1123⟩,⟨Z2081,(R (R (R Z5537 u51 51) u93 93) u102 102),Z2081,Z2081⟩,⟨(R u126 Z3199 126),(R Z5853 u51 51),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z443,(R Z4471 u102 102),Z7044,Z443⟩,⟨(R u92 Z1368 92),(R (R Z5276 u106 106) u127 127),(R u92 Z1368 92),(R u92 Z1368 92)⟩,⟨Z2332,(R Z5613 u106 106),Z2332,Z2332⟩,⟨Z3443,(R Z6086 u108 108),Z3443,Z3443⟩⟩,⟨⟨(R u78 Z680 78),Z4614,Z7344,(R u78 Z680 78)⟩,⟨(R u92 Z1643 92),(R (R Z5372 u102 102) u127 127),(R u92 Z1643 92),(R u92 Z1643 92)⟩,⟨(R u121 Z2551 121),(R Z5692 u127 127),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3663,Z6332,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4043,(R Z6700 u108 108),(R u65 Z32 65)⟩,⟨(R Z943 u51 51),Z4829,(R Z7787 u108 108),(R Z943 u51 51)⟩,⟨Z1923,Z5473,Z1923,Z1923⟩,⟨(R Z2929 u116 116),(R Z5776 u106 106),(R Z2929 u116 116),(R Z2929 u116 116)⟩⟩,⟨⟨(R u7 Z309 7),Z4359,(R Z6856 u99 99),(R u7 Z309 7)⟩,⟨Z1182,(R Z5197 u102 102),Z1182,Z1182⟩,⟨(R u46 Z2149 46),(R Z5559 u93 93),(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R u126 Z3305 126),Z5869,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z503,(R Z4520 u102 102),(R Z7148 u108 108),Z503⟩,⟨(R u92 (R u84 Z1438 84) 92),(R Z5309 u127 127),(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,⟨Z2402,(R Z5633 u51 51),Z2402,Z2402⟩,⟨Z3506,(R Z6142 u99 99),Z3506,Z3506⟩⟩,⟨⟨(R u7 Z714 7),Z4666,Z7474,(R u7 Z714 7)⟩,⟨Z1726,Z5394,Z1726,Z1726⟩,⟨(R (R Z2662 u99 99) u116 116),(R (R Z5709 u102 102) u106 106),(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩,⟨Z3757,Z6404,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4214 u106 106),Z6749,(R u65 Z65 65)⟩,⟨Z1025,Z4847,Z1025,Z1025⟩,⟨(R u7 Z1997 7),(R Z5500 u51 51),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2958 121),Z5796,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4392 u93 93),Z6906,(R u7 Z338 7)⟩,⟨(R u84 Z1227 84),(R (R Z5224 u93 93) u102 102),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R Z2238 u108 108),(R (R (R Z5580 u51 51) u93 93) u127 127),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3341,Z5986,Z3341,Z3341⟩⟩,⟨⟨Z548,(R Z4556 u106 106),Z7209,Z548⟩,⟨Z1554,(R (R Z5329 u93 93) u102 102),Z1554,Z1554⟩,⟨(R (R Z2450 u79 79) u127 127),(R (R Z5653 u102 102) u106 106),(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,⟨Z3564,(R Z6208 u99 99),Z3564,Z3564⟩⟩,⟨⟨(R u78 Z796 78),(R (R Z4707 u51 51) u127 127),(R (R Z7548 u99 99) u108 108),(R u78 Z796 78)⟩,⟨(R Z1789 u51 51),(R (R Z5421 u93 93) u106 106),(R Z1789 u51 51),(R Z1789 u51 51)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z5726 u102 102),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3826,(R Z6480 u108 108),Z3826,Z3826⟩⟩⟩,⟨⟨⟨Z141,(R Z4274 u106 106),Z6774,Z141⟩,⟨Z1079,(R Z4864 u106 106),Z1079,Z1079⟩,⟨Z2047,(R (R Z5516 u51 51) u93 93),Z2047,Z2047⟩,⟨(R u57 Z3034 57),(R Z5823 u51 51),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z369 71),Z4422,(R Z6975 u99 99),(R u71 Z369 71)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5258 u102 102) u106 106),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2255,(R Z5597 u127 127),Z2255,Z2255⟩,⟨Z3388,Z6036,Z3388,Z3388⟩⟩,⟨⟨Z577,(R Z4580 u106 106),(R (R Z7274 u99 99) u108 108),Z577⟩,⟨(R (R (R Z1600 u79 79) u87 87) u93 93),(R Z5353 u106 106),(R (R (R Z1600 u79 79) u87 87) u93 93),(R (R (R Z1600 u79 79) u87 87) u93 93)⟩,⟨(R (R Z2502 u108 108) u110 110),(R Z5669 u106 106),(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,⟨Z3611,Z6272,Z3611,Z3611⟩⟩,⟨⟨(R u65 Z851 65),Z4782,Z7622,(R u65 Z851 65)⟩,⟨(R u52 Z1832 52),Z5437,(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨Z2825,(R (R Z5742 u102 102) u127 127),Z2825,Z2825⟩,⟨Z3866,(R Z6576 u99 99),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4008 u102 102),(R Z6652 u99 99),(R u65 Z19 65)⟩,⟨(R u84 Z904 84),(R Z4814 u93 93),(R (R Z7714 u99 99) u108 108),(R u84 Z904 84)⟩,⟨Z1888,(R Z5461 u102 102),Z1888,Z1888⟩,⟨Z2888,(R (R Z5763 u51 51) u106 106),Z2888,Z2888⟩⟩,⟨⟨(R Z268 u14 14),(R Z4330 u106 106),(R Z6825 u108 108),(R Z268 u14 14)⟩,⟨Z1127,Z4892,Z1127,Z1127⟩,⟨(R u57 Z2097 57),(R (R (R Z5541 u93 93) u102 102) u127 127),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 Z3204 126),Z5857,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z460,(R Z4476 u106 106),Z7062,Z460⟩,⟨Z1384,(R Z5287 u51 51),Z1384,Z1384⟩,⟨(R Z2342 u110 110),Z5618,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3469,Z6102,Z3469,Z3469⟩⟩,⟨⟨(R u78 Z689 78),(R Z4620 u127 127),(R Z7377 u99 99),(R u78 Z689 78)⟩,⟨Z1659,(R Z5376 u106 106),Z1659,Z1659⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z5697 u127 127),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3690,Z6352,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4190,Z6722,(R u1 Z36 1)⟩,⟨(R u84 Z997 84),(R Z4833 u51 51),Z7803,(R u84 Z997 84)⟩,⟨Z1931,Z5482,Z1931,Z1931⟩,⟨(R u57 Z2941 57),(R (R Z5780 u51 51) u106 106),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4367 u127 127),(R Z6863 u99 99),(R u7 Z316 7)⟩,⟨Z1197,(R Z5207 u127 127),Z1197,Z1197⟩,⟨Z2189,(R Z5563 u93 93),Z2189,Z2189⟩,⟨Z3318,Z5954,Z3318,Z3318⟩⟩,⟨⟨Z518,(R Z4531 u102 102),(R Z7159 u108 108),Z518⟩,⟨Z1458,Z5314,Z1458,Z1458⟩,⟨Z2413,Z5639,Z2413,Z2413⟩,⟨Z3522,Z6152,Z3522,Z3522⟩⟩,⟨⟨(R u7 Z722 7),(R Z4676 u51 51),Z7495,(R u7 Z722 7)⟩,⟨Z1754,(R Z5402 u127 127),Z1754,Z1754⟩,⟨(R u52 Z2677 52),(R (R Z5713 u102 102) u106 106),(R u52 Z2677 52),(R u52 Z2677 52)⟩,⟨Z3776,Z6428,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4234 u51 51),(R Z6757 u99 99),(R u65 Z69 65)⟩,⟨Z1041,(R Z4851 u102 102),Z1041,Z1041⟩,⟨(R u71 Z2018 71),Z5504,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2962 121),(R Z5802 u51 51),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4397 u93 93),Z6920,(R u7 Z342 7)⟩,⟨(R u57 Z1239 57),(R (R Z5234 u93 93) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2243,(R Z5584 u93 93),Z2243,Z2243⟩,⟨Z3355,(R Z6002 u99 99),Z3355,Z3355⟩⟩,⟨⟨Z555,(R Z4563 u106 106),Z7227,Z555⟩,⟨Z1558,(R Z5333 u93 93),Z1558,Z1558⟩,⟨Z2454,(R Z5657 u102 102),Z2454,Z2454⟩,⟨Z3570,(R Z6218 u108 108),Z3570,Z3570⟩⟩,⟨⟨(R u78 Z800 78),(R Z4719 u127 127),Z7579,(R u78 Z800 78)⟩,⟨Z1819,(R Z5425 u93 93),Z1819,Z1819⟩,⟨Z2766,(R Z5730 u102 102),Z2766,Z2766⟩,⟨Z3833,Z6504,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4288,Z6787,(R Z165 u20 20)⟩,⟨(R (R Z1100 u30 30) u54 54),Z4869,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2055,(R (R Z5520 u93 93) u127 127),Z2055,Z2055⟩,⟨(R u121 Z3058 121),Z5832,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4430 u106 106),Z6983,(R u1 Z392 1)⟩,⟨(R u92 Z1326 92),(R Z5262 u102 102),(R u92 Z1326 92),(R u92 Z1326 92)⟩,⟨Z2259,(R Z5601 u102 102),Z2259,Z2259⟩,⟨Z3413,Z6048,Z3413,Z3413⟩⟩,⟨⟨(R u92 Z586 92),(R (R Z4586 u106 106) u127 127),Z7280,(R u92 Z586 92)⟩,⟨(R (R (R (R Z1605 u79 79) u87 87) u93 93) u127 127),Z5360,(R (R (R (R Z1605 u79 79) u87 87) u93 93) u127 127),(R (R (R (R Z1605 u79 79) u87 87) u93 93) u127 127)⟩,⟨Z2507,Z5673,Z2507,Z2507⟩,⟨Z3616,Z6292,Z3616,Z3616⟩⟩,⟨⟨Z864,Z4790,(R Z7639 u108 108),Z864⟩,⟨Z1836,(R Z5442 u127 127),Z1836,Z1836⟩,⟨Z2834,(R (R (R Z5746 u51 51) u102 102) u127 127),Z2834,Z2834⟩,⟨Z3881,(R Z6588 u108 108),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4014,(R Z6660 u108 108),(R u65 Z24 65)⟩,⟨Z909,(R Z4820 u93 93),Z7770,Z909⟩,⟨Z1908,(R Z5465 u106 106),Z1908,Z1908⟩,⟨Z2913,(R Z5768 u106 106),Z2913,Z2913⟩⟩,⟨⟨(R Z272 u14 14),Z4341,Z6833,(R Z272 u14 14)⟩,⟨(R u7 Z1137 7),(R (R Z4897 u51 51) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2123 121),(R (R (R Z5546 u51 51) u93 93) u106 106),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3231,(R Z5861 u127 127),Z3231,Z3231⟩⟩,⟨⟨(R u78 Z472 78),(R Z4496 u51 51),Z7101,(R u78 Z472 78)⟩,⟨(R u92 Z1427 92),Z5300,(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨Z2347,Z5625,Z2347,Z2347⟩,⟨Z3488,Z6112,Z3488,Z3488⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z4637,Z7417,(R (R u78 Z700 78) u110 110)⟩,⟨(R u65 Z1694 65),(R Z5380 u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2608 u116 116),(R (R Z5701 u51 51) u127 127),(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3713,Z6368,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4197 u93 93),Z6731,(R u1 Z40 1)⟩,⟨(R u84 Z1002 84),(R Z4837 u127 127),(R (R Z7829 u99 99) u108 108),(R u84 Z1002 84)⟩,⟨(R u7 Z1984 7),Z5490,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2949 121),(R Z5784 u106 106),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4375 u93 93),Z6869,(R u71 Z322 71)⟩,⟨(R Z1207 u20 20),(R Z5212 u106 106),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2196,(R Z5570 u93 93),Z2196,Z2196⟩,⟨Z3322,Z5964,Z3322,Z3322⟩⟩,⟨⟨Z535,(R Z4543 u102 102),Z7179,Z535⟩,⟨(R (R Z1471 u30 30) u61 61),Z5318,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2420,(R Z5643 u51 51),Z2420,Z2420⟩,⟨Z3530,Z6174,Z3530,Z3530⟩⟩,⟨⟨Z764,(R Z4690 u127 127),Z7513,Z764⟩,⟨(R Z1762 u106 106),(R Z5409 u51 51),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u52 (R (R Z2689 u20 20) u51 51) 52),(R Z5718 u102 102),(R u52 (R (R Z2689 u20 20) u51 51) 52),(R u52 (R (R Z2689 u20 20) u51 51) 52)⟩,⟨Z3799,Z6448,Z3799,Z3799⟩⟩⟩,⟨⟨⟨Z88,(R Z4250 u127 127),Z6761,Z88⟩,⟨Z1049,(R Z4856 u102 102),Z1049,Z1049⟩,⟨Z2030,(R Z5508 u127 127),Z2030,Z2030⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z5808 u51 51),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4406 u93 93),(R Z6928 u108 108),(R u71 Z361 71)⟩,⟨(R u121 Z1270 121),Z5245,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2247,(R Z5588 u106 106),Z2247,Z2247⟩,⟨Z3373,Z6010,Z3373,Z3373⟩⟩,⟨⟨Z564,(R Z4568 u106 106),Z7242,Z564⟩,⟨Z1563,Z5340,Z1563,Z1563⟩,⟨Z2461,(R Z5661 u102 102),Z2461,Z2461⟩,⟨Z3579,Z6240,Z3579,Z3579⟩⟩,⟨⟨(R u1 Z814 1),(R Z4726 u127 127),Z7602,(R u1 Z814 1)⟩,⟨Z1823,(R Z5429 u93 93),Z1823,Z1823⟩,⟨Z2771,(R Z5734 u102 102),Z2771,Z2771⟩,⟨Z3854,Z6512,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4302,(R Z6799 u99 99),(R u84 Z187 84)⟩,⟨Z1105,Z4873,Z1105,Z1105⟩,⟨Z2073,(R (R Z5527 u51 51) u93 93),Z2073,Z2073⟩,⟨Z3071,Z5839,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z421 65),Z4436,Z7003,(R u65 Z421 65)⟩,⟨Z1355,(R Z5266 u102 102),Z1355,Z1355⟩,⟨Z2295,(R Z5605 u102 102),Z2295,Z2295⟩,⟨Z3424,Z6060,Z3424,Z3424⟩⟩,⟨⟨Z615,Z4596,(R Z7289 u108 108),Z615⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5364 u102 102),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2530 u51 51),(R Z5679 u127 127),(R Z2530 u51 51),(R Z2530 u51 51)⟩,⟨Z3620,Z6304,Z3620,Z3620⟩⟩,⟨⟨Z882,Z4796,Z7659,Z882⟩,⟨(R (R (R Z1865 u99 99) u108 108) u116 116),Z5448,(R (R (R Z1865 u99 99) u108 108) u116 116),(R (R (R Z1865 u99 99) u108 108) u116 116)⟩,⟨Z2852,(R (R Z5751 u102 102) u127 127),Z2852,Z2852⟩,⟨Z3886,(R Z6604 u99 99),Z3886,Z3886⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z3995 u93 93),(R Z6632 u99 99),(R u1 Z12 1)⟩,⟨(R u84 Z891 84),Z4804,(R Z7674 u108 108),(R u84 Z891 84)⟩,⟨Z1873,(R (R Z5454 u102 102) u106 106),Z1873,Z1873⟩,⟨(R (R Z2873 u87 87) u127 127),(R (R Z5756 u51 51) u106 106),(R (R Z2873 u87 87) u127 127),(R (R Z2873 u87 87) u127 127)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4314 u93 93),(R Z6811 u99 99),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1114,(R Z4882 u127 127),Z1114,Z1114⟩,⟨(R Z2078 u102 102),(R (R Z5534 u93 93) u102 102),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z5849 u127 127),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4465 u127 127),Z7026,(R u65 Z430 65)⟩,⟨(R Z1364 u28 28),(R (R Z5272 u51 51) u106 106),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u46 Z2304 46),(R Z5610 u106 106),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3437,Z6078,Z3437,Z3437⟩⟩,⟨⟨(R u78 Z632 78),Z4607,Z7337,(R u78 Z632 78)⟩,⟨(R u92 Z1638 92),(R Z5369 u102 102),(R u92 Z1638 92),(R u92 Z1638 92)⟩,⟨(R u121 Z2544 121),Z5689,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3647,(R Z6322 u99 99),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4039,Z6680,(R u65 Z29 65)⟩,⟨(R (R Z940 u20 20) u51 51),Z4826,Z7782,(R (R Z940 u20 20) u51 51)⟩,⟨(R Z1920 u102 102),(R Z5470 u106 106),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R Z2926 u116 116),(R (R Z5773 u106 106) u127 127),(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4352 u51 51),(R Z6852 u108 108),(R u7 Z305 7)⟩,⟨(R u7 Z1146 7),(R Z4903 u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u46 Z2141 46),(R Z5552 u93 93),(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨(R u126 Z3301 126),(R Z5866 u51 51),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z493,(R (R Z4516 u102 102) u106 106),Z7139,Z493⟩,⟨(R u92 (R u84 Z1434 84) 92),(R (R Z5306 u51 51) u127 127),(R u92 (R u84 Z1434 84) 92),(R u92 (R u84 Z1434 84) 92)⟩,⟨(R u62 (R u46 Z2362 46) 62),Z5630,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3501,Z6126,Z3501,Z3501⟩⟩,⟨⟨(R u7 Z707 7),(R Z4656 u51 51),Z7455,(R u7 Z707 7)⟩,⟨Z1712,(R Z5389 u127 127),Z1712,Z1712⟩,⟨Z2657,(R Z5706 u127 127),Z2657,Z2657⟩,⟨Z3754,Z6390,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4210 u102 102),Z6742,(R u65 Z62 65)⟩,⟨(R u92 (R u84 Z1013 84) 92),Z4843,(R u92 (R u84 Z1013 84) 92),(R u92 (R u84 Z1013 84) 92)⟩,⟨(R u7 Z1993 7),Z5496,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2955 121),Z5790,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4387 u93 93),(R Z6880 u108 108),(R u7 Z335 7)⟩,⟨Z1224,Z5220,Z1224,Z1224⟩,⟨Z2234,(R (R Z5576 u93 93) u127 127),Z2234,Z2234⟩,⟨Z3335,Z5976,Z3335,Z3335⟩⟩,⟨⟨(R Z545 u79 79),(R Z4553 u106 106),(R Z7198 u108 108),(R Z545 u79 79)⟩,⟨(R u126 (R u78 Z1545 78) 126),Z5324,(R u126 (R u78 Z1545 78) 126),(R u126 (R u78 Z1545 78) 126)⟩,⟨Z2429,(R Z5649 u127 127),Z2429,Z2429⟩,⟨Z3548,Z6192,Z3548,Z3548⟩⟩,⟨⟨(R Z782 u14 14),(R Z4702 u51 51),(R Z7535 u108 108),(R Z782 u14 14)⟩,⟨Z1776,(R Z5418 u93 93),Z1776,Z1776⟩,⟨Z2735,(R Z5723 u102 102),Z2735,Z2735⟩,⟨Z3823,Z6472,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4268,Z6770,(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1075 u87 87) u93 93),(R Z4861 u106 106),(R (R Z1075 u87 87) u93 93),(R (R Z1075 u87 87) u93 93)⟩,⟨Z2041,(R Z5513 u93 93),Z2041,Z2041⟩,⟨(R u57 Z3022 57),(R Z5816 u127 127),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4416 u93 93),(R Z6955 u108 108),(R u71 Z366 71)⟩,⟨Z1288,Z5251,Z1288,Z1288⟩,⟨Z2252,(R Z5593 u51 51),Z2252,Z2252⟩,⟨Z3384,Z6020,Z3384,Z3384⟩⟩,⟨⟨Z573,(R Z4577 u106 106),Z7266,Z573⟩,⟨Z1571,(R Z5347 u51 51),Z1571,Z1571⟩,⟨Z2489,(R Z5666 u106 106),Z2489,Z2489⟩,⟨Z3596,Z6264,Z3596,Z3596⟩⟩,⟨⟨(R u65 Z843 65),(R Z4773 u102 102),Z7618,(R u65 Z843 65)⟩,⟨(R u52 Z1828 52),Z5434,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u126 Z2813 126),(R Z5739 u102 102),(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3862,Z6524,Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4002,(R (R Z6640 u99 99) u108 108),(R u1 Z16 1)⟩,⟨(R u84 Z901 84),Z4810,(R Z7701 u108 108),(R u84 Z901 84)⟩,⟨Z1879,(R Z5458 u102 102),Z1879,Z1879⟩,⟨Z2878,(R (R Z5760 u106 106) u127 127),Z2878,Z2878⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4322,Z6820,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1124,(R Z4888 u127 127),Z1124,Z1124⟩,⟨(R Z2082 u102 102),(R (R Z5538 u93 93) u102 102),(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨(R u126 Z3200 126),(R Z5854 u51 51),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z450,(R Z4473 u106 106),Z7047,Z450⟩,⟨(R u92 Z1372 92),Z5278,(R u92 Z1372 92),(R u92 Z1372 92)⟩,⟨Z2334,(R Z5614 u106 106),Z2334,Z2334⟩,⟨Z3445,(R Z6088 u108 108),Z3445,Z3445⟩⟩,⟨⟨(R u78 Z681 78),Z4616,Z7347,(R u78 Z681 78)⟩,⟨(R u92 Z1649 92),(R Z5373 u106 106),(R u92 Z1649 92),(R u92 Z1649 92)⟩,⟨Z2560,(R Z5693 u51 51),Z2560,Z2560⟩,⟨Z3665,(R Z6334 u108 108),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4044,Z6708,(R u65 Z33 65)⟩,⟨(R u84 Z947 84),Z4830,(R Z7791 u108 108),(R u84 Z947 84)⟩,⟨Z1925,Z5478,Z1925,Z1925⟩,⟨(R Z2930 u116 116),(R Z5777 u106 106),(R Z2930 u116 116),(R Z2930 u116 116)⟩⟩,⟨⟨(R u7 Z310 7),Z4360,Z6857,(R u7 Z310 7)⟩,⟨Z1184,Z5199,Z1184,Z1184⟩,⟨Z2151,(R Z5560 u93 93),Z2151,Z2151⟩,⟨(R u126 Z3306 126),(R Z5870 u127 127),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z512,(R Z4524 u102 102),(R Z7152 u99 99),Z512⟩,⟨(R u92 Z1439 92),Z5310,(R u92 Z1439 92),(R u92 Z1439 92)⟩,⟨Z2404,Z5636,Z2404,Z2404⟩,⟨Z3517,(R Z6144 u99 99),Z3517,Z3517⟩⟩,⟨⟨(R u7 Z716 7),Z4667,(R Z7475 u108 108),(R u7 Z716 7)⟩,⟨Z1729,Z5397,Z1729,Z1729⟩,⟨(R (R Z2663 u99 99) u116 116),(R (R Z5710 u102 102) u106 106),(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩,⟨Z3763,Z6408,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4218,Z6752,(R u65 Z66 65)⟩,⟨Z1028,(R Z4848 u127 127),Z1028,Z1028⟩,⟨(R u71 Z2007 71),(R Z5501 u51 51),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2959 121),Z5798,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4393 u93 93),Z6911,(R u7 Z339 7)⟩,⟨Z1228,(R Z5227 u93 93),Z1228,Z1228⟩,⟨(R (R Z2239 u99 99) u108 108),(R Z5581 u93 93),(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,⟨Z3351,Z5988,Z3351,Z3351⟩⟩,⟨⟨Z550,(R Z4560 u106 106),Z7221,Z550⟩,⟨Z1555,(R (R Z5330 u93 93) u106 106),Z1555,Z1555⟩,⟨(R (R Z2451 u79 79) u127 127),(R Z5654 u102 102),(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,⟨Z3566,Z6210,Z3566,Z3566⟩⟩,⟨⟨(R u78 Z797 78),(R (R Z4708 u51 51) u127 127),Z7552,(R u78 Z797 78)⟩,⟨(R Z1790 u51 51),(R Z5422 u93 93),(R Z1790 u51 51),(R Z1790 u51 51)⟩,⟨(R (R Z2744 u54 54) u61 61),(R (R Z5727 u51 51) u102 102),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3827,Z6484,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4275 u106 106),Z6776,(R Z162 u20 20)⟩,⟨Z1082,(R Z4865 u106 106),Z1082,Z1082⟩,⟨Z2048,(R Z5517 u93 93),Z2048,Z2048⟩,⟨(R u121 Z3046 121),(R Z5828 u51 51),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4426 u102 102),Z6976,(R u71 Z370 71)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5259 u102 102),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2256,(R (R Z5598 u102 102) u106 106),Z2256,Z2256⟩,⟨Z3390,Z6040,Z3390,Z3390⟩⟩,⟨⟨(R u92 Z578 92),(R Z4582 u106 106),(R Z7275 u99 99),(R u92 Z578 92)⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),Z5354,(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨(R (R Z2503 u108 108) u110 110),(R Z5670 u106 106),(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,⟨Z3613,Z6276,Z3613,Z3613⟩⟩,⟨⟨(R u65 Z854 65),Z4787,(R Z7627 u108 108),(R u65 Z854 65)⟩,⟨Z1833,(R Z5438 u51 51),Z1833,Z1833⟩,⟨Z2827,(R (R Z5743 u51 51) u102 102),Z2827,Z2827⟩,⟨Z3868,Z6578,Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4009 u106 106),Z6654,(R u65 Z20 65)⟩,⟨(R u84 Z905 84),(R (R Z4815 u93 93) u102 102),Z7718,(R u84 Z905 84)⟩,⟨Z1893,(R Z5462 u102 102),Z1893,Z1893⟩,⟨(R u52 Z2897 52),(R Z5765 u106 106),(R u52 Z2897 52),(R u52 Z2897 52)⟩⟩,⟨⟨(R Z269 u14 14),(R Z4331 u106 106),Z6826,(R Z269 u14 14)⟩,⟨Z1128,(R Z4893 u127 127),Z1128,Z1128⟩,⟨(R u57 Z2099 57),(R (R Z5542 u93 93) u106 106),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u126 Z3206 126),Z5858,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R Z461 u14 14),Z4486,Z7076,(R Z461 u14 14)⟩,⟨Z1393,Z5289,Z1393,Z1393⟩,⟨(R Z2344 u110 110),Z5619,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3470,Z6104,Z3470,Z3470⟩⟩,⟨⟨(R u78 Z690 78),(R Z4630 u51 51),Z7383,(R u78 Z690 78)⟩,⟨(R u1 Z1663 1),(R (R Z5377 u51 51) u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2596,(R Z5698 u51 51),Z2596,Z2596⟩,⟨Z3696,Z6356,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4191,(R Z6724 u99 99),(R u1 Z37 1)⟩,⟨(R u92 (R u84 Z998 84) 92),Z4834,(R Z7808 u108 108),(R u92 (R u84 Z998 84) 92)⟩,⟨(R u46 Z1933 46),(R Z5483 u51 51),(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R u57 Z2946 57),(R (R Z5781 u51 51) u106 106),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4368 u127 127),(R Z6864 u99 99),(R u7 Z317 7)⟩,⟨Z1202,(R Z5208 u93 93),Z1202,Z1202⟩,⟨Z2190,(R (R Z5565 u93 93) u127 127),Z2190,Z2190⟩,⟨Z3319,Z5956,Z3319,Z3319⟩⟩,⟨⟨Z519,(R (R Z4534 u51 51) u102 102),Z7160,Z519⟩,⟨Z1461,Z5315,Z1461,Z1461⟩,⟨Z2415,Z5640,Z2415,Z2415⟩,⟨Z3524,(R Z6154 u108 108),Z3524,Z3524⟩⟩,⟨⟨(R u7 Z723 7),Z4681,Z7503,(R u7 Z723 7)⟩,⟨(R (R Z1759 u102 102) u106 106),(R Z5403 u51 51),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R u52 Z2678 52),(R (R Z5714 u102 102) u106 106),(R u52 Z2678 52),(R u52 Z2678 52)⟩,⟨Z3780,Z6432,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4236 u51 51),Z6758,(R u65 Z70 65)⟩,⟨Z1044,(R Z4853 u102 102),Z1044,Z1044⟩,⟨(R u71 Z2019 71),(R Z5505 u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2963 121),Z5803,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4399 u93 93),Z6924,(R u7 Z343 7)⟩,⟨(R u57 Z1242 57),(R Z5236 u102 102),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2244,(R (R Z5585 u93 93) u127 127),Z2244,Z2244⟩,⟨Z3357,(R Z6004 u99 99),Z3357,Z3357⟩⟩,⟨⟨Z557,(R Z4564 u106 106),Z7232,Z557⟩,⟨Z1559,(R Z5334 u93 93),Z1559,Z1559⟩,⟨(R u46 Z2455 46),(R (R Z5658 u51 51) u102 102),(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨Z3572,Z6224,Z3572,Z3572⟩⟩,⟨⟨Z802,(R Z4720 u127 127),Z7582,Z802⟩,⟨Z1820,(R (R Z5426 u51 51) u93 93),Z1820,Z1820⟩,⟨Z2767,(R (R Z5731 u102 102) u127 127),Z2767,Z2767⟩,⟨Z3835,(R Z6506 u99 99),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4289,(R Z6789 u108 108),(R Z166 u20 20)⟩,⟨(R (R Z1101 u30 30) u54 54),Z4870,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2061,(R (R Z5521 u93 93) u102 102),Z2061,Z2061⟩,⟨(R u121 Z3059 121),(R Z5836 u127 127),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4431 u106 106),Z6986,(R u1 Z398 1)⟩,⟨(R u92 Z1328 92),(R (R Z5263 u51 51) u102 102),(R u92 Z1328 92),(R u92 Z1328 92)⟩,⟨Z2260,(R Z5602 u102 102),Z2260,Z2260⟩,⟨Z3415,Z6052,Z3415,Z3415⟩⟩,⟨⟨(R u92 Z589 92),(R (R Z4588 u106 106) u127 127),(R Z7283 u108 108),(R u92 Z589 92)⟩,⟨Z1606,Z5361,Z1606,Z1606⟩,⟨(R u57 Z2512 57),Z5676,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3617,Z6294,Z3617,Z3617⟩⟩,⟨⟨Z869,Z4792,(R Z7653 u99 99),Z869⟩,⟨(R u52 Z1837 52),(R Z5443 u102 102),(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨Z2839,(R Z5747 u102 102),Z2839,Z2839⟩,⟨Z3882,Z6592,Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4020,Z6664,(R u65 Z25 65)⟩,⟨Z910,(R Z4822 u93 93),(R Z7772 u108 108),Z910⟩,⟨Z1909,(R Z5466 u106 106),Z1909,Z1909⟩,⟨Z2914,(R (R Z5769 u51 51) u106 106),Z2914,Z2914⟩⟩,⟨⟨(R u78 Z290 78),Z4343,(R Z6835 u108 108),(R u78 Z290 78)⟩,⟨(R u7 Z1139 7),Z4898,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2125 121),(R (R Z5548 u93 93) u106 106),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z5862 u127 127),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u78 Z477 78),Z4506,Z7112,(R u78 Z477 78)⟩,⟨(R u92 (R u84 Z1428 84) 92),Z5301,(R u92 (R u84 Z1428 84) 92),(R u92 (R u84 Z1428 84) 92)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z5626,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3489,Z6114,Z3489,Z3489⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),Z4640,(R Z7419 u108 108),(R (R u78 Z701 78) u110 110)⟩,⟨(R u65 Z1695 65),(R (R Z5381 u106 106) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2610 u116 116),Z5702,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3716,(R Z6374 u99 99),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4199 u93 93),Z6733,(R u1 Z41 1)⟩,⟨(R u92 (R u84 Z1004 84) 92),(R Z4838 u102 102),(R Z7833 u108 108),(R u92 (R u84 Z1004 84) 92)⟩,⟨(R u7 Z1986 7),Z5492,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2950 121),(R (R Z5785 u106 106) u127 127),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4379 u93 93) u102 102),(R Z6870 u108 108),(R u71 Z326 71)⟩,⟨(R u84 Z1219 84),Z5214,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2198,(R (R Z5571 u93 93) u127 127),Z2198,Z2198⟩,⟨Z3323,Z5968,Z3323,Z3323⟩⟩,⟨⟨(R Z540 u79 79),(R Z4545 u102 102),Z7182,(R Z540 u79 79)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5319,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2423,(R Z5644 u51 51),Z2423,Z2423⟩,⟨Z3531,Z6176,Z3531,Z3531⟩⟩,⟨⟨Z775,(R Z4691 u127 127),Z7516,Z775⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5410 u51 51),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u52 (R (R Z2690 u20 20) u51 51) 52),(R Z5719 u102 102),(R u52 (R (R Z2690 u20 20) u51 51) 52),(R u52 (R (R Z2690 u20 20) u51 51) 52)⟩,⟨Z3800,Z6452,Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4252 u127 127),Z6763,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1056,(R Z4857 u102 102),Z1056,Z1056⟩,⟨Z2031,(R Z5509 u93 93),Z2031,Z2031⟩,⟨(R u126 (R u121 Z2998 121) 126),(R (R Z5810 u51 51) u127 127),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4407 u93 93),Z6931,(R u71 Z362 71)⟩,⟨(R u121 Z1271 121),(R Z5246 u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2248,Z5589,Z2248,Z2248⟩,⟨Z3375,Z6012,Z3375,Z3375⟩⟩,⟨⟨(R Z569 u28 28),(R (R Z4569 u51 51) u106 106),(R Z7258 u99 99),(R Z569 u28 28)⟩,⟨Z1565,(R Z5342 u106 106),Z1565,Z1565⟩,⟨Z2463,(R (R Z5662 u102 102) u127 127),Z2463,Z2463⟩,⟨Z3589,Z6244,Z3589,Z3589⟩⟩,⟨⟨(R u1 Z817 1),(R Z4728 u127 127),Z7606,(R u1 Z817 1)⟩,⟨(R u52 Z1824 52),(R (R Z5430 u93 93) u127 127),(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R u126 Z2800 126),(R Z5735 u102 102),(R u126 Z2800 126),(R u126 Z2800 126)⟩,⟨Z3858,Z6516,Z3858,Z3858⟩⟩⟩,⟨⟨⟨Z189,Z4306,Z6800,Z189⟩,⟨Z1106,Z4874,Z1106,Z1106⟩,⟨Z2074,(R Z5530 u93 93),Z2074,Z2074⟩,⟨(R u52 Z3079 52),Z5840,(R u52 Z3079 52),(R u52 Z3079 52)⟩⟩,⟨⟨(R u65 Z422 65),Z4437,Z7004,(R u65 Z422 65)⟩,⟨Z1358,(R (R Z5267 u102 102) u127 127),Z1358,Z1358⟩,⟨(R u46 Z2296 46),(R Z5606 u102 102),(R u46 Z2296 46),(R u46 Z2296 46)⟩,⟨Z3425,Z6068,Z3425,Z3425⟩⟩,⟨⟨(R Z620 u14 14),Z4599,Z7301,(R Z620 u14 14)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5365 u102 102),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u121 Z2535 121),(R Z5682 u51 51),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3633,Z6306,Z3633,Z3633⟩⟩,⟨⟨Z884,(R Z4798 u127 127),Z7661,Z884⟩,⟨(R (R (R Z1868 u99 99) u108 108) u116 116),(R Z5449 u51 51),(R (R (R Z1868 u99 99) u108 108) u116 116),(R (R (R Z1868 u99 99) u108 108) u116 116)⟩,⟨Z2854,(R (R Z5752 u102 102) u127 127),Z2854,Z2854⟩,⟨Z3966,(R Z6614 u108 108),Z3966,Z3966⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35439 ok35439)
