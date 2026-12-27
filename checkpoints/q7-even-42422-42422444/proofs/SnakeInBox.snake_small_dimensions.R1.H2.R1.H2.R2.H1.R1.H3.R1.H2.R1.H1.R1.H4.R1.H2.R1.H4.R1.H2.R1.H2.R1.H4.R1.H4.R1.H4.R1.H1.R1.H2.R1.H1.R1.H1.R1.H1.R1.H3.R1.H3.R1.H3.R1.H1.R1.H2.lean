import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s19094 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1130488178260787212) (lf 155653) (lf 155653)) (lf 12282388643) (lf 55531914428452) (lf 9150548925446248644652)) (node (node (lf 5436219409) (lf 1130512369261789222) (lf 5436219409) (lf 5436219409)) (lf 35738289045536) (lf 1974385) (lf 128655075131446)) (node (node (lf 18143888236565) (lf 7231916385199915925512) (lf 18143888236565) (lf 18143888236565)) (lf 121510062301387) (lf 7449862207) (lf 12885639232)) (node (node (lf 7046750217) (lf 8560262117887677497380) (lf 7046750217) (lf 7046750217)) (lf 9076770979996205891734) (lf 12885426187) (lf 9150539935839179931724))) (node (node (node (lf 4630585349) (lf 1130500273425743892) (lf 4630585349) (lf 4630585349)) (lf 3691307031) (lf 8781695141208057757862) (lf 7527136372163099492404)) (node (node (lf 10182981046450943836164) (lf 1130514568956166192) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 14161584323) (lf 2023669) (lf 9150548930943806783542)) (node (node (lf 2080595991) (lf 7969759128750899150860) (lf 2080595991) (lf 2080595991)) (lf 7449747535) (lf 3162383) (lf 8634040102376557953088)) (node (node (lf 102815948431523) (lf 8560289140584953397286) (lf 102815948431523) (lf 102815948431523)) (lf 16711950553) (lf 8855274910680699322396) (lf 9150639019429028773972))) (node (node (node (lf 581639) (lf 1130496975293464602) (lf 581639) (lf 581639)) (lf 532533) (lf 16108036326) (lf 8634040095779488186420)) (node (node (lf 14429905047) (lf 1130525565549002822) (lf 14429905047) (lf 14429905047)) (lf 112163408068740) (lf 2007221) (lf 8855301948771138011194)) (node (node (lf 2886000675) (lf 7969741119849947774998) (lf 2886000675) (lf 2886000675)) (lf 15034097868) (lf 3162407) (lf 123159530176596)) (node (lf 130304007577765) (lf 6510338139) (lf 9150539909450900865052) (lf 1117021358502264922))) (node (node (node (lf 94568470126724) (lf 1130514567882424352) (lf 94568470126724) (lf 94568470126724)) (lf 1564735) (lf 15906726093) (lf 8855274924974350483510)) (node (node (lf 118757994430600) (lf 6125057697579801018376) (lf 118757994430600) (lf 118757994430600)) (lf 58829979623499) (lf 2039929) (lf 9150548933142830039098)) (node (node (lf 810742502000967812) (lf 8560262112390119358490) (lf 810742502000967812) (lf 810742502000967812)) (lf 46734747664404) (lf 3227975) (lf 16643981402)) (node (lf 7583703085) (lf 1013431976714698912) (lf 8264952087519248678956) (lf 1130485978969063432)))) (node (node (node (node (lf 548899) (lf 1130496974353940492) (lf 548899) (lf 548899)) (lf 3557187621) (lf 61029942616103) (lf 9150593961442522431532)) (node (node (lf 1812127763) (lf 1130531060959739942) (lf 1812127763) (lf 1812127763)) (lf 12953567392) (lf 62129386946608) (lf 918834385582129206)) (node (node (lf 17594132414484) (lf 7969786148149640167432) (lf 17594132414484) (lf 17594132414484)) (lf 114912724033677) (lf 3187075) (lf 128655746220096)) (node (node (lf 860197) (lf 8560054953404329705510) (lf 860197) (lf 860197)) (lf 53332287348821) (lf 9150359765465805717532) (lf 1117004865827799116))) (node (node (node (lf 10000343173) (lf 1130491477466808342) (lf 10000343173) (lf 10000343173)) (lf 855784546461073558) (lf 1908841) (lf 116560312827956)) (node (node (lf 14295474325) (lf 1130534360165761072) (lf 14295474325) (lf 14295474325)) (lf 15235342531) (lf 2023651) (lf 1116992771199811638)) (node (node (lf 6375596055) (lf 8560262104693537964044) (lf 6375596055) (lf 6375596055)) (lf 6375989319) (lf 3293455) (lf 1116998268757950528)) (node (node (lf 1053944578930204834) (lf 8560262121186212380714) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 51683154083914) (lf 8633941003393546321948) (lf 1008923970986836054))) (node (node (node (lf 106507) (lf 1130512368456482842) (lf 106507) (lf 106507)) (lf 1405189058732671028) (lf 61030076801099) (lf 8634085131775761973300)) (node (node (lf 14563860629) (lf 1130525565817438282) (lf 14563860629) (lf 14563860629)) (lf 12027664488512300269574) (lf 8121147447) (lf 12482986042)) (node (node (lf 11476967587) (lf 8781442895090918227990) (lf 11476967587) (lf 11476967587)) (lf 6107603027) (lf 3195179) (lf 131955623329876)) (node (lf 1450155) (lf 1835231) (lf 1116978477548650524) (lf 9150621011627589025888))) (node (node (node (lf 253963) (lf 1130494776941264932) (lf 253963) (lf 253963)) (lf 4228341815) (lf 15906480301) (lf 864791190053584950)) (node (node (lf 50031738740763) (lf 6272640657369000624136) (lf 50031738740763) (lf 50031738740763)) (lf 129206375243971) (lf 136905775456473) (lf 1080966172667232314)) (node (node (lf 98967590576260) (lf 8560262115688654241824) (lf 98967590576260) (lf 98967590576260)) (lf 9003002017000365523092) (lf 3244369) (lf 131956428636256)) (node (lf 16174686381) (lf 6913040483) (lf 100067101294636) (lf 1130494775062216712)))) (node (node (node (node (lf 1597573) (lf 1130514566540247052) (lf 1597573) (lf 1597573)) (lf 99517816152213) (lf 4353927054535982596134) (lf 7084369478396991160372)) (node (node (lf 10403111059) (lf 1130511270018580522) (lf 10403111059) (lf 10403111059)) (lf 4765294659) (lf 1085498367919587536) (lf 954863183272247350)) (node (node (lf 88521223348365) (lf 7969849198544423469064) (lf 88521223348365) (lf 88521223348365)) (lf 8117504253868195217548) (lf 3350935) (lf 9150503900445091135552)) (node (node (lf 860169) (lf 8560081975002093977638) (lf 860169) (lf 860169)) (lf 123709622509781) (lf 8486322014807327686684) (lf 8486466160781729382484))) (node (node (node (lf 11074117765) (lf 1130507970141470742) (lf 11074117765) (lf 11074117765)) (lf 1107989974220062870) (lf 7584161895) (lf 12080414772)) (node (node (lf 99516339626117) (lf 1130517868430622782) (lf 99516339626117) (lf 99516339626117)) (lf 1613893) (lf 2056403) (lf 1116992771199893558)) (node (node (lf 10625612834976808796176) (lf 8560081965106489327636) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 62128917192783) (lf 3227927) (lf 9150620994035402981440)) (node (node (lf 24741897609229) (lf 8781695110963702595632) (lf 24741897609229) (lf 24741897609229)) (lf 15101305037) (lf 10469720092) (lf 9150621006130030886998))) (node (node (node (lf 1155085) (lf 1130525562596212762) (lf 1155085) (lf 1155085)) (lf 32439015923739) (lf 60480320978986) (lf 9150639001836842729524)) (node (node (lf 14563942549) (lf 1130534363252768862) (lf 14563942549) (lf 14563942549)) (lf 127008023044291) (lf 7986798679) (lf 128655343566906)) (node (node (lf 15235080355) (lf 6125057707475405668378) (lf 15235080355) (lf 15235080355)) (lf 14295916691) (lf 3227961) (lf 14362116182)) (node (lf 1400999) (lf 53332689952801) (lf 1116978477548732444) (lf 1117019159478976612))) (node (node (node (lf 2214731789) (lf 1130512369127571492) (lf 2214731789) (lf 2214731789)) (lf 12953575611) (lf 7584211047) (lf 9150449851752004452406)) (node (node (lf 85232590957989897410068490) (lf 7453232278088559411208) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (lf 15705145547) (lf 2056427) (lf 8855473085556978401338)) (node (node (lf 15503646887) (lf 8560036937906308562980) (lf 15503646887) (lf 15503646887)) (lf 52232641372183) (lf 3252619) (lf 16107044964)) (node (lf 3691421747) (lf 15772475619) (lf 837764094731173932) (lf 1130512367248523272)))) (node (node (node (node (lf 106663500726404) (lf 1130485979774369812) (lf 106663500726404) (lf 106663500726404)) (lf 134152566636692) (lf 128108608413863) (lf 9150404814656219037748)) (node (node (lf 1220629) (lf 1130525563669954602) (lf 1220629) (lf 1220629)) (lf 5570650179) (lf 974947) (lf 8265105215404137693238)) (node (node (lf 990879889489035404) (lf 8781695088973470040072) (lf 990879889489035404) (lf 990879889489035404)) (lf 8707854109071898083468) (lf 3260681) (lf 8634031095177303195712)) (node (node (lf 10994520700901422022666) (lf 8191210143922015158310) (lf 10994520700901422022666) (lf 10994520700901422022666)) (lf 16711885015) (lf 102265050841116) (lf 1008922871475208276))) (node (node (node (lf 13221798021) (lf 1130534358420930582) (lf 13221798021) (lf 13221798021)) (lf 8120623157) (lf 8121032805) (lf 136351522422836)) (node (node (lf 10256777031044682629126) (lf 1130525565414785092) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 11953940561512599404548) (lf 1728691) (lf 105565599039546)) (node (node (lf 12953329821) (lf 6493947550754970746902) (lf 12953329821) (lf 12953329821)) (lf 101553901350691461298487312) (lf 3244315) (lf 126457528238156)) (node (node (lf 26391299260428) (lf 8560262136579375169606) (lf 26391299260428) (lf 26391299260428)) (lf 14832738461) (lf 128653330300956) (lf 136347495727194))) (node (node (node (lf 81000833945388945089052676) (lf 1130496975696117792) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 105015911276699) (lf 9224444023324234498218) (lf 7527109351664846848054)) (node (node (lf 972865490509791368) (lf 6051207670890045292552) (lf 972865490509791368) (lf 972865490509791368)) (lf 15436792007) (lf 16712130743) (lf 8633995063081749282874)) (node (node (lf 6778429477) (lf 7305703371390492999706) (lf 6778429477) (lf 6778429477)) (lf 1744981) (lf 3277119) (lf 819290)) (node (lf 1958055) (lf 123710025179345) (lf 9150666010240467468316) (lf 9150666050922397696102))) (node (node (node (lf 3288473609) (lf 1130534359360454692) (lf 3288473609) (lf 3288473609)) (lf 4362592305) (lf 16175194347) (lf 12214550582)) (node (node (lf 12483526811) (lf 8560036922513145774088) (lf 12483526811) (lf 12483526811)) (lf 44535388921869) (lf 1941725) (lf 9150666026733141884986)) (node (node (lf 401447) (lf 8560081973902582349860) (lf 401447) (lf 401447)) (lf 122609976533143) (lf 837769590141796359) (lf 136354877866086)) (node (lf 12550840499) (lf 15772442787) (lf 864785693166534700) (lf 1130531058946473992))))) (node (node (node (node (node (lf 548869) (lf 1130491476795719692) (lf 548869) (lf 548869)) (lf 12550824099) (lf 57181383196708) (lf 1035922479141044268)) (node (node (lf 1204243) (lf 1130514568285077542) (lf 1204243) (lf 1204243)) (lf 106115691323553) (lf 62129856716849) (lf 131953610063926)) (node (node (lf 18143888236557) (lf 7305703361494888349704) (lf 18143888236557) (lf 18143888236557)) (lf 114912724082829) (lf 7919747166) (lf 123158187999296)) (node (node (lf 401445) (lf 8560289139485441769508) (lf 401445) (lf 401445)) (lf 9076798002144061472918) (lf 1035945568885194763) (lf 9150548943038434689100))) (node (node (node (lf 1409392645) (lf 1130514567077117972) (lf 1409392645) (lf 1409392645)) (lf 34638307581975) (lf 9076843046387410583718) (lf 8265006135112823734324)) (node (node (lf 12147925139) (lf 1130517867491098672) (lf 12147925139) (lf 12147925139)) (lf 15235326147) (lf 2056437) (lf 1035927976699183158)) (node (node (lf 4228112411) (lf 7969786150348663422988) (lf 4228112411) (lf 4228112411)) (lf 5302214727) (lf 3211535) (lf 9150548936441364922432)) (node (node (lf 129204227498147) (lf 8781695105466144456742) (lf 129204227498147) (lf 129204227498147)) (lf 1117015867454570708) (lf 9150422815860589019164) (lf 9150666041026793046100))) (node (node (node (lf 1122313) (lf 1130500273828397082) (lf 1122313) (lf 1122313)) (lf 8120705077) (lf 16644907238) (lf 1008905279020679220)) (node (node (lf 117659959222418) (lf 1130531063107223622) (lf 117659959222418) (lf 117659959222418)) (lf 116561454579844) (lf 2023543) (lf 9150449853951027707962)) (node (node (lf 3422904355) (lf 6494019608349008805910) (lf 3422904355) (lf 3422904355)) (lf 16107962577) (lf 3227943) (lf 14227898452)) (node (lf 792728653582860428) (lf 6510338135) (lf 8265105201110486532124) (lf 1117024657037197402))) (node (node (node (lf 112160656171140) (lf 1130517866417356832) (lf 112160656171140) (lf 112160656171140)) (lf 35738356244535) (lf 15906726061) (lf 9150422830154240180278)) (node (node (lf 1269787) (lf 7969732104954111623176) (lf 1269787) (lf 1269787)) (lf 58829979639883) (lf 8121147481) (lf 1008908577555562554)) (node (node (lf 98967590576290) (lf 6125057710773940551712) (lf 98967590576290) (lf 98967590576290)) (lf 9003002018649834406084) (lf 3342663) (lf 15033204832)) (node (lf 62126769446957) (lf 1013431976446263456) (lf 9150395803058917769260) (lf 1130488177992351752)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1130500272888872972) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 3557187605) (lf 57731273252903) (lf 1116987273641754668)) (node (node (lf 10134659219) (lf 1130534359494672422) (lf 10134659219) (lf 10134659219)) (lf 106115624206496) (lf 132507192074417) (lf 8486421108292781178934)) (node (node (lf 88521223397525) (lf 8191147077034557440008) (lf 88521223397525) (lf 88521223397525)) (lf 121510062301325) (lf 3195139) (lf 131954281152576)) (node (node (lf 401417) (lf 7453277330577507614758) (lf 401417) (lf 401417)) (lf 66526426882133) (lf 98966515908636) (lf 9150621000632472748108))) (node (node (node (lf 11074084997) (lf 1130494776001740822) (lf 11074084997) (lf 11074084997)) (lf 1107989974220161190) (lf 62129454243941) (lf 117659824472116)) (node (node (lf 12147925125) (lf 1130511271360757822) (lf 12147925125) (lf 12147925125)) (lf 14161633475) (lf 2023635) (lf 8486511180285328752694)) (node (node (lf 6375858207) (lf 8191102047635353419796) (lf 6375858207) (lf 6375858207)) (lf 7449731143) (lf 3326223) (lf 9150593972437638709312)) (node (node (lf 1417261) (lf 7969849220534656024624) (lf 1417261) (lf 1417261)) (lf 51683154083866) (lf 9150449837458353291292) (lf 8855446079352376918102))) (node (node (node (lf 221195) (lf 1130514567479771162) (lf 221195) (lf 221195)) (lf 1531963) (lf 61030076604459) (lf 9150593965840568942644)) (node (node (lf 10805764233) (lf 1130534361910591562) (lf 10805764233) (lf 10805764233)) (lf 12027736546106338197510) (lf 974951) (lf 123157785346106)) (node (node (lf 12013838499) (lf 7453340372176197894166) (lf 12013838499) (lf 12013838499)) (lf 6107619411) (lf 3260715) (lf 136353669906516)) (node (lf 1450151) (lf 15034212566) (lf 1008892085149630492) (lf 9150639026026098540640))) (node (node (node (lf 647199) (lf 1130496975964553252) (lf 647199) (lf 647199)) (lf 4228341791) (lf 1080994218401956012) (lf 864791190724673590)) (node (node (lf 85231410240267290920763402) (lf 6494001586253917896712) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 128656552321218) (lf 136905708437736) (lf 9150593969139103825978)) (node (node (lf 6912663591) (lf 7231871364596804927524) (lf 6912663591) (lf 6912663591)) (lf 9003002018649834291348) (lf 3342673) (lf 136354475212896)) (node (lf 16174817457) (lf 7181475939) (lf 7084387488397454164012) (lf 1130496974085505032)))) (node (node (node (node (lf 1335443) (lf 1130517865075179532) (lf 1335443) (lf 1335443)) (lf 134152566751396) (lf 128108608643239) (lf 100067638165556)) (node (node (lf 12013723795) (lf 1130512369530224682) (lf 12013723795) (lf 12013723795)) (lf 5033730115) (lf 1085498367919587504) (lf 8486457137089800208438)) (node (node (lf 990879889489084564) (lf 8560145008904202862600) (lf 990879889489084564) (lf 990879889489084564)) (lf 8707800064226900869260) (lf 3178761) (lf 7896161332227578953792)) (node (node (lf 468400752076029960) (lf 8781442903887011250214) (lf 468400752076029960) (lf 468400752076029960)) (lf 14564384981) (lf 8633895967397272535068) (lf 9150548947436481200212))) (node (node (node (lf 13221601413) (lf 1130514567211335702) (lf 13221601413) (lf 13221601413)) (lf 9076653868811560468630) (lf 8121032807) (lf 126455917625396)) (node (node (lf 117110136348821) (lf 1130525565012131902) (lf 117110136348821) (lf 117110136348821)) (lf 55531042021443) (lf 2056371) (lf 8855473083357955145782)) (node (node (lf 10625756950164884652048) (lf 8781442893991406600212) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 62128917192781) (lf 3277079) (lf 9150639008433912496192)) (node (node (lf 26941055082509) (lf 8560262132181328658494) (lf 26941055082509) (lf 26941055082509)) (lf 15101304989) (lf 123155772080156) (lf 9150639020528540401750))) (node (node (node (lf 24740152582149) (lf 1130531060154433562) (lf 24740152582149) (lf 24740152582149)) (lf 34088820293674) (lf 131407411765419) (lf 9150666023434607001652)) (node (node (lf 14563844233) (lf 1130534363923857512) (lf 14563844233) (lf 14563844233)) (lf 14362927298) (lf 7986667575) (lf 131953878499386)) (node (node (lf 1351717) (lf 7010510430214329516058) (lf 1351717) (lf 1351717)) (lf 14430134467) (lf 3277113) (lf 128657222615126)) (node (lf 1564843) (lf 53332622901328) (lf 8634112140179386712092) (lf 1117021358502264932))) (node (node (node (lf 3288473613) (lf 1130525563267301412) (lf 3288473613) (lf 3288473613)) (lf 12953575607) (lf 7449960551) (lf 112162400469046)) (node (node (lf 102814874558611) (lf 7674593206973476683784) (lf 102814874558611) (lf 102814874558611)) (lf 128656552321218) (lf 2056379) (lf 9150620990736868098106)) (node (node (lf 126456052375714) (lf 7969759141945038684196) (lf 126456052375714) (lf 126456052375714)) (lf 4353854988144777773078) (lf 3187075) (lf 16643981412)) (node (lf 3959857203) (lf 15504007363) (lf 8633913990591875072044) (lf 1130514566271811592)))) (node (node (node (node (lf 1089541) (lf 1130488178797658132) (lf 1089541) (lf 1089541)) (lf 1499191) (lf 131407143297191) (lf 102266661453876)) (node (node (lf 46732801122323) (lf 1130534359763107882) (lf 46732801122323) (lf 46732801122323)) (lf 6644392003) (lf 811091) (lf 8486466144289054965814)) (node (node (lf 2214846491) (lf 6125057699778824273932) (lf 2214846491) (lf 2214846491)) (lf 5436465227) (lf 3178765) (lf 9150539929242110165056)) (node (node (lf 10994736881380184383498) (lf 8560145025396877279270) (lf 10994736881380184383498) (lf 10994736881380184383498)) (lf 136904298930389) (lf 7527109337371195686940) (lf 9150593983432754987092))) (node (node (node (lf 73735) (lf 1130491477735243802) (lf 73735) (lf 73735)) (lf 532535) (lf 8121098345) (lf 9150503893848021368884)) (node (node (lf 10256777044238822162438) (lf 1130534361507938372) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 117111747289283) (lf 9224480056518695862450) (lf 864793389076840506)) (node (node (lf 15100813469) (lf 7010456384819777716246) (lf 15100813469) (lf 15100813469)) (lf 12396716473473078771728) (lf 3178785) (lf 136353133035596)) (node (node (lf 97318390292645) (lf 8560262138778398425162) (lf 97318390292645) (lf 97318390292645)) (lf 1008927826794610844) (lf 136349911810076) (lf 1053968763756265562))) (node (node (node (lf 81000834017446539126980612) (lf 1130500274231050272) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 1126004372998078634) (lf 9224435015574619766954) (lf 837769592289312822)) (node (node (lf 118757994446996) (lf 6124994647185017716744) (lf 118757994446996) (lf 118757994446996)) (lf 126458200121538) (lf 16577781975) (lf 9150503897146556252218)) (node (node (lf 55528894341157) (lf 8191147086930162090010) (lf 55528894341157) (lf 55528894341157)) (lf 48933972254741) (lf 3350935) (lf 15435874394)) (node (lf 1958079) (lf 123710025179297) (lf 6715425585324827770924) (lf 9150666053121420951658))) (node (node (node (lf 5435957257) (lf 1130496976098770982) (lf 5435957257) (lf 5435957257)) (lf 4362592289) (lf 16175194343) (lf 123157516910646)) (node (node (lf 102265051635858) (lf 8781397851398063046664) (lf 102265051635858) (lf 102265051635858)) (lf 44535388872717) (lf 137455329968348) (lf 112163071557696)) (node (node (lf 3288653833) (lf 7969849213937586257956) (lf 3288653833) (lf 3288653833)) (lf 9076798002144061571270) (lf 864793387331960839) (lf 131957099724906)) (node (lf 12148170915) (lf 57731139264581) (lf 9150449846254446313516) (lf 1130534357481406472))))) (node (node (node (node (node (lf 286739) (lf 1130493675819008012) (lf 286739) (lf 286739)) (lf 12550824083) (lf 1892455) (lf 1116987273641672748)) (node (node (lf 1543675923) (lf 1130517866820010022) (lf 1543675923) (lf 1543675923)) (lf 106115624206496) (lf 62129789796432) (lf 136351656640566)) (node (node (lf 15944730714125) (lf 7453277314084833198088) (lf 15944730714125) (lf 15944730714125)) (lf 112713566560397) (lf 7919747134) (lf 12885721152)) (node (node (lf 3288637449) (lf 6494019617145101828134) (lf 3288637449) (lf 3288637449)) (lf 9076798001593970114710) (lf 94568469331996) (lf 1117004865827717196))) (node (node (node (lf 4630618117) (lf 1130525562193559572) (lf 4630618117) (lf 4630618117)) (lf 105015642841239) (lf 9076870068535266164902) (lf 9150449850652492824628)) (node (node (lf 14295408787) (lf 1130525564072607792) (lf 14295408787) (lf 14295408787)) (lf 13624729795) (lf 2007267) (lf 1053942375477100598)) (node (node (lf 6375596059) (lf 8560081960708442816524) (lf 6375596059) (lf 6375596059)) (lf 6375989323) (lf 3244303) (lf 1008911876090445888)) (node (node (lf 129205167038635) (lf 7969786166841337839658) (lf 129205167038635) (lf 129205167038635)) (lf 52232909840411) (lf 105563585773596) (lf 1080981565830021206))) (node (node (node (lf 1188959098322862084) (lf 1130507970409906202) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 991285) (lf 136355549880550) (lf 1116991671688183860)) (node (node (lf 10805764245) (lf 1130534361642156102) (lf 10805764245) (lf 10805764245)) (lf 116561924366468) (lf 991351) (lf 112162668904506)) (node (node (lf 6644129827) (lf 7453277321781414592534) (lf 6644129827) (lf 6644129827)) (lf 1728595) (lf 3260711) (lf 126458065109076)) (node (lf 1062946280693907620) (lf 6376087639) (lf 9150548916650155622428) (lf 1080987063388242016))) (node (node (node (lf 112161729912964) (lf 1130525562998865952) (lf 112161729912964) (lf 112161729912964)) (lf 4362592315) (lf 16175177933) (lf 105565330604086)) (node (node (lf 50029725442067) (lf 8191093033839028895752) (lf 50029725442067) (lf 50029725442067)) (lf 58829979607107) (lf 8121032793) (lf 1035930175722438714)) (node (node (lf 94569074278532) (lf 7969786161343779700768) (lf 94569074278532) (lf 94569074278532)) (lf 9003002018649834406036) (lf 3195211) (lf 126458870415456)) (node (lf 7583834161) (lf 1013430876934635680) (lf 6863008545114027376684) (lf 1130491476527284232)))) (node (node (node (node (lf 1204357) (lf 1130507969470382092) (lf 1204357) (lf 1204357)) (lf 3557072917) (lf 61029808136231) (lf 9150620983040286703660)) (node (node (lf 10403094675) (lf 1130500274902138922) (lf 10403094675) (lf 10403094675)) (lf 12953452704) (lf 132507057856721) (lf 8855355989767643299894)) (node (node (lf 88521223397517) (lf 8560081958509419560968) (lf 88521223397517) (lf 88521223397517)) (lf 121509793800333) (lf 3252619) (lf 136352327729216)) (node (node (lf 860209) (lf 7969786164642314584102) (lf 860209) (lf 860209)) (lf 66526963769431) (lf 100066027552796) (lf 9150639015030982262860))) (node (node (node (lf 13221568645) (lf 1130496975025029142) (lf 13221568645) (lf 13221568645)) (lf 1107989974220161174) (lf 7047274597) (lf 12080332852)) (node (node (lf 14295408773) (lf 1130512370872401982) (lf 14295408773) (lf 14295408773)) (lf 15235375299) (lf 2023603) (lf 8634085132875273601078)) (node (node (lf 1318945) (lf 6494019607249497178132) (lf 1318945) (lf 1318945)) (lf 7449862223) (lf 3227925) (lf 1116998268758032448)) (node (node (lf 26941055131685) (lf 8560145030894435418160) (lf 26941055131685) (lf 26941055131685)) (lf 50033282596890) (lf 116558702215196) (lf 9150593984532266614870))) (node (node (node (lf 352267) (lf 1130517866014703642) (lf 352267) (lf 352267)) (lf 34638576115739) (lf 58830516477995) (lf 1116991671688265780)) (node (node (lf 14563942551) (lf 1130525566220091472) (lf 14563942551) (lf 14563942551)) (lf 12027736550504854511622) (lf 974935) (lf 12483067962)) (node (node (lf 15235063971) (lf 7969849206241004863510) (lf 15235063971) (lf 15235063971)) (lf 14430150867) (lf 3309867) (lf 14362034262)) (node (lf 1564849) (lf 1827030) (lf 8634085118581622439964) (lf 9150666047623862812768))) (node (node (node (lf 9961593097067841011718) (lf 1130500274499485732) (lf 9961593097067841011718) (lf 9961593097067841011718)) (lf 11732417495893935570974) (lf 1957999) (lf 8633941017687197483062)) (node (node (lf 85232590831888008332066826) (lf 7010510420318724866056) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 13691871426) (lf 136905708437720) (lf 1116994970223149114)) (node (node (lf 10847144912192639614982) (lf 7674593222366639472676) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 1761367) (lf 3318163) (lf 15435874404)) (node (lf 132504104607917) (lf 6778806307) (lf 102266124582956) (lf 1130500272620437512)))) (node (node (node (node (lf 1597587) (lf 1130525561656688652) (lf 1597587) (lf 1597587)) (lf 134152566751380) (lf 131407277777095) (lf 819754094939258932)) (node (node (lf 12013756563) (lf 1130514568553513002) (lf 12013756563) (lf 12013756563)) (lf 5033746499) (lf 1085498367919390896) (lf 8855392018564662329398)) (node (node (lf 990879889489084556) (lf 8560262102494514708488) (lf 990879889489084556) (lf 990879889489084556)) (lf 8707854109071898132620) (lf 3211529) (lf 8265096213702441074752)) (node (node (lf 1400875) (lf 7453340380972290916390) (lf 1400875) (lf 1400875)) (lf 136904298930391) (lf 9150404801462079504412) (lf 1035944469373599828))) (node (node (node (lf 11074183301) (lf 1130517865746268182) (lf 11074183301) (lf 11074183301)) (lf 4362526773) (lf 66528037642341) (lf 128654940913716)) (node (node (lf 1237015) (lf 1130534361105285182) (lf 1237015) (lf 1237015)) (lf 55531042086981) (lf 1859795) (lf 8855491097756464660534)) (node (node (lf 87046201075363972919820304) (lf 8191210134026410508308) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 12396644407632502292496) (lf 3293463) (lf 9150666030031676768320)) (node (node (lf 26391299309604) (lf 8781695118660283990078) (lf 26391299309604) (lf 26391299309604)) (lf 14832804045) (lf 10469802012) (lf 1080987063388209242))) (node (node (node (lf 42334217805837) (lf 1130534358689366042) (lf 42334217805837) (lf 42334217805837)) (lf 34088820293658) (lf 129207851638955) (lf 7084387493895012302902)) (node (node (lf 14563942537) (lf 6124949611188743929864) (lf 14563942537) (lf 14563942537)) (lf 15436669122) (lf 16712130791) (lf 136351925076026)) (node (node (lf 3557138469) (lf 8191102050933888303130) (lf 3557138469) (lf 3557138469)) (lf 14430134419) (lf 3211583) (lf 136353804124246)) (node (lf 1958059) (lf 53332622901280) (lf 9150620974244193681436) (lf 1117024657037197412))) (node (node (node (lf 5435957261) (lf 1103509463061299236) (lf 5435957261) (lf 5435957261)) (lf 105565935583414) (lf 7449960527) (lf 116560447045686)) (node (node (lf 102265051635858) (lf 7969741112153366380552) (lf 102265051635858) (lf 102265051635858)) (lf 15705137346) (lf 2056429) (lf 8855491099955487916090)) (node (node (lf 319525) (lf 7969786163542802956324) (lf 319525) (lf 319525)) (lf 122610110881991) (lf 3219847) (lf 128658296356966)) (node (lf 3959873587) (lf 15504007331) (lf 9150422824656682041388) (lf 1130517864806744072)))) (node (node (node (node (lf 872488965) (lf 1130491477332590612) (lf 872488965) (lf 872488965)) (lf 4228309031) (lf 9076870068535266394310) (lf 8633913994989921583156)) (node (node (lf 46732801187861) (lf 1130507971886301232) (lf 46732801187861) (lf 46732801187861)) (lf 13356277955) (lf 811059) (lf 8634040096878999814198)) (node (node (lf 2214846487) (lf 7969732107153134878732) (lf 2214846487) (lf 2214846487)) (lf 5436465223) (lf 3195149) (lf 8265105220901695832128)) (node (node (lf 10994736881380117200906) (lf 8560226090190170095654) (lf 10994736881380117200906) (lf 10994736881380117200906)) (lf 15101272277) (lf 837755298638151708) (lf 1117009263874310228))) (node (node (node (lf 188423) (lf 1130493676758532122) (lf 188423) (lf 188423)) (lf 8120705079) (lf 136905372803303) (lf 963869282344288308)) (node (node (lf 10256777044239291965446) (lf 1130514570432561222) (lf 10256777044239291965446) (lf 10256777044239291965446)) (lf 117111747289221) (lf 2040053) (lf 8486367067296275890234)) (node (node (lf 123708011454621) (lf 8191048005539336503318) (lf 123708011454621) (lf 123708011454621)) (lf 132506252353741) (lf 3244321) (lf 117661971955796)) (node (node (lf 95119232770189) (lf 8560262142076933308496) (lf 95119232770189) (lf 95119232770189)) (lf 1826911) (lf 9150503880653881835548) (lf 1080990361923141722))) (node (node (node (lf 95118293049477) (lf 1130507970812559392) (lf 95118293049477) (lf 95118293049477)) (lf 1126004372998078618) (lf 9224444022773874507946) (lf 8486340043499488362550)) (node (node (lf 118757323341960) (lf 6125012661583527231496) (lf 118757323341960) (lf 118757323341960)) (lf 1663051) (lf 16577781943) (lf 8486457139288823463994)) (node (node (lf 99517413499043) (lf 8560081968405024210970) (lf 99517413499043) (lf 99517413499043)) (lf 48384216547396) (lf 3178821) (lf 15704342618)) (node (lf 1450033) (lf 123710025113761) (lf 7084360466799689891884) (lf 1130480481410842632))) (node (node (node (lf 3288604689) (lf 1130500274633703462) (lf 3288604689) (lf 3288604689)) (lf 35738356162593) (lf 16040943847) (lf 12214632502)) (node (node (lf 12483518610) (lf 6494019600652427411464) (lf 12483518610) (lf 12483518610)) (lf 43985633099788) (lf 7986864223) (lf 116561118134336)) (node (node (lf 319497) (lf 8560172045895129923620) (lf 319497) (lf 319497)) (lf 8191327264458147414166) (lf 1053944574500093959) (lf 136355146301546)) (node (lf 12148170899) (lf 57181383442500) (lf 136350985551916) (lf 1130484879725854732))))) (node (node (node (node (node (lf 548883) (lf 1130494775330652172) (lf 548883) (lf 548883)) (lf 1482805) (lf 61029942616135) (lf 1008900881242652716)) (node (node (lf 1812111379) (lf 1130525563401519142) (lf 1812111379) (lf 1812111379)) (lf 12953567408) (lf 62129789796400) (lf 7896125297933001785398)) (node (node (lf 18143888187405) (lf 7674638242969750470664) (lf 18143888187405) (lf 18143888187405)) (lf 121509793849485) (lf 7919616062) (lf 126456722931776)) (node (node (lf 303113) (lf 8191120071929467584550) (lf 303113) (lf 303113)) (lf 1777753) (lf 8633850931400998748188) (lf 9150593979034708475980))) (node (node (node (lf 9463472261) (lf 1130488178931875862) (lf 9463472261) (lf 9463472261)) (lf 105015642742935) (lf 9076870067985174806694) (lf 112162266251316)) (node (node (lf 12147990677) (lf 1130531061630828592) (lf 12147990677) (lf 12147990677)) (lf 14161600707) (lf 2056439) (lf 1080963973643976758)) (node (node (lf 4228112407) (lf 8191210129628363997196) (lf 4228112407) (lf 4228112407)) (lf 7449731147) (lf 3260687) (lf 1035933474257322048)) (node (node (lf 129205167022243) (lf 8560081977201117233194) (lf 129205167022243) (lf 129205167022243)) (lf 50033349713947) (lf 864776896402423836) (lf 1117010363385856086))) (node (node (node (lf 1122436) (lf 1130511268944838682) (lf 1122436) (lf 1122436)) (lf 991297) (lf 16644964585) (lf 1008905279289163828)) (node (node (lf 10134659209) (lf 1130517869235929162) (lf 10134659209) (lf 10134659209)) (lf 1630279) (lf 8121147479) (lf 116560715481146)) (node (node (lf 11208532131) (lf 7969786155846221561878) (lf 11208532131) (lf 11208532131)) (lf 5839167571) (lf 3309863) (lf 128657088397396)) (node (lf 1062946280693907596) (lf 15034212566) (lf 1053928081825939484) (lf 1117015860944076896))) (node (node (node (lf 253969) (lf 1130534359092019232) (lf 253969) (lf 253969)) (lf 4362592311) (lf 16175177901) (lf 7822284278442500816950)) (node (node (lf 50031738724379) (lf 8560027915313891016712) (lf 50031738724379) (lf 50031738724379)) (lf 99740291233317385788735498) (lf 66528373178456) (lf 1053944574500356154)) (node (node (lf 98967120789636) (lf 7969849211738563002400) (lf 98967120789636) (lf 98967120789636)) (lf 9002984002601856041108) (lf 3178833) (lf 128657893703776)) (node (lf 12953460909) (lf 1859683) (lf 7084369473998944649260) (lf 1130493675550572552)))) (node (node (node (node (lf 1335429) (lf 1130512367516958732) (lf 1335429) (lf 1335429)) (lf 29140413874196) (lf 4353927054535982596166) (lf 9150666019036560490540)) (node (node (lf 14161191059) (lf 1130507971483648042) (lf 14161191059) (lf 14161191059)) (lf 1597507) (lf 132506789224625) (lf 9150503894947532996662)) (node (node (lf 86322065875085) (lf 8781442887394336833544) (lf 86322065875085) (lf 86322065875085)) (lf 8707854109071898132676) (lf 3260675) (lf 8265060184905422045248)) (node (node (lf 7046832137) (lf 8191147093527231856678) (lf 7046832137) (lf 7046832137)) (lf 66526963769429) (lf 7527091322972686172188) (lf 9150666036628746534988))) (node (node (node (lf 10000375941) (lf 1130500273559961622) (lf 10000375941) (lf 10000375941)) (lf 1107986125593821334) (lf 66528037642343) (lf 123157382692916)) (node (node (lf 14295670933) (lf 1130514569895690302) (lf 14295670933) (lf 14295670933)) (lf 8338874188302428700867) (lf 2056419) (lf 1035927976699265078)) (node (node (lf 53330676293661) (lf 7453277320681902964756) (lf 53330676293661) (lf 53330676293661)) (lf 1712209) (lf 3162391) (lf 8634112159970596012096)) (node (node (lf 26941055131661) (lf 8560262124484747264048) (lf 26941055131661) (lf 26941055131661)) (lf 15101305045) (lf 117658213859356) (lf 1117010363385938006))) (node (node (node (lf 614411) (lf 1130522264061280282) (lf 614411) (lf 614411)) (lf 34638576050203) (lf 60480320979018) (lf 9150620987438333214772)) (node (node (lf 10805747849) (lf 1130534362313244752) (lf 10805747849) (lf 10805747849)) (lf 98531217821735768159698950) (lf 974903) (lf 126456320278586)) (node (node (lf 12013854883) (lf 8191210135125922136086) (lf 12013854883) (lf 12013854883)) (lf 14295916739) (lf 3178809) (lf 123159664394326)) (node (lf 1958065) (lf 1843297) (lf 9150593952646429409308) (lf 1080990361923141732))) (node (node (node (lf 1140957193) (lf 1130507971080994852) (lf 1140957193) (lf 1140957193)) (lf 106115691405495) (lf 7584211051) (lf 8855301946572114755638)) (node (node (lf 85232590957989897477251082) (lf 7305658325498614562824) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (lf 128656552321218) (lf 136905574121688) (lf 8634112156672061128762)) (node (node (lf 127005875298467) (lf 8191102056431446442020) (lf 127005875298467) (lf 127005875298467)) (lf 48934106488855) (lf 3285391) (lf 15704342628)) (node (lf 131954281685164) (lf 7181492323) (lf 7527109346167288709164) (lf 1130507969201946632)))) (node (node (node (node (lf 1597603) (lf 1130534357749841932) (lf 1597603) (lf 1597603)) (lf 1098977826827436180) (lf 131407277777063) (lf 8633895980591412068404)) (node (node (lf 14161240211) (lf 1130517867088445482) (lf 14161240211) (lf 14161240211)) (lf 5570617411) (lf 1085497268139327664) (lf 963870381855916086)) (node (node (lf 990878240020267148) (lf 8560289124092278980616) (lf 990878240020267148) (lf 990878240020267148)) (lf 8707854107422429315212) (lf 3227913) (lf 954868680830386240)) (node (node (lf 58827831877675) (lf 7969849215037097885734) (lf 58827831877675) (lf 58827831877675)) (lf 15101272279) (lf 7084387479601361141788) (lf 1117009263874228308))) (node (node (node (lf 13221666949) (lf 1130525562327777302) (lf 13221666949) (lf 13221666949)) (lf 450613) (lf 7584161893) (lf 131953475846196)) (node (node (lf 10256632915856606773254) (lf 1130512371275055172) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 55531042021381) (lf 1859763) (lf 9150639002936354357302)) (node (node (lf 10625756967207516225552) (lf 8560226080294565445652) (lf 10625756967207516225552) (lf 10625756967207516225552)) (lf 12396716465226540220432) (lf 3195163) (lf 117661435084876)) (node (node (lf 24741830492172) (lf 8560262135479863541828) (lf 24741830492172) (lf 24741830492172)) (lf 14832803997) (lf 126454307012636) (lf 1117015860944044122))) (node (node (node (lf 80999653353768227677749252) (lf 1130494776672829472) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 34088820228122) (lf 9224444023324234498250) (lf 102266795671606)) (node (node (lf 87970997764232) (lf 6493884492663606050824) (lf 87970997764232) (lf 87970997764232)) (lf 126458200121538) (lf 16712130775) (lf 918836584605384762)) (node (node (lf 6778363941) (lf 8560036932408750424090) (lf 6778363941) (lf 6778363941)) (lf 963886882651390098) (lf 3244351) (lf 15033172058)) (node (lf 1564839) (lf 53332622835744) (lf 9150638988642703196188) (lf 9150639029324633423974))) (node (node (node (lf 2214731785) (lf 1130531060825522212) (lf 2214731785) (lf 2214731785)) (lf 1581121) (lf 132507192090855) (lf 117659958689846)) (node (node (lf 10470252690) (lf 8191102041038283653128) (lf 10470252690) (lf 10470252690)) (lf 1679437) (lf 2056413) (lf 9150639005135377612858)) (node (node (lf 2617548809) (lf 8191147092427720228900) (lf 2617548809) (lf 2617548809)) (lf 122610110881943) (lf 837764092583575559) (lf 131956831289446)) (node (lf 12282405043) (lf 15772442819) (lf 105564659515436) (lf 1130525561388253192)))) (node (node (node (node (lf 1409359877) (lf 1130494775867523092) (lf 1409359877) (lf 1409359877)) (lf 4228309015) (lf 9076870068535266394278) (lf 105565196386356)) (node (node (lf 10182836931262867980292) (lf 1130512369932877872) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 13624713411) (lf 64877763379250) (lf 8855401025763917086774)) (node (node (lf 4228128799) (lf 8191102043237306908684) (lf 4228128799) (lf 4228128799)) (lf 6376005711) (lf 3244301) (lf 963875880085143616)) (node (node (lf 12550774955) (lf 8560262118987189125158) (lf 12550774955) (lf 12550774955)) (lf 16711885013) (lf 8633913981795782049820) (lf 9150621005030519259220))) (node (node (node (lf 319495) (lf 1130494776270176282) (lf 319495) (lf 319495)) (lf 991287) (lf 136355549880550) (lf 8265105214304626065460)) (node (node (lf 84023517546408279781031942) (lf 1130517868967493702) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 116561924366530) (lf 2007253) (lf 8633941019886220738618)) (node (node (lf 15101075617) (lf 7453232285785140805654) (lf 15101075617) (lf 15101075617)) (lf 131956429430988) (lf 3277089) (lf 14227816532)) (node (node (lf 97318390243469) (lf 8781695132953935151192) (lf 97318390243469) (lf 97318390243469)) (lf 53332690034775) (lf 8486457122796149047324) (lf 1080992560946430042))) (node (node (node (lf 112711552966797) (lf 1130512368859136032) (lf 112711552966797) (lf 112711552966797)) (lf 1126002723126591642) (lf 16175177963) (lf 8633913996089433210934)) (node (node (lf 118757994446984) (lf 8559982879317617229832) (lf 118757994446984) (lf 118757994446984)) (lf 50033081294923) (lf 16577650871) (lf 9150539925943575281722)) (node (node (lf 99517413499013) (lf 8191210137324945391642) (lf 99517413499013) (lf 99517413499013)) (lf 48384216547348) (lf 3162439) (lf 16107044954)) (node (lf 4362477613) (lf 1013431976714764448) (lf 98967589650476) (lf 1130484879457419272))) (node (node (node (lf 5436088337) (lf 1130507971215212582) (lf 5436088337) (lf 5436088337)) (lf 4362477601) (lf 131957436268774) (lf 126456051843126)) (node (node (lf 1286173) (lf 8560054936911655288840) (lf 1286173) (lf 1286173)) (lf 43985633050636) (lf 7986864191) (lf 117660629778496)) (node (node (lf 860199) (lf 8560226089090658467876) (lf 860199) (lf 860199)) (lf 9076798002144061571222) (lf 12885426183) (lf 136355548954736)) (node (lf 12550856883) (lf 57181383442468) (lf 9150539918246993887276) (lf 1130485979237498892))))))
set_option maxRecDepth 524288 in
private def p19094 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x206e036833b13a614823f1c88d049e22720ddc4f109e606ec0d44721807601bc02b80450a2f145c28f4649811202da2e6c34b077e0eaa0b0c0f906de05842e68a170966129c08689d7045905860b0818706de285c07c84b3094e08b40e6818b10d905861b784a3096613cc3248a8f151a0582324c4f3001a03f22e6c36f0086285c3fe80d6823b00ec03b811d026202dc523853c86df192442185cd10360dbc0678a4286df192442185cd103603e4278883b109e28bc3f180d3018e21a41468827031a09fc429836f0e4128be324818b1085213e06088430966129c43481d704591c6601480468d5b1584165469d8966129c1154649839a03e425984a7039608aa1b7c84f06da0dbc424841905b1173604c80f909ee13c434e8241048a1ab432481130b9a0a3439985a9073e027438c45cd89ee026407c869d0482091435686490226083441e84f1145e0e641d083c710a2284c08085c707821732517c4f7022613c42eb8101142706fc53746498966129c06a80cd0fc608b40c586488d5b026427b84a3094e13c4258836509da1e84399809d0bae04e4089469d813212cc251821509e218d2109c4a3096608520f9c8370a0220e207cc0f9042609a40f94617870a03341bd40f983e62a6c54f84f109e61a9430b8139027e03e435683c107922142336c06d1426011230bc61703e519060068027023203ea30eca2f0269185e54d8a9f04c20a22109c1f315362a7c13082130c3a209c30b80c5051118763fe861789e613c425184b30c2e085430e461789e213cc11b865e842713c4279865f043e07ce27884f303e6084c32f41f38c8213c410984a3096607cc30b82150ffa075c4348649839a210a320c4f104261a7433684f315162112109c213094612cc2798649108a2a343204649944e07340eb8649117721a44214649839a128c25987fd1416043410a8013001a22ec0b04213894612cc10986418946129c278823f046e194427683990742190454b86488d3b13cc13b82750946129c278824704761adc35284ed07320e8434e83c7078a22ca54dc27709e213cc54e8a9a953f13c42798a9e9543120c37a4a9f8d7e2a7613484f104ca19b254dc2670cbd2a6627a833d09292a5e2668a958786141a549c8af064e22d2548c4f109e606a4547c01314152a3610a808d01f92a2e144813901f1043e279808d021e03ea4e8c1390231212e0fa826904a907ce0f9825490832104225884a90d705e4441486982f220fa40ec9d10fc520060c288688ffb02345054101903a21ac3fe8101100121ae08381031035207640e883b020a200a402c86b100a2022544c32b064e0c841818a2b10212a1e278889513d2224a542c4f105e20c0c17b801d00b1150e2b88542950701e403987dc90d706cc0d7886a8a2f15c428b4a8189e20c9c195888313d2220253fc03d00da291405f4a7d86da0dc41e6888691870204036440988121034461430389e227a4178880f060622fa53dc07d00f21f92402c1ad100929e6441840d117929de2ba851c94eb13c441f884b081a27a44244a73917e294c4664a71901e294c40a4a6f80620182536ca2d14d129ae03680590a4215cc28d4a69804e0182533c4f309e211bc3774a2d89ee032c5164a6589ee009c01481168ac70c9c19588bc8a23158c03685110a551436286852500d9298e01f8041110129861b683cc94bf0a541654a5d913e103414a82ce944313c45104a5b89e612cc253822f051a09d252cc40d0595295e0e9888c94ab043442d4a5386f20f32528c0cb105d293e27883270656293645089e9113d292e4f488c0949300ac0234a478ae214c2522c5310ae21492521c18b0fc52906025804d108128fe4218121105d0446088802e947b15cc2974a139426144a51dc139051928e609080b6821b04345144a378062011a51ac17b115115062b9854093af073445dc4f503a6071a182c2f709e227a41828303118a22ec4678041063a0a4428488d107920f341e7836d13ad28ce2b9855e8a130c74020812500da148429285090a1a159c2b08335077e0b22518c5750a4528be0368a130a7528b606381129457009c0234a2989e603e2513c4f3143209d2512c1d7039a288e44581791151288618182f0943f132c2814a1d81fa005417a4a1b83ae08ba50cc1cd0519285e2798a1482d304ec1e4416382c6003c0b44a15812203f2509c5730a4100be0178060942313c41948325141f23144f488ca941b00b40234a0b89e603f20a8c13f0519053e0a78151097528261cf89ee940f12fc27d4a05818208ba501c4c50a0d280605389ff898207dc10a49fd89b227ba4f1c9e3003127ee267850693f3029c4fbc4bd03f208524fac4bf069a0e4c1db80a906c927ce25f81f9015e08524f8c4d7073227be25e84ec93db12f421e84d509d5052e0a5814904bd27ae12e81d304bd27a615282f493cf1304109425f89e6097a4f2c1f90425278e0a5814d09752786047835693bf0ec418a44b5895212d41bf433986360ce24eec3b10631276e23484fa89df12f427749d9888e110426a84ec93af0b2419a89d58abe274e2b985668707028c0ae801886fb0e0c255837c93a31fcc1d287f6939f0a7416a49cd87ba0f224e5c3b909f5272617083a8938f0ec427d4097812e03da1a7c34f06a200624e2c3bf06960ea24e1c677071a19ea4e0c1e30369) (ReplayFast.packedGroup 6 0xec14a840d14c20b3a08ec00910e6098425984a709e213cc44d88cb03a2222c56b856306360b8c52988cf046620e44e68a9b0112088c433865f01ce047256bc89b03a2222c091804b007601b429285710ac229644628a5310722a9e1e6808904460db453f4a59852a22e601d889194c20b2243cc89b03a2222c0bb887890e707640e781d515f90c6618c832315cd14361e6836d0246012c52981d510f60bcc416431983aa224a179c089044629fa004c31905e62a9c52c80091166143457a400990e6012c091824f001121ce037807b15bd002646884f113d22304195803b00da148429285730ae2146c289856115ae2c244528009030a233451088911029061627a84f109e60cbc241849508e61bd2004c03b00da14942b885610a4615d42a482cb030a00241488873033222e40a3803903560592584c4f113d22344460832b007601b429085730a2614942b8856103962b5e46888c1065600ec443840d15ae0b2a52cc2f31132074452c4aa786320bcc46888c9154e01e445281cd1166072444c844b049e13c427986d0960f221c46884af094e13c427988c1160b109c566c40d0ddd2a9e17988c9154e22cc5668af583ae221a566c2f30a1b07342864aa786320bcc4688327009600ec091806d0a4615d42a48aa703a22b3444c4aa786320bcc46883270096048c01d806d0a4615d42a48887154e2264225824f02820672553c2f314b3221c0e4850d82f62292284c449093d0bce18c8af50a12143452c82f300de01ec0eb8aa685e7142418c8af50a1a29641968125009600ec278806d0a4214942b985710a36159c2b08b0503ae227456082f311222a9a582c1cb0a192966092804b03962c1c0e58501065a00ec03685250ae2158429085730ace146c27889e9118a22a417984f115ba22460d78ab91601143657a83191122143403c806f00f62a9c0e68b048a1b0c6457a8891116a13c417a828f13d20cb4092804b007601b429285710ac229640e68af30a1a10340c5887c94b30c6445a803b1582296443f489189e20bd414789e9065a0494025803b112201b4037807b0a022b72448c5010a4a15c42b0832d007623141e282c885e700ec27883c507820b2419a828f05ee0bca284c509112207440eb888e9123142444881d303922c0e43f8abf82f62272517c4f108de11c453380e70ba522d651288b49123142444781cd15f9142657a8319065a0494025803b09ea13c417882f505ee005c008828f053e28bc0e881cb157e22444468509004201e456d806d00a214840e385730a36016c0b28804945f28bc0e48b02960f01e403d8b0595fe28844514b038632140451aca35111528be18c8a2e9603007402d4af5874a2bd445781d7039a2bba57ac3a506322ad2574c07915d12bae10e888286330c640e781d9114a05ec4434a5f863600ec52f46ad80760b2a18ccaf503b2073c1d281250632012c2788af913d20bc451082f5051e2bfc356833d15d51ab6278847f080a2bcc286c03b065214343564aff80f201bc40546ad80761ab257ec88d15f705ec43d4af983b2073c5774af583b2073c1d284f115de27a417882f505ee0a3c57a8af7910a05ec4514af58a122bce4408af182f6227a577c8a115db05ec4414aeb89e60f043654ae9839a2282552c811038e29ae0d78aa486330c6453581db116529ae12781d511310c66574831903b62b0218ccae9074a039c074804b007613c41948319065e076c5538a6b115d0c661d28ae909ee13d42788aeb05e20bd417b828f053e0c6402881db0a122a9a575c1db115d2ba61278ae903aa2afa574c24f074a039c074804b007613c41948ae9065e075444a8adb14d70bc4037801d05ee29aa574c3a509e22b9c17882f505ee0a3c28481d5112d1426025807b0a112b9e0ea889495cb0db405c4ae389e21d72570c8d106e220e256fc8151442233256ec8171442233a567cacf11952a9e45988b1101a0e945534adb9132202444b83a51442225256cc8c510be158c190810306052b5e001804495ab20c44198ad3955a0b9a40fc501103d2b4655d888e959f14044644acd849e050e22583a7033a13fc0a14acb906e0e944194ac991a20e945074ac7918a14044604ac590720c9c4194ac3950e0c9c44d4a0f89e2283a560c4f1115a22cc4f483a5115d2afe54383a5113100060008044957b0dc405c41f394822af4078808903e52af6427824f15652aee559889a95730bdc1784145807602e20a1c1450286127a55bc1611083210442a42e788960b9a55ac50111952ace280889895172a2c4234ab186da2abe04480b88b33040c2cc4aad849e001c00480f105ca0672555c50111492aa64f488c88ac7158c462832311952a9e51088ae954b09f412785ea9497040c0d78584914f229c20a889e89fb27a4456429994962322128c44b0dce0b9c12884fd05310a6e22586e685330a6414d849e946313c4193832b1461290e1338a428cd313cc33482690d752a8e127826c90f3226c0dd8878951f00ec022481f88962322087c01d003e201c087881e951b00ec545c021008929be10f88ae9423087c447432d865a2842521c4f304ca196a518c86113d2217a517c5011135275e192806c90db2274111882e90d32a6c35f454d801601b4518850a8a5314a40cc856d0a99213e4278854837705240dd48538ac20b22427c24f1135)) (q (ReplayFast.packedGroup 6 0x103408e43038902061418183230012039407184f709ea076c0ea88b1113a22bc4478a21139a20340e3811514962172181c185090200241e6836d009600ec181806d0a4a15c42b082c9051e0a544488aee86070394004811b03b60bae45889cd10b90616240800907920f3c1e6836d01ca012c01d831d05d6076445a81d7113a120c19d85690ad615c42ad85610a560b3403680e903090bae18e848100120f241e783cd06da0394025803b117222d418180e900da16841754303894e0b1c257842706061bc245cc1db160512060e58480916f0e5c1f246d9880a1b62240c0e50012012c01d81cf116a0cac24085ed0ac215c4292806d023622dc0e6885c916f27340e688b08bdb0cac16383cd06da00ec2f6828f052a224453c82cc912313c417a45ed865622e2240c0e5039e22d4240840d039a21fa240c03b00120f341b683c9079e039416381cf116a1204175832b094e12bc213804b0bda1bc237ac1c910f51bc61958a670db30b344ea833a85d70cac16384f10a4214942b985710ace158419a82c9059a0bdc14782eb14f1120607282c7039e22d419584a7095e109c00483c9079e0f341b6804b00760a54164855f0ac215cc2b885670a4a0cec24085ed81d201b2240c48108e204722d0c5250ae2158429085730ace00ec14a8a5f059210341b6887d078e120c5434303881a061443e411d89e6299c37840e5801212cc25384f109e60984072807700f201bc03d8599060a093c08e81cb060616844e6886110be215c52981cf046620a443382230896197a2d0c261077a12cc25384f109e6231c5398af5110a08cc11181cf0cbe112c467411d8012039403b806f00f6168403c8599060a093c25784a709e60b1c0e581cf023a2b742138a21110a103436745a190262734401411d858e12bc25384f109e6073c213811d139a2184433885708962b3208ec8c7119e112c08e459990b627344514305852e27340e48858852f072444b419b8392226a0a1c5490285047616384af094e13c42798b051109039600484f1023a093c0cd82dd13d2039414b830503960ce40ec8ab108ea283a19cc32103b2283a182c4f1001227a41e48881060a073c578430589e20bc44f482dd01c613dc25784a709e6283c2138321060622fc02889cd067a2b6408a8a2f0b410a5e072800903360474127832b063a0a5c0ec82df89e20f24178824f032a098427a84f3039e2bdc51089cd067a071c14582df0da617b40f186b885bf13dc071811509e6202c2cc885a852f13c400482f10096038c27b84f3060a2b7446789cd10ce04542cc40e58012066c1e483cf079a0db427882f5053e0a3c17882f713d20474091804b007601b429085250ae615c428d85670ac214c444888b70042039457381cb113e0cd418181af00b503960cd84f100120bd414f89e907920bc417b828f079a0db408e804b024600ec03685210ae6159c29285710ac2224445b80210a4615d4285851b079e050400580e5066a2a120cdc11d049e048c004804b00760a5c1e683c906da0f3c19c819b117a294c4198089017214bc29985730ade14ec2a582df03b2232c19088c7139a218409b827d0396228216fc8830282067423a817b1196073c450419b8012047414b833907920f3c1278123009613c4279832706360b7c17186d915f2076436288cf0a5e14cc4e6833d0ae615bc43386f50a76152c0e581370336078c4544af989e213cc1e482610966129c57c81cf0ac614444458a53044608cc32f4af984c212cc25384f109e62ac4529823315361afc09f828a9563098427884f3117e227c4e6885f051609f435f4339858e0c8c57c8562852f04740918009009600ec03685230a4a15d42b885490a620a5c19c8143117a294c558883286730a5c0258123007601b429285710a6200241e6836d0d8a0764573833905e622f452988328d8b0f341b6803b155e144219cc00907920f3c1e6836d023a012c091803b00da14942b885310a4615d42a485210ae6159c12783bd09e213cc5738141033a0b841798511039e2b7c23f848106722bd419e86c495eb29cc41a4adf82f6229e0c088a68a232314529883885e7048c02582f2852f04740258123007601b429285710ac2148c2ba854900120ef42888143079a0db416482970751050e127804b028528d627f849e8a2328d428881d9119528d651a851115dd2a1e1e7833a946b14440e788ca8a2304740258123007601b429285710ac2148c2ba85490a6e002455688b8823b048c004804b09e204744f4851114b207440ea81c915e60cac51a4a5985ba098407184f7150e0cac18e889b112e28844e68809022a073c42c828b0206223413e85a48a230f341b684f105ea0a3c4f4803b0a2207440e4806d0a4a15c42b08af3112300ec164451189e20bd414782dd00762a1c28888b8823b21cc08e889106560c9c56181d1150205ec0e488a09123048c004804b007601b429285710ac214c444881d1112a29644498a53156220b2448c11d001229840e488910012048c025803b00da14942b8853115be2b9e01d888114a620ac558cab107992b7e01d806d0a4a15c42988261079a0db45788a5302f62a9a56bc40505a92a9e01d886d017a20ba448c12315de012c01d806d0a4a15c42b08295112129860258123007601b429285710ac2225443d8a611126294c553882c94c3) (ReplayFast.packedGroup 6 0xb9e44d884f05cd0cee25784a7118a109c2ad429b865e001c27a811b092a0024001804b0076227444f88a90536048c0e8806d10fa14942b88531066b2aac1e6837906da2a9a08dc1db03b2046a128ca531061046e004832f023613f41288303849e1202128c32f00120cd408dc46d000e000c27a84f109e6227c4f481d51142076444687e310fa1b9c56f844d08fe1b9424b84cb0852103a004c32f000e000c25784a709ea13c41638303092a00240eb8a25084e156c128887d081a11bc3dd4009865e001c27a8303092a000c01d800903a20a6c08d812301ca22d41e683c90906156c1b683cf0db1046e181800903a2000c003832f09ea125414d804b007613c403685210a4615cc2ba85670aca0cec45a888f0906046c19b8ab9115d0cee181800903a2012c01d806d0a4615d42a485370a4215cc2b38003000e0cbc27a849505360cec12782e68677226c241833b0a020f3c1e4889880130cbc00384f5060612541638003009600ec25784a7084e00240368123116a156c44e4009858e129c2578427065e13d424a85250ae21584004836d079a14bc29d855b8906094229dc17b111514be44e8aab11510c0e0ed800703b20c0c09188b886070c0c0008481049e13f60bd887e8903000c27986c88003012c01d800700da148c2ba85370a4215cc289819500061f8c000430386060cd60ea8afa8607001c0ea888c85d722bc22587be85cf000c02584f301e21ba400281e103310a6e27884f30fc622a4373846f0dd10a4e4528371105d094627887bf08e61ef2003c1cb000d06761b6803b11260de4557882c828b13c427988c1113223444f4824f0536232208dc29505cd039609181251165001e0e6800309e2039400381cf152604cc27e4007800e0394001804b0076067445982eb0236073c1e6813306da01b4456852514a615c44188531028906760728003009600ec27884f3024a073c45a806d0a4615d42b28133115a27a445781c904a2223a099c8b510fe12bc25384f109e60b1c20684270f761b9423781c90f7a223c0f481970c05039600380030966129c278812301ca04cc1e481cf079e06740f989e914a608cc5628a4305262a0411184750d490a4e46786c5139a14bc43385730b4107ce00180e309ee158c45f8a21139a045456c85b0833b000c07184f30656072442786c8826713c40e7832d11a20cac1938aa9158d0396091804b007607cc0e7806d0a4a15c42b0853101ca17b457381f3000e048c025803b0006073c03685250ae2158429880e50bda14842b9853b07920f3c1e6836d077a12cc25382f315ea27340998a53046620a452181368267217c099817701fe040c4388a13101d03961e6836d0076039436240078526067443f80070006012c01d83cd0792073c1b683cf116a0c0c25784a709e20b1c004840d084e157c3dd857308de156a0cec19d05270c74190831b039e283a0cec123000e000c025803b09e20f341b681cf00da148c29285750ae214dc2a485650ac214c4004819d0d8a2b9c4f48a5305e62b540e48a60833b0f341b681cf0096048c01d806d0a4a15c42b080090a4615d42b285490a6e14842b9856707920f3c2788881118a0cd417b819d05e222f20cec0030096067417381c91125002601d80e4800300040784007865e000c025803b09e2002418f81f3116621fc456812513d222bc0e788b500da148c2ba85370aca001c149431f89e20c7c18d829883e7073c0be81f285270b9c022400789e227a44578003009613dc27a828f000e0a4c07688ab02ee03fc437803914260c5416043d98a02072444c41f3910e1404445419d8246012c556889302ee06ec43840098006012c01d84af094e13c4163831d039e109c00488b310fe22d4092840d00da1eec290852508de15cc2b885670ac20cec1e180e48013073c18e80030096038c01d84b3094e13c4091806d0a4614942ba85710a6e1584072836d033a0bd400a81c9001207ca0cec5250ae2158429185750aca0b1c18e80030096067435683d914f2103417386f487b3000c2798879059b093c364419d852a2b3a072c2c705920b341478295112229e446540458392223a004c22b0185000e00480e5000601dc03c807b05d607342cc4003808a075c022800301ca13c445689e903b22a4c2404045808a00241e483cd033a15a457b89cd07b215ac5298a5a8b4314ec09b4145811205122b5c4a709620e040608a268ad307340cec19d08da000c07284f1115a12044f48a92833b039445a81db001203941e683c9008a000c1e7836d009613c443f88ad05d627a452981d5023622bc418888f09020b8c0448141028a14bc29985730ade14ec2a5813301ce0672022c0e5008a076445a832103ae1202295c39707010116001800907920f3c1e6836d01ca011445a8321090207345798a530a5615a4090817b105515a62418321009600ec40d455b8ace0cea295c04b01c621f451f882f0112088453f4481800600241e6836d01ca012c01d8303915a294c4188089024206160368a45017101160e781db01ca2c0a001c009079a0db4072804b0076061418181d9116a075c19582eb023601b429085250ae615c42898561008a000c1644303830a12040728009009600ec18188b5065617b42b085710a4a01b408d80e90b3214ac4e6817b10ad14ae25382c7095e109c27a8885092a))) (q (q (ReplayFast.packedGroup 6 0x285c16385630002058401d8293009e01b429285710a620a5c15c844b15c202e215cc03b157a226214bc2e710710a4e01d8895106623240268371030907ce450888d089622a2034c2c70012066c50b840f0012066c2538a17058e12c415c801f0012066c50b83d909e603f404182c70ac600ec0f9806d0a4a15c4298833b003e00240cd8a1709e603f404183d9058e158c0bd806883e712c425382c7070a12bc213804f119620cc4648a7906e2160a034c8a110da20bc149804f14fd007e0ec800909e6066c50b8a2901fa03fc04681d503e601a4093811f105e20644168829003e04343ff81af0e4107ce004819b142e0f6427980fd03aa020c01d81f3079a0db414b887b1056220c02680b90a6615bc293831d00d90a5e0048297033613cc07e801505b605ec16a889e85b70a5c0bd82da889b088c05f431d8966129c11980090002058418d82e315ee0bac4e6828a85b7002445341f380120a5c0cd84f301fa00540f9887d11020b5420a818f111107ce00482970336285c1ec84f301fa020c00a817b0012228444f886d105e07cc0278a7f15be0db416d429783b20b1c14b8a17081e00241ec81d5063a2bba207c001094e12c4093811f000620a41e683c907b60e021ecc07700f2295457f431d852a0c8c02784f301fa020c50b803b00da148c29285750ae2142c2988afd063a0cee4158a7d01710c7627980fd011a020c01d81410016007c0bd882085730f3429583c8852f0764004819b80020116421817b107d0026000816109e213cc0e78009108a22d407e8015008a112c0bbc2f5115d011602280098396000427884f3001205dc4f4818185ea212400a80fc82ef00240e7800102c200ec2798177142e03f400a8083039206041e6836d03760a5c2258883117a20cc0a08223033602ea14bca17112a20b409380b6837700ec41c889b11162314093822302820c740cdc5330ade151456b816c83030724000800303020a6405bc4f301fa020c50b800102c200ec0278327089621ec4168223016e14cc2b7852700da01dc0378859021a20220c0c001000613cc07e8083142e00ec44d88d1063a013419685330ade149c14b806c82ef072419a4009839e000401d84f100120f341b6819b05ba0bc417a82f7002a0a3c14f8a0b108e215441f8a7500420cac167855f0ae6157415c800102c20fac0c0817707fd066e00483cd07920b1c0e784a70962066c50b852a8337000441f8335037605dc41e4009839e0004278819b05ea005450580088337073c163800102c2158c0cd81c91576013440f84f301fa020c50b8001000620e4570888b044629fc14bc07700de0a5a19ac001156d0a662808298863b00ec41c82df11150c16411804d003e19b2181c127107220cc173c44b10590b7e11180b6852f219c0868816833b226c206887a83370004004c8550a022142003ca330a25000e093812b106e285c428400189e2000c000807900f6001c0048aff1146288457481db144a074c0ce888c80130734003c2970336001c45a8003000201e4037807b0012203451088af08962b8a14dc87f116a12bc25384f1084e22b420687ba852f0c0c0cdc00100f201ec003807703361664297419b808a000403b807b060a001c1ec819a801312bc25384f109e6228c45888cf052e093c373844b08e6231c37289e90396109a003c1cf000201e4001889d063a076434e4001800e0004004829b144a075c128817b15010a6e0ed800883e7228419288a480130004003800309e213cc17382df065a094414d8009049e1b9c23a88d1139a0a2c433827d0d75002600082df065a00242788a93116a22cc4f4832b03e50b7e0ec82df09fa000c003831f8d3a0c7614382ea85bf0764003889d0012228c1738001000612cc25382df113e046c19288a5139a294c145823305d7290c33442df8002002400383230652228416f88a485cf00040048007000612cc25384f110e60cb4128829b059a0cac1938ac303a20a644e681f3051628c44f48a53046622bc13e8668853313c414c42cd8966129c45a889b11a207444e6828b10ce09f4115866885370004196800909e2233c466832b064e07cc4f488c684a3293c4544001831600020a2c061102d0006003800103ae05f443e4001800e000c025803b113a048c0a288a900da148c29285750ae214dc2a485650a62000444f811b04a20744569888c84a322744548123066a21f2000c007113a048c025803b028a01b429285710ac2000445485ed0a5d00060e88000828b001c44e812303aa0006000888c8013000c25984a709e213cc004831d06420c6c18f8a0f0672076c12889e914a622bc441814510e50946190831d0636283c18f800309e622b445e81d5059a29620a2c2331066093c111865a823713c4526400983160024003811b028a075c5128af314ae13c44f488a100060676225875c828b0cbc00384f5023612540048003009600ec279829b04a20744175812300da14942b8853105ce120c28086e9028a093c0ce83cc85cf046c12881d1009600ec0018009065e001c27a849505360bac091806d0a4615d42a4853701c60b9a128c29b065e001c27a811b092a0024001833b081e048c090825101c9103e14d84fd009600ec03685250ae214c414d8009081e14040bd8ae7110d103e08d853b05350bae27888b5115a223c24189e905d5) (ReplayFast.packedGroup 6 0x1e6041889880cf13dc27a84f3038e0c54033824f016e01e445188cd035e0e942f840b7902a020e1d2831e80f313cc17c85ef0dae06bc1d288a480cf12cc25384f31012226444b83a505f21b5c134822b0d110116002804d09ee0a2c022806700d30f2445b83cc80cf00fc091804b00ce093c0a080690a4615d429b8549033206ac5348a6d01fe03bc0758089159501a603488a310c6233403e89d680d30c6c036808100fe216a033c4f707c2223442c8899112e09f41d283d10e490116002828b09ee12cc25384f5062a045403383c9079a0f941bb82330089019e27a81c709ee13cc1f08069049e019c1d2859d0dae1b8c35d85f100aa04bc401406989ee0f84446880910b2226444b82f904fa0f44387404d8246012c00087e90fea1fac3f6803f01020c6c127814100da148c29385750ade14dc2a48559033206ac0d781ad0fba1f9c018804d02221f7c030808701fe03aa026c24f0246000427b87e5009a09f41e483cd15460f9411183770fc1014e2258868808b13dc27a84f3062a0454034824f008a01e4111888510ae014c403407989e620a441a80530ffd01a644b885910f6202441682f90206088c2c7406789e6205443288cd00a7040c17c859a809b13dc1f0800109e620743fb87f50fca0f44371404589e213cc32f865b05c21962002c1c9000900ee1268a34801700043fd80098a021fda002c4af094e13c42798005039e01ac091812101ca22bc43f888f116a20c4529844b084e22b414d840d01d21bba002ca410966129c0028233039e01ac004800b115e21fc45a88310896088400087ef09e213cc32f86a501ce164c5328046801712cc253823309e213cc127800b110620cc465803f02820224111865f0a0211cc464816d079a151c1b6856d0a6a02fa005c4b3094e08cc005821d0075006e1d28acb0446221a005c24f09e213cc2bc865b0cbe0b8c1d2829708960b94044888b11a205041e6836d05e602fc29985310ade15c4287854b0a72002c0cc80eb0036014c0d580ff028900ee10f882a8013073c035800500021fac447889510f620b444d832715660f341b682f30012273401d8858801300043f5889700ea0022021c24d074e13fc2844005800a073c0358043019600140e7806b008a294c163804309e20134457885d158222d42258a2d1456171c081880c809b294c163806b1482013414c824f14a613c42798327089615f437383a5028621942ba852300da01c45158814809b093c52982c709e6219c5648a2d145616740818816808b010c06584a7095e109c02184f109e60114457887f115a22d4099840d089601a2022c4a7095e109c279824f008a220c45e88cb081a140408e88c903d60f3435e826701821972022c24f094e12bc21384f709e213cc02683c9079a0ddc1f2804500ce112c37784091102101c4444067894e12bc21384f311162314469840b0d9d0136127804d08961404583404d894e12bc21384f7118a23441d2804d008a0f8403388ce80d721041b740698dde039c51685d280cf13cc12785010dc60f44433404d89e6093c28086e51116102c4694045891e1102021c001095e129c27884f30fd21fbc3f987fb049e112c373881d14a6109c56687f0800b00043f580cb112a073c44d832710f600fc00087eb14822164002806d007701c4004ca2b1011001644d832710f600fc29285710ac22b4452983cd11260db414a819d059d000e0cc8005028203c444183a5110d000600181d7000213c42798a1d0012066a000c00303ae00040b080090006074c0ed81f3144a2bf42258aec80130734001c00109e213cc001884501fa00540bb800100060584004887f003f0744447844b03b222d2004c009157e000e0048001007613c400f89e9008607440ec804500ce01ac08f8003079a0f2444882f1081e0db414782f7142e210c424885510760f74164884d0abe274c034404589e227a400084f3030213c42798045143a0132034c483066d0136000803b1086209c520885500f20cac03685250ae21584448828f05920db41b883cd10a10116000803b142e210c520885500f20cac03685210ae6144c448829f1515010e004801f0002224400a8a0b0089007e0008161003e02dc0e88335142e0c0c00f80b703a20cd427980fd011a020c00a800907b2285c034803b0086043c45e8833112a013408d806d06720cb446381691191046e01d85250ae214c408d410f803e02dc0e8833509e603f40468083002a00241ec8a17000205840f980690076010c027810f00da158c1928327063623444678169879a27341ba80d8821f00040b081d1052e00ec29285710a62043c2258893023702e41b682d2821f14942b885310076231405c818f06da234c20c82d6816f0024000819b142e28a405b8127023e000c0b48828816f002403480b715da046a05bc01f001201a40cd800102c202dc0ca810f04a20c9419382e306360b34467410f952206ac02784f301fa020c51480ff07b2285c01d806d0a4214942b985710a3614c40dd817b021e015c40381bd100106ee01d882f05be21f205bc4f301fa020c00a8a17016e06ea034c01f001200040b0806903a20cd450b83d906060cd427980fd011a0b1c2b1803b05260ae41828894857313cc07e8083142e00040b0803b009e0a5c03685250ae214c457283cc85270cd427980fd0106)) (q (ReplayFast.packedGroup 6 0xa021c00100861fba022c04f1452042c07f810d142e00043f687e115061f743ef803d024e008c02280570a3a15d429180f100da1fd419289cd0fed011600081ab035e2a443f54043942e00043f68a7b0fc21f94093827d0ffa1f7c0428001142e1f8401e804f145203fc098853d0a7e15c42b785310a4e02e4036836d064a0f343fb401b801e011a004c1cb0392000c50b84b3094e08cc27980fd001a038c07c804700021fcc3f5844b039e1fea002c047005213dc27986408007000c0e8800503b201aa002c0050006072c44e8009030621ba004c00114921fba002c04d049e001400d800303a212cc25384f30012019c065822d03b2010c0348053008a20ca034c4f3107209e410f8654808b29bc0224067800a0a1a004c0050036000c0e881d900021fb43f984f50ff600244e6849500d1013600d8001000607443f58005111a128c25984a7050e09e4065882d045a03540678a1109da085433882450c2100b605382128037000c0e8800109ea13c4002801b0fde22bc44e888f03b222d42258047005200ac0138a65038a2014080858680370014145800303a2000401687f310c228ac00d402d80060014145804d00ce00b40384079828e0592038c28b03a2223444d885904fa28ac42c84f709e213cc08a8079101100b6127802d008d019e0ec8002805b13dc27a84f109e600a40138a65005a040418b859d0b3e0b842cd404d83a2000427987eb0fda1f9412780ea800b072c001c0051176000c43f800502f2227201dc4cf093d002e44e817910fd000e02580050002048c001800b00ce273401d87f31106228446588c7007e0c84040806d0a4a15c429880cb10662bac324403b8006001427a800b00ce273424a84b3094e0a1c511803b045609e402684f30d8209a4337404d88de2a7a01dc28709ea273424a84b3094e13cc43e822b043a00ec54d82650099014e27884f3049e014a034c00109e213cc3f587f5049e112c550406780062b3c0338003000a12cc25380b700d2020c443822b04f2087401d400980020022033c005050d0136237866080770bac1d384f300762a7a021c4f109e607cc3f188688017001414580030246012c000800b0fe6220c45088cb10c200fc13e807d156a23240218051079201c429f856f0a4e2a2403640439142218403e804b09ee13c44088115020616a41e48475079e1872005c0050516000c026800b00ce09e443388570966129c279804314a608cc41482eb153e088c1d3803b889200ec32a404390ce215c25784a709e213cc213885f081a1c9c35e80430e5d019e091804b04fa01f4033888b15020f24038853f0ade149c036803d14c6294c415406780fa09f4091804b007e02fc193806700d902fe01f807d04fa048c02583c9079a0db4038853d0a7e15c42b785310a4e01b4191851101121132038c3cf026d002e002800300e228ac00540b781062342038c28b09ee0454038808310c901c627884f304fa01c4041881500f3040c2d38597008616a2038c8d1102e0e9408185a6809b00043f6887d10b609444548083114a28ac01f81230096202c038806d0a4a15c42b083cd06da0bcc4178a5314b9000e0ea80050966129c279800311422254127822b050e2bac022c2790ca9006e44a88a109ea13cc5524003800a011402689cd00f2039405b80e9063e039412789cd02460e9400185750aaa09e44e681231546032c00d4003809614dc2a480bf000503a64e680050002207418f40b7849e0014091804b09ea13c427981c7016e06bc03985f10aee17cc1d282e3110e01b40a0852881cb27340344079939a01e2026c0050246012c27884f30516013443d887d10ae093c13e807d0af61afc35d82e3074a01b444380678a420f242b983cf0b410136002828b008a00fc0268067049e03a413c80e481d709f435c40e9800a011401f804d0516019c127885b04f6039627986b880cf0f241e7828b09e6223442c827d00fa0c7c35c8123009612cc25380e7026a14fc2b7852700da0b8c18c8a9d14a608ca026c03f000a0a2c091804b09e213cc0268067049e01a418f83a510ca09f403e86bf05c601b4293856f0ab2043a034c0831149019e028832f15b60c7a026c4f709ea13cc0e38115009a093c0338069074a2194535881480d313cc35d85f104fa06bc401406789e6216c40588a502060e942ce404d911a202442c8899020609f41d285a6808b001425184b3094e13cc022887b10fa093c026806707920f6c115828709da09e432a823f0d85019e0418886809b011443d824f000a21f427b84f30516215c13e86bb074a01a44434045800a013401f804500ce0f241ed80e501d203ac077410f843a2a8a078c31b118503be09d8a6881d7050412781230096128c25984a709e606ac0cc8549045613b42ba821d0aaa2a8c123866281d30f341b681230096223444b808101d103961e6836d077a00fc27b84f509e213cc0e3831501d6093c07288a3102606bc2f985f105c217ba072c03f0246012c18d80ef1016020403682f30a4a1ffc2b880e514e103be18d824f09e601d417c82f30bde06bc52840eb879a0db4091804b111a202444b807301d30c6c036850d0a4a224c2b880e5852a214a033c03f0246019c03c824f0282020c466831b00962294040806d0a4615d429b8549033202fe0d58a69022203fc412808701d5) (q (ReplayFast.packedGroup 6 0x8161018205003115c612086708adf0e7c277456d81522742217c471085e12122b5c0e30759115e137806909be115a2b4c26f0511159e06882888a93132c23885488acb1dec21a876e8ac711940994561893a083a2afc3c507821eb21b7c4bf08ca0ed41b7455d897a13cc0ff84d90975156e0f582868427119c1094559869215561a387a687f70fec24f455388e6287a105c20b093d154611c85e88a970e1c1b645498786140a2a3c4dd045d151613085068a7f01a413784568a7b09c4143453b83d60a32248c33d092114e626e853888af074422b42ad85560ab229cc43d00d503ae0ff826f01d506de02a81b68a6f071429ac1c700c700c40314533848618d2298c38b0ea514be1a3835e85230ad4148452d87860f52295c23b0c3114a61e085068a4f1354213452581ce16d2291c4350c6d148626683c50a0d147612087328a3710d43be451784821cd2145c1390515144e1a98018882305d4208442b871e1da2048c09101ed0ff61f4842b07f9144626584710a05143e23784730eed14361c6873c86ab0d5425d41418282037a285c2650dd914261328a96889f113c3bd450185a6109a27fc0b506e513f604e835e89ef176404e87a285f311c417c44f583920a1a276c38f0ee513ae04e85d6821304bc08444b187121bfa251c3890c5512860f68286891b0e3c1c4875489030e3c31c44758c2608f431c408987260222050c0870141051603a814480b301d402c445d88560b3a22dc26713f50126037804888b304fc1ef445783fe08aa18ec15906390c6e216831a88ab051c0b941418116038201fc141007d114e1d780e8889f11c42378774886310ec2188778889b18c43a1809d0b690de626f8379045d112621d8772884b1e7c15a878a884305240b2411d897604741fac3f5003110661c784e6881f11841fb82e900f9000e1d98002806700cc030440b876a020a204c34906b9028601181050141042e0858538880f24a408189608113137c044400388ce13ea000c00300010f8621284a9084104861da825c807b048401e43dd82b6100a1edc46508be0bba1ecc3e907f90f4609683d485230d1c1ae40078522001a1e7c4d900d50e9e229845508390e5614f82ec81db021c08280ec855b0ab425d43838982276a1bbc19505ba02021bac2dd089d0dbe27984fa86db1314273436b80aa0bfa1b4c3c107510d9e225899286cb0fa424f436389aa01aa19dc94f0442266219cc3a113dd0cde1ca8298866b04fc144432d856a0ff2195c15308050c9e15a835c864b039c4254321875e0e4412e431f87d60ffa18ec43707fd0c6e0ab82ce863311b4282431781ce0952182c3c10755007600e8a8f0a2e0122181c13905110bf61a4835e811303041a680b7139e0e0201ec08900790be6265850485e70bcc486817d13210bce0c68179031623e2178c3eb08010bae4978933089624b2173c46101dd061604a80fc807b00f40c242e587e6137425d42e38122030a034c26f03fe01a2170c3b900be046216fc3a109dd087e10f894085b704fc15042d5868e0e241af42cf87d20ffa166c13905410b2e053807084670edc11942c9895a0b1e0578070858b0ebc05b42bf811a03d215cc46f0a090aa61f3807c854b117c27d42a3854a0b52150c28d039a0a2214dc2bf00220b1214cc4d713dd0a5e27884fa81e307e4078429583f201c2149c0c109be0e12147c4df045909f61a680b884bb0d34074425b834a097a128c13d0511093625084fa846702a4074423183da0a32114c1a501dd08660d28068842f069410ac1f900d1084e0f6849483e70ccc17e412b825a0a2a002c1f3000a08844ca41298066018a092c2f105ea0a7c4ee4123824604840924123824624ec094895e8247049c091812b127904960928123129d01061f8807c80430ecc08c4007804201040038a8e83e700144a541bd812203d20ddc469062d067604a81f901e9066e0b1816503f601c202dc075004a0bec02d419989f20f7a00fc3f9003d063e1da8a0683030aa415384ba82f70ec4187417783ee279a02cc01d05f62a3c28b805882db1184072416980de0074547408b8116030a04fc11d0585015e02b809f0216147a0b0c45f01c9051617d805882870ed40744137891a13ea09ac017058104ce25e84fa82630a74161411d85460a8425d411b845212b4118411581560e0a087c4f313d501260248b0080b7012402d40ed809603b2020c0410595015e0248056807f00fc0b640bb807a02ea05ec03d017901660248058821b15c42a8410b8ae214b2080c56f0aa503e6044803d147103c6260821681df13c422c40eb89e60972074c4bf06c90396278845a817f12fc1b540b9897e0d9a05bc4bf06c5020e25f8368810313c422e407d89e2115a038c4c1042901b6260821880d712f4275406989e6096a001c2dd0005019e26089e480a70a94169400180021fca027c0010fd9013600087ee808b00043fc401f87ee0062005c46109f500260bc817d1209001610e821f127d000e0e680010966129c27a84f30006038c50b8009050e08b407c80050fe622bc450883314de09e432a800b03a222540cb8045038e28dc0e2400b8012001443588a0800b000c07184b3094e285c11680f9000a007c00280090015011627985e7008709942f2400580060024002804509e603f40068046800b000c0048043000a) (ReplayFast.packedGroup 6 0x952291c5230c711e0623887f0820f041c17f464d8e5a09043264621848e188224bc33d092d1d363c0809d0b79024e04980c2875f0e4c16940a1926a257c0508926815b0294056801887370ebc1cd441d89b610722d4c3b50b5105ee232817a8d9307b4364438187260e02360c4db0d8110ee22f843a8ddf0d34377411d897e0472153c4d50a01042e14e82a7010503b63a683c30ead0286076810b01411f9e01a89e28e5f0ec41f2457d81ce15f22cdc3c30e5d13fe1a284ff0fcd0e6e1cd80e884a3286412843ab81ce0eaa17ec34905fa0eac04c859a900f09e4243431783ea0c5a402c4d513dd11661d784589007091c3e5453382b60b3a28ec5330a391f5e3eb87d908e61f6a3ebc46f08e21f5a400c6cb0d891ffe02a81b88ffb074417941d581ca075403e47fb876a02da1e8c3c3099a15141e845f18be2279a032c06501ad1fde4ff8177015601e218cc3e709320c6407747138e26107a0b0c01f02c11f763ee87f6806f00dc04f47f985ea0c42289c929137a26dc02c8914811f023c28940f7827e08c2046c08d01ed1f760bf87dc8fef1f740be817511cd06a600b81a903aa103a3fac30b026d1fce009800d02c91fc619984848fd311944e340b181621fa2152c4f105491fbe23381ed092d1b2e3658176883b0fcc168841c8fdb07dc2d047eb83ee05dc4ff822b006a01e23f4c15f01e10f8e19783e28f6b0a043da47e7895612e4116425d872609723f2c46d05cd1f8e23181a501c91f862af85028e2712dc254822a8bd727a41884543871a0e3c38943298a8600fa01ec329007906060c082d28a17142c39640438086179c13485ea80df1c6c2d5809d0c490076037801c8fbf10e43d846a588ee1a923eec7dd12e2064447047dd830e062447c47cf813a18ca04ac09501e9099613382648f7f0e841cc83c68f7b11a44e547bb895a12dc20e47ad81a601c23d2c8e9089623ea099c46702651e2e09c80a905c11dee0338295006a069a3bbc42700a601f23bac13f074519661228658817702742c64085810a02ea2f0c64702ae17820aac15902aa181a3b7c1a500d10c2604e85ae82530c24094407b80f62a323a4c09d0b7513b63b184ed0e851cbe13485068e571d0c21a87488e4f04ec1ef4725899e09a4282472388c60fc407741a7834a069c0b2452780a6149a09ac1d7084d003e00781348e4307ec4f34381869a137c06083808e1f0ecc07b46f589f2071a032c02700c91bc601880648ddf0c841d78391006e02da374c26903ea094a373c34b13910d561f883548dcb0edc041417b867a05ea21dc477008102fe1da80be886310c4219843908761f3a218c4310efd1b8e11b85e88db313242638676802b003400a425583ea095200ac015058116c62d983c10b611b5e0b180790d9707dc01a80708d93119c0e244f584e213d410a46c78182037a362c6550032028c03846c187e60b4421146bf868e0e2c1af428f83ee0a3a35ec4e709320ffa172c4c105c91aee278846102651ab613982868d4b0fc420f4661807219820a7c14f02e50dc64ac893906e2256a34ec2dd00f9173607385cc8927119c0f684928453118c114461d93fe059a1aac45f06a906ee02f81ba8627136419c4311862613e41884453818607f4038439d873a114a22cc39d08b118561e089fa8bcb03bc0e8842684ff18744d5827f12cd0d4626285e481fb0d4407e455f8abe18543db4689848e091430f466d848218ea310c2450c410b960fb82e48cd3065c0da45f38dfa0e2c37f411d869a04721aac47701dd06ce26d8354836306542f941ad835a269449181b112e906b633481ad03662482334c91d035e25ca021c267008505160e481cf01dd009601281448cc705240d44661853e006232fc6cb071e1b1a32ec4b900e117ce23680ee8bcb13342f9428f818216840eb828e807b0dc401e45558bca15543cb46498cea19ec1c786848c331864324426584ca195a32dc29d0ca9196612087228cab07ec0fe80188ca326a44d9824f12c1192636182690ce118561e187a68c23185430844a3894618a2320c0c1023518f6053806c8c471c3437e838f0e05187613c827b12c9186613382650cc50bce1798191031a05fc47545ed898a17b20ddc3b90375185612082450e55184632582470c4514ae2bd850c852f118c14b450d8a1a14aa2bdc2450af514ce29987088a6314c43a3460389b6107a2f9c4cb0f61147628e86508be312b44f745ef8d0208e431a45518aa2177a191c4c709cd01de15a873a800f01dc19180068bdb133426786a0824b119419e812513bd17961a4834b0f25174e1db80e88b8f171c12286148b8f08e431845878782161a1e8c3d1051116d626d84bb07eb0fcc1fa45a98576020a2d3c01702c9047626d811c8b3f11bc2cf45a189be28122cfc435063e121c0d685a088b70f1422d459b81c6044a2b1c3b90ac50a061e083c30f49078e0f182810b36167c4e0416b82d626722d0c3eb08a1167e0a980668b3b02641c3835e86ff0f241bf459b84c2065410a459983c2121a2cbc3330e15164e0c084228b1f11bc2814587940609ec1ea458380ca045a2bec349060915ee11f82470c2115c60f081b4890318bc24086288a1b08dc2b8448d8af61234286874a8af71d043b5838b0e9d15e616983e08aef0ccc3134575871a18aa2b9c3c3078218f2295c52b0c49))))) (q (q (q (ReplayFast.packedGroup 6 0xfc403983de8333141c1de83870692039c24f85b10b720c6409f819884a7098c425418581b20db43248257027e286209ec2db0cbd012e06c804b07ca183c1bb85ed099e09a40fa872b027a10d42c3875e827b1d6428383c1030a1d8a025c0d9075a1d2c3b986850daa1d8426781f504d20d24283849f07820f9c1f5850504a61dac3be846d032a04f4077846100950eb606c836d06ef0e1c09c80a70c7a292407043178c92094609e825084af0cd4324405f8772017a06cc26501b20cbc1d7825684c714943ac425781b20994197845b09c6095c11e86b90e020c5c2d2425784ca19d434186650cae19e42c6834901ce0be428282b904c611b434083ad04ae0fc41bb445b84ca03641b6832f8d0a1b543b083170b750366197838702520364311823b0c910cbe1328275074a111c19789b3072e116c347c68504761c32307c3d50cf90ebe17283af07a917b63a587730d0a1d840fa84cf0b0f0d2407d445b8b0e116c33c4587847a132437e84190e05116e33285870cf50cbe1328447074a183c22d832f0bda19be12385f28bdb17b4342445b874a116a307c26504ea183c4d9848d014e0362307c0a70c1d17b636a83170ec115d633c85210ced0cbe19785ac88b717b42ba87610e1a116c3aa466187620e0a2f6c36d0d09099613285ed0cc903661d9813b0042044c5158a1501b1183e1d183b3027600842dbc113145616da1d7c23d075d061616580a7076604ec0c281128bdb099413486b882cf00c40b345e5848218c22e1c2390c6516de50a80d68b530ac42cec09904f9098e36782630cfd10ce219876c8b3708e431b4595815e27fa2c2c3bf07ad15d636c84e68ad715d43174475818603721b0c3610c710f9623a86d486c3056c2fe432f8b760e2c2d740518b6e0c6c2c2404b8e7601dc1d9836106ba02641c3802107ca0144197804a86c301dc1b04229803e08a2163c4c103ee06020ddc4bd0fd1045e163865680bf017c0dd811705ba15aa2c1c4c10fd114361f885e482f70d241ae82b1075a0b740bd42ff85fe1c12269c3b90d7512164fe859d13fd11d636684350da50fee4e083ff032a0f9c07743d58d0610d434243af8e1610d43864359847218a2154c4f90666121424f846d05510cee04c829480ef1d2c03b877285ff090c31842fd8e921d2a163c2390c3506fe15d87fa825304a438686650472029c30f41298252029c23a4129840e090c2864123830e05f44b7411982ea2392085c3c105f903ee1fd835c814302cc32e86e480cb201422040638b1a08e42c5405789a6166a002c00500c604a41c98387015e0b1c25c839d095a28244ff860f00da059402b8011075e196c22a83c70bda019404184390c85020e3bc842d0ee50196273855f0073245c0be89a0800b018c16384b9015e01b401c8083015e001416381cd09720e742568a0909f20ed40ed8341092a111a002c42902520e4c1c380af058e12e41ce8119095a28240fe89ff0c1e01b44f982870396001433086e5142603ec144812d019a0194134867b01420f041ea40a18a5a1a5a032c3c7070e019433d80a10782042c4af40a182460d6407680a08217039c1b6859480cb0cec2c180ed078a0f0407385c2800b0b1c2568a09050e072c2148063096e001422384430916109a002c12907260e1c05782c709720e7408c84ad141207f425b89ff13e60ebc00885a90216019427c828703aa0a2407d83c7039603340df800504d2160c17f833a8b07254c110893a837f0db42af86a10d1e1aa437386b680c70b1c0fe84b90c1e02bc036815f003216a40df810b076e160c03681cd00c6074c37a458383ce0a1a0dfc2c7015e07f40368129070e04642568a09096e27fc4f985830cb611543378493074a1ac40e481bf0382292407787710e2203d414187bb0fb6237c0be89568fb7093c1b687d713691eee4c4817d11fd1c46057806d058e04a40fe8a4913fe0e4c3884771815e0edc4e847118186035a358c2c7095a12dc50480af00da160c4ff865b08aa2924179466f83ce06ba32dc4b7095a108c0ec87ba8b07111c22184a103b604d2119c447084504a6057806d058e12e405c80e9076a08cc1ce84ad141227fc3078583025100e601c819a8b07160c1d282b102a6100c321c23f0cf9160e01c81650682190a094c06d0072196c25b84ad0072054c0b282b10ee604a420184290fde0e92094c1290b0504664f980af058e12b450489ff02321b52321c7ef042611ec2214583867e28340f684a108ce071c0ed87fd026a110a08cc23f0cad019605789ff076e27d42c1813902320b8c032460f83f60b1a2f0c2470c3d05560aa85e08ae7146c31b45658b8e148c21a851b84721a0a224c5650fa6146c3ed40878ae6021c32143a5874a10e42248770874b1dfc21b844885ff0e9407641e583be0794307404b856a0bfa01ec04b007919b626e822d83ee08b2335c9431292112c4a2463f85562002172c2e50d62091c33542e5847e08ec39642ab85560b92301c66d0e2112d611f866e862b136450441a388c60fe40d180ee84b312d4301409584b202520d7c1db050d021e1e2863e80e713e407740578056066a011c02300e606bc043810500ad00ce1d8833d00650c3e25684b7083d00ce18a8033061d16ae12085aa901f0ccc244480d832a1c8a405c4390e09202601c8130858b0d34162426384c6) (ReplayFast.packedGroup 6 0x279c25684b7026a014c0eb83cb00e6048c08c829281af110426a89ef09820aa416080d70ace01c425984b703960d0c0e78a1309aa109c029880906220eec27d81c108d5035e0e682c0812701c404980d68583110426a89ef051a0a1c0688071096e074c0eb81db026a014c160829302f20026004890f089623f2153c29b07060c3437a407583ae066c00881db054d00f646a88f300ea00f2160c18b02fa0af64c28367131500f646d88dd11de00f447b42938f4a23c2069c5f101a601b2140c28105250aee0cb85fe85530c4c1d085f114920952149c7ab078a1ed2134c387000a27c44fe85f114920954131c7530e8e0e243b3425f8ea62a5c3b342578e2e0e2c38f4225898e0e34273419d833a08fc340419d89c20b942bd8003044a0c7a078c19d01e108960a9806704ad07d6315838b0c510236046825e810707d40414093844a024a12ec31f0cf9043e0ed8426808313840204097812e043a12cc0af0cba0e72089c0a9076e044a12ac13f028108e612384b4837f119c29a86c880c707e403182948333075c14340f1857e01c2001c1f50242138400180f1033227cc2bd419981e200140cc418f88d2063a056c393069a0ed40df80ad04b903c6272812101e2138421c875100061d0c33e834704720d7c19d863081e303c409084e1008208f407640f181e21384090800304e203b20ccc439023b091431840f181e2058c12c8215084200d414a40f18242138412a811d033203c4001425584aa02ac4f384290cb60b4432a42598242095e270800284ab048427083a50ab615ea129c5430e3a0e2c38a423d8852060624981db094100ce0c08465047a00ca121c4f30b0508f6236837484532a5c3a8420f802e00440b24205848a191a090c12103eb10e421940b7827e02da0e2c71901bd04860908273024204762ad811c827b0d540e886a48243047423d813d09ba10a40b8812082cf07140b381c683e71d441c5874282430f84187841f095e048209ec13d079206640f987ed02de106c1498353100107ce214841d033207cc0b7880083e71fb40ccc80b0486178209ec11d08f60e5c09e418188ca124209ec429027a05c40c0413b8dde04ea0c0c3e1061e0de209ec429018205c412c413b85820b12090c4a50301047627083a4816f09cc0b880b7050903ee1a583c5075502de26e81cd039e1c4a052c34709f9023e0fb89ff00c704544f34041874a010202ac08f014616d2020c1f50ae607d409d85510c8601042cf85ee808307d409d85510c8603b401081990452018c16d84c509e6139c1c3820f02b615ac1a680410ff6048415882bd057602941fe8205023a03ea020c62f0c4e15dc09e805503e610bc1b5846d05ba03ec158804109f202da107c4c509ce0e1c20183ff0562126c24e820f047218bc2b5862d069a0f041d480b70ff60b741548626841f0e1c30989c30b3a083a114c13901520edc4fa811305c6152c06d419983ea131407684e7070e066424082390c91066609f81510512077413084890332141a0fac02109ea03b20ccc3bd07c506161a985b482770084076813b02f504f609e86730fe219ea0bdc23f033104f611c86270fe218ba09dc4c5052a02bc09d84e7047e192209dc2950146019c0fc84c109e605440e0810f0e1e13ea08bc08d04b503ee2e1867e81ef11bc3f840ed847e03b2058c1f90162096c07982288043008400180fa81430c7c3be402180061a1436a802101421daa073c2690c2900861288020814309a426785290ec100863478003847e0284001802101ce00140cc40e78cea19ec2c686570afa19e2025c0e706090086001858d0cae19f402580a1004211641de84c50a8a0cd2010c675022e0e1c07b813f0bd20a3401081dd0ce604a60ab87fe822f19e41a480e7064e05ec33940a1800603b411e86b90142212a076c2470cc90366232849681670e4416240a18b4a039c3804021867a1cba001c2cd009604a4295863d09820b2c259800304ca0084264823d0e0614a43804021825214ac31e84c1059612cc00182650cf613142948678800704ec01080030fd21bc2039c0ed07820f143a7404b80e61a1436a804b0b760c943b0404b874a012c03986d50d0a09a405089f505b61d5454b876a814314ac02580b300e61dcc050806d05620caa039c0d900e6045c0cc82390b160c9431640d980e61594025807301b204f411c89f505b615ac1b6413d93ea0b6c4e1836c81b314ac039c23f0096001413280af0cf2280c1e08575064219ea025c04b00e61dcc3bf86850daa18e40fa80d905fa1c94236847108de083c37487790efa20341b040d98d0a03641c3876104d2133c28383bd07821dac1d9872681b31d8413481f5099e1dcc3a583490812127c03b83eb0efa1ba42308195063101ce02581850096171c0cc8253009606642cd804b01b204f40cc84c506da0e3c039852a83330914309418586b219d209ec04b0332061409e82538472148a09ec04b03320db411c813d0a5506660c2804b07aa0db418b852a830b012c2e3413d84a2120206cc1170097012c06c80fb8d0a1b54134832e81b3012c06c813d07ca183c39584c503ea094c21a875f0692066407d413d809603641b6813d030a066439f83250b590666262838f00e60b6c215407384d207d41c38507077a0be415c850504aa1ba4236819503321d743ab875b027e)) (q (ReplayFast.packedGroup 6 0xdea039c4470cb5018600089f1000201840f6807309be1fac14184df02ee0b143634085852a008203ec07d00e212e4256861680fb0314068837c80eb136c1fa842680e7035c2ad4061850e09cc02dc53d004101161d28044809301043b985bb0e7604a42fe403d89e20fc40d981850031007e1ca81d48013020c221833f00821a1400e816b0ef100060008009149201b2000c0a7000100763bf873b06661daa004c0010272029c00e400788ee1432000c00501a60002001c3550885000600180070002016c032828c8003000c003803d014602ac000845f030211e402440078002130400182a5000e279c03681fd03f602ac3628009027e11e420783ba8013117c146848b0392007a003c07309820a94030813f0eea001c01a80a300ea110c22f8477001210ea03ac45f03da122c024407388be01cc4f3806d0be212dc068828d09160724077407385521304152845f00c201d406889ef095201ca004c009092901d626082a508be01c425b807388f201f4077800903921252030c45f051a0074118848b006a028c024c421003d000e001817700da012403083a5035605a4032c1cb0fb901862238049800601b403085f08007000c000877b04e20852001c073000601941d2804880e70a3403980df037a000c03280011426038401a83a503ce0b0c0b283f9028a118416d833f091a144c203896880e7000c03282db0745007e00f80ee80cb13bc03584ad00e2018606882a08007111c26089d90542000c000844107e20a1c068807100ea074c231815f0a6e03941748654800700040e4844700060344032400380e2072c25b81cf0102149c220400181a60004001817713ce019c256806b0041016e4f3803d095a01ac0d580830ab6075c0ed830e80070004001803d80e212b4035801d027e0e8c003401d81260a22001c0030ab6000c000801d006a0604141802380f20bca00ec53b0005002618083408003034c000400793fe0b02000c001003a05441d1848d050e075c01b40018852000c26082a9087a00040bb89e700da17c425c84b3095a07f40fd80ab01a2159c064814f003208c4146826103a60254245848f00c2097c16c83cb000e0a7c039812300120a4a003c007001305f40ba88d904420972003c10300790006154800104d20024003828c80130aa40008269039a0a24003c12d0ea614b43b34001800610f42608001070e27bc11384a7095a01c401a8023051a0a1c003816505861084088801705ae076c21e80850012016c24a846502f205f448089071206243c46b82fb081a1ce2004c17902fa0022042c08500b60f6c24a405b80b604da042c29303160af202dc30105dd001e143838713de129c260800680470e1c4fe81410506156a000c153000227f44f78227095a01c40a080c5004600de01b817902fa242201bc8f503162632011c42905060974008c011044208744a64011843e265a003c46703da074c0ed81c70a6e1fd41094001800610f415484e104ee081c00387f3044e00044fb819b0cc6004401882d7003a0a3414380cd01ea0f2c17a81db00e6008c0bc8036804724ac4c78955123e008c4c3403785d619ac11082490a9e28f407c83710109007600181cd0ab5000600184e9087a001c0a98429013200d4068821102ca0b0c1468017029a123c50984c10ff20bbc00084bb068a0d7c18f8742800f000c0f6823102ba057c23384a101a21b1403884b9096612dc0e98133037e0a9c0e3830705b20aba001c00303822924001c003003a095416d80370006001c0a082e504aa00742248048800f007412a8003016e007412a82e50006098c00384dd03ee1b2c03c84490fd608bc02d891485cb095422342c188a6037212ac00305c5001e001801d05c6001c01bc17700da0954223844903560b02003c00700060b8c00e8449088e00dc163c5310ef900de23f8036816f11fc224844704c600de22789be800f000c171801d0892111c024815d02821014001801d0892111c02480e10422011426084dd0c7e0b1c01b8007016e1232003c91512d226e44dd8007136d0b8e03284ee8587169c1614003870e0074171800306461d4a171c387003a1df43a9874707420d1c3b3835f013212144fb868100ae1b42162c9ff03ee1b5c064822e844f072c0cc401d803a034e52481c0803b034c00e8177008106ae09f80d1091a24540c3898082d30544160405b844e0b9200ec0d300061384162801d009304fc1d1848d122a0b8c09f82fc803b0b6c18280e1006a034c162800309c2123448a801d00f20b9200ec01d050a09cc0a0401d8356034c00182c509c2123448a8a131252012414d82f7003901262468929122a05a44db851514ee016c02489bd05ee0cfa182c0d3070e000c1b642c589c2111a069c0d3058903c6033802081af09c401040d381ae034c1d28305149204fc24683a3122a0b8c1d282830392085407886510da90c1606983a505b60a3406980d714920bf624683a3122a072c172c17d133d0b8e0c589ae82d312341d1892902d22452162c17700ce034c01042c1874605020e0c71900d9035e22380d381a6035c03584ad13ce0f3c1b18455038211fc287891902fe23ea0e0c47f0a1e064408cc17d1345034e52480d281af035c2204103830e05f44b1891b12da25ac4a8810300b1035e06b806d0be2159c0ed80d700da17c42b381d30552) (ReplayFast.packedGroup 6 0x4a420180990562039407d40f38852020c26e813c81df137400340ad815a100a03fc31300fd014e02983a68137136404d89ee80ff13644f7807f13fe136404dc0c903ee286c116407f81de0c5403f809b03fa13644f7838713e207b451d81d48137136403f89ef070e27c407789ed01e6048c04d81a90336187a0d4c9f101361364035842913de0e1c0ac82410e0e12f418f80b30e121bec05284f10f7a1692091c0f3062a06fa079c07f008a03ba03fc9f1062a03bc0d9812303fa07ec0df81f500fe0804258407f80fe026e31582410dfd01fe26c84bd068e066c26683c30c3e056427e858f0b4a1c2427883f100fe07fc3f1825b0aba0ab4079835680ff066c2bf861f0b020f0c26686b9080614b40d483d30a5e141c13582b7056601fc1f68331013615320dfc62904821bf2091c315024627f41c3831501de07540f38a3a8247048c4fe8387037e0f44315412393fa0e1c09141bf93fa0e1c1e7842902b20f440e383090251048e1e8873c823710dc265812281df046c26c89ef03ee13643fb80ee8237046c0df81e513e227b426c806b085227bc1c381fd03d2073a0f2c4d913e207944f742018482128a0f2c1e503fb1c0c120862e83cb0e1c0f281fb886e07d631b82410e1507960f281e98482066c31541e58e1617dc0f0831f036a12241ff81950b2e0f9c24386fb0fca1c220e7c2cf0e0d046e08d82730605071e201831f0ea60ad426987368237046c0e389fd09b228244f88387039e0f3a0eac5b30e9e18bc052874080a30ffc24d83e903aa0d7c3e7805083ab16fc3c886dd0b9a1e520e7c0010852073c1ff849b0e820d7c2d9809d0c5d073e000842907fe126c1448261152e18ac2d784fd0e79071e00081be8237046c0e2c2730ab5046e1e7844104e603364fe80cd02e2046a0e0c977031623920dfc15702b2177a0d9c441079d03ee30285890bea03ec30041318eaa1de41a88347026106ae1c4819a82630fa409841a9868e082c29741a188e2201c17c419b952e09ec296419988060b3c39c82b50e89056e0d08068822b1e0c3c386db0b7a17343c240938e66024c37b40ad8b5204a203ac0ad000201d4056811501f3116400483cc80eb056c27080f900e9056e0048075048a15aa0a7c15b025103e61228480815b053c07c868901131fdc3f6400980120224056820102de1682004c00901e1053e0cc84c5048e17cc0a741998b2a1a22003c43b00a6001a0c2c47d05cd06061d8829681f306040008121030205dc14780f902a619bc35e40f981f209640c040f983020004090818113fe02bc262828f01f105460f38150830305b434440dd941a0372044c3b5011105ee0ec81cb092905b60f386ac82d713c4155843a821f105420b810e81f303e4273410f89ba043c115416983a619020b2c1db0a01053e09084e6828f129c126413182620d920a2c15b036904ee1388218826f11b40ca82e6826b03b4000817a826308241ff412d89360eaa004c009070104a62b083fe824711c41f48411059d045612280c1024207d41b641118c42180a084c1e1101d040e236869c81f3091c12940eb876e15b2060c13f018203ac1cb81c481eb0f3422c40f1869a0e4c26f80c106fd03ae09f83970182036a048c06901d60744048811a800f117c00340ef845e03244ff40e5872609f2070c3f10eed035e0f2873503ca035a00cc0a30156006206fc6eb0dbe0e2437040d783c217ea069c46703d2074c29b81c706161252068c0ef03a21dda062c15707fd02de0b984550e4102ce15a83d8812b1ecc3e583890f41008e24680950166008c04f40b38b82171416a85ce814f1e9c16a87b6813f1e4c3cb85cd0f35025636f86e105aa1baa049c5090f6502163d7879d05aa1f1a002c0050f1d018e03187d280fb1ec43cf83890f9101d6090836c80e71ccc2eb81090f95019607d872880c71bb40cb860a80b71e8415d86de80430fdc0d4802080ab0bc43d0878d05221eca024c7c907861ec201ec19d0c31002e278800a804715641af402185d205b2002c2b50f4500060028001149205da000c005149200044f880f0800b0084500800480430014165800103f227c40104009872202cc14e813a800b00140a8800905060a82004c335000b00044f88023000a000401e8009008b09cc25040098966279c0388035001100f60098004804700044f8800509e60082009c4470089001600089f101260012004c0790fd9001602d81eb000a0254042800100260014004803505a204542238022801300041688048800b0214004800500260d0c01e82a300c6284c01a8131062100f600980050012000426084db05a20d0c0248a13006a084402a815d007a027c2f54055806a284c1a187f305860fd418889e908c20512009c001002601f4146401383d6004c03289e702a601043bf877908ba1dca009c00109b601cc053807113ce00d411380550026053403a8423091606ba053c00109b6029c03ec3c900f9029e32d84b7051a0a24245813480e7000426d80a700e601c401a8055029a051c11940558982084402a40a780e6279a004c00901270a3c0004009801227c4000406583f20082030c093070901264f380ab0ca90026053804900c2072c0044063888a0192024c001014e0774030844703961b0401080630091029e030844703320bca04ac44501e2115417940938192))) (q (q (ReplayFast.packedGroup 6 0x76c1ff805307d21bca010c40307fe0fa4212401d81060662007c431087e035c0f7804e800f00141478005000e05dc0a989ff0132008403f81f700ea0074500808f015e05ac00783c70abe0c7c0c8818d004602340e48a491215007600289ff013201fc03a8051015e10b43ef87c905aa1e7a007c7a10f660b543e54007800a0224002800f004200cc260801d09ba01640a987f3041e012400384f300d20a52003c07f00ea001c018803f031a19a2024c59500090076007807f0105003e002808900b2083c0a9807f006601d40028a0100420c7c0078007052a200404c814902960d540718072800f137403f8075000e0192007c07f000a01d4019802100b2003c0a98049003a0a52024c31f00620ffc201849907d210940328731009211940ef804a806317ec30486010a1217d2007c153140227cc01884dd0abe0c7c007403187fe0fa439887c90f6214243794021800a0a3c03f83a5000a280403f8005006607dc03a803113fe02640bb815302be014405180af07ea00840cf808c804315542af803f063e0ffc24c806f0042029c2be805a80a300140bb815313fe01fc03a80af003b026400e404f88fe0142018c07f000a00cc0fb84c100ea035c0f78059041e1fcc02e84dd006202bc3fb8547018e013c034c9e10fcd00c603f805900ba083c018817103b6111c2bc4031800a07dc14a803300fe01d406b81ef00b2017426e866d045606f403c81d10062111c4928931134e26b44ae824f020a168a032c09310061cca02fc9ff0009017602c8153006601d403f800507fe0fa439885d50f921f643d8860d025e14240f186d480b305dc0024053935a269c12782bf12b901463eb89b0807f1bac06f86c303361b82019c001000900862e0809f0dbd00761ff849b07d21e7c03e835e800b01fc03a8639007e00140a8800504a2001403f80750042030400e815902c603d402884dd000e014a010c07f074a0014060807500fe05640028163027e15a407a803309ba0084029c31f00b100860ac844700a6008423082d30a1a11b407d85990efd00ce098874a803b10a40ac801d01ea01641f5803300ee100202cc2c70bae1ecc05287a080a3110c028805380ee0a6c4be405190ea21dc3f4400580fe01d40028638803b10a404184dd06aa014c21d400580fe001403a801c800b0144002807f0a7e13740414051800a01fc1d2823d00fe00141d280f300ea01fc0c685fd0efa1b540cb8144800b01d403f80050c71012e1ff81b50a060f9c0d84005800a00fe03a807f003b09043864005800a01fc03a801d008a178c0ab864b063e0ffc31a849b07d2193c21d82dd06d2191200ec005003a07ac51d401d800a01fc03a816d02b200fc30485cf00960074034836f032a06dc3c3404b8b9e1e6c04e814e807f056401f804b00d209bc0ca828703ba0514080404b82b2012c18f812907fe0fa402880590bae02743d0405986aa07440b4404b82b2012c04a40518f3e02742ea404b891a03bc028403f812200760ac806502b2058c18f855f078e260c22184dd001f001c37b85d70f8204b41ff400580ea001403f8638800b01fc007803f000a01d400e815902520ffc201809909360ac4120871b056a044402f8728803b003c002803f00fe27d432c83b7097e01d428b8611099a0f0c14b858f0a39003e002803f001e01d403f813902b2100c094809905c201da007c13901d6044c3c5805d001e0d3c0ad80fc801f02a403f80750dca111c007801d067e187449b820d12fd00fe01f804b00fe01d40ac8058809701fc01f80750a2e001402584f30c22063c08887f1101e03dc23681dd0a3a068c23181a502cd012e03a807f009616aa032c3930159012e03f807502b2090409484030d86026415880e500ca196201fc03f00ea01fc002804b08ae1dbc0ac809587fe0c7c24d85d7012a13f43d0404b80fe01d401f804b09ee01ee0ac8128809701fc03a803f0b7601fc03a8159063a04a424d809d0f361b7c0258796807f001403f807502b20c7c09483ff080602641f3849909360ac4072806f012203942af803f035101be2e785c50bae17243f084630206271201fc0e50abe141c130805b007e203c08a80bf08161d541c384fe80b71bac1d587b6807f07743f085070906098409583d6800b01fc03a80050c96178c0ab865303c20c7c31a8487021211b431d8461007e0fec312403f80fe01d401f400580fe01d40b18159000a071a02cc129048201ba002c07b00b601d403f813902b2086c09180ff02520ffc20183e9004a1f343d1800506b60ee408587c2804b07842b884890372009402c851f0652064a091c07f00ea17f202dc07b00ea01fc02d8069032a056408081290ae213da080c1010251016e0ac8129063e0ffc1f3810109ee15c409184eb00b5048e2b881e1037e0654243846d05ce1d32080c5ff013a162203dc07f00ea058c09186530bc607840ab807b03de04f203dc07500fe048c329803f843609dc124854f0202046c2a085190bc6055c0f08403091206d403d803f0325048e03f807502c6056409181c783de035c09ec44712f1048e091806904de02440e4828a812309bc048412382460edc05480eb027216da091c07500fe058c09e8122835306a437c41bf83c204243ff85ce835317641d587c2827b0564223814f07ba026415880e5078e157c4c1412382b2) (ReplayFast.packedGroup 6 0x85400184550092060c025400383a2006c29581d7042a01140258183031a0124524804312222454001803c8087074400d852b03ae085452481d9122218640ce82390e4607840214049809225ea025c1d10a56075c10a89ab009304d430c404583a2006c29581d7042a062c0c38191135e26ac4ba81d9082618640ce818501021c8c10782ec8037072c00d818b030e01144ba401b8092201400d8172809324240c188e3008b201422a403b807618a2020c0050476176a01fc005026900c60028684805f08640ed80b080470a64010400f804600bc0078001003900be011800f0002001402086388047003c000802f006210a401f804509aa27c419c862f0092000400289f10042135419c862f0786184c26781dd03c2163c2ef8635035e008a024c80f090e189c236846f0c6a0fc423080d0807f00fc4f88020807f003c01f8805070e0e841e88005046e19ea022c441006100fe0178237000a19fc28883c50cf100c6007806b09ae00841b18001005e0b7c01886330a9218ba01dc005046e19d2018c00f0ade0b7c03584d7004213bc1c3803107a21d02018c2df00d6135c01084ef070e0d8c01883d10ec500c61a3800507a219ec3b281f107d200ea007c00f006200ce0028241046e1992018c0050c3e08ec309400f800a003c07686850cca00cc33d802f0cfa046c01888050cfd00c6002839f073200c433a4033800a003c076803f0d09003e11d800e806306ac010400f800a03b4017870d0e0a046c21b870709aa0ce438180310bee055c0f0859908de1c241f884890666003c37d4031800a03b4386802f0e0a046c383803102ba057c362803307e6135426084f313f207e404b84ba8067001408d8707099e099415c8709000a03b438684d513e211f40114031800a03b438684d5099e019c03689e70d72099405584b90caa015c2838021077a0b44030402f800a00c43418637005e0004385403180621dfc002851a806300cc267803f0ed200c44f88a95004100fe1d082e28063001434182670e1600040184033800a1a0a018c2370c6d00be01782350c6d00be000870b000a08ec341402588be06940f68167040604ea011c4630e4607440704021804218ac00282370ced008600280010dfe08ec33b401d848a005e00280168033001430940178d0a08dc31c401382fe0644476400f8b3204dc0da400b89e609d4132804c8013073410a4005800a0a3c00440058016002426e81f7009202ac05183f5000a005c0b78020800b0014004800f0016004c29c80af1402026402581f7003205dc10780450045004e00480490146002c05583f509ba07dc260801d011e00940178547018e111c0098592805f05c400540258016002402484dd13de001418980c9004a19b200ec0090092007400781ef001607dc22387f7005e151a00ec0090092002c26e81f7006200742a340318fee0022005c0091402002a017c0c705e5007606489ee801700240fb8005001e007401f802f001627fc04c804b00460484019836c80471ebc2aa87b9078a008c12181170f1227243e940238a161482005c02f001e00140248099008a0014004801d005e012404c803f001e012c01884c10ba21f4439681df009e054c3ff878904860ec40058022809f05dc004404b800a0114042404993fe002201fc009003a003c00289ff013202bc01f8045848e1c7c35f8716807f10c400287d10e5a06843ea4033848e095a018c5f9048e182a017c59500110076004809b13fd003e0008009800a0024189800e8013002400289f1001d0026002801d00120014181802584c208a43b1400f823a1dca004c005003a0024002800f004a0bfc4f8864c804b00140078031004a00ba018c20513e21f1a017c091000a27c41d284ed000a0db43dc86ed0ba215f43ce402581e2003e002811d001e0092004c0450011003e18a80050ec61d443a1844d05a90026002800f05fe00240608005001e002409080f903e60db2007c00906260092004c009000a1d8a004c005001e131409084190e8600241128750801f003c012c0050ee5008e03187d307de11cc228401d8bca1c12007c9f1000a003c18a8763000a1d0c3a881ab0e09003e002800f13fa136450489ed13e210141c383cf0852086c00e80ff0606098411487990f521f140aa8607068e00941ae401d93fa1364002800f141227c41c3801d004609841144023819a0a2200ec7990c8e172c05287a8801f07140d940078382061c0c1890a800b001414780051402001c0fb807f098201d4007802313fe023c057817707e600740b5803102a600ba018c7e9024a284c06c810f1531007603f8005000e008c03a803113fe02bc0bb8153003900c60bb84c10302054c1d280a08047003c002802300b100be03b840100aa0fac1634023841e07dc3fb8801029a1374010c1650455007603b83a50805003e002800700fe01640a9800f13fe02bc0108023003a119c50081f70762198419e8125028e05ec509822b03b62a62011c07f00ea00140038059001e008423f87d7087e10c40118a49039624640c5804e804711fc3eb811914922462010c9ff015e054c26081810039003e02c815300660014500800703ee01fc2608075041e017c05580af00320534010800f005e049400e402188421fcc107815309e200843f482ed02c10086218843f01ae07bc01082e7011a)) (q (ReplayFast.packedGroup 5 0xc038401185922822006c2070066001e003800d0021001e00a8005000e00444f883a1002e19ec214800f000a184c00289ed00420efc015867f09a214cc2f485450941005e00883a1000e27c42148015001e00844f682370c5e0efc015863307d2154c31a802301ce009430d4011803a0014309823f002d001e01f8017002a00144f883a106c61efc00f80050022075c22a81cb050a0354003401f810e08dc1e083c50d31004600f817f02ea00444c1401f934206240c8896f149223da00ac01f046e0054000862c802b005400fc0050cf1005611d87008023292401c400d89de003c000800d002210a44f784a7003e005401583e9004703142ef400d801e00ac4f784ef003e003421484a713fa00540a786e2802b128401a81328023004400684ef085220144fe801500f61aba00ac237002320140008632801b27bc256809900e2003401d80990021003600a813f0019005600a8022803f0a644fe8026802b007c11b8014804f04e40148140803f27bc256809900e218bc1e18389068e00544f784c306e602d428382610446087c0e58286802b27f41668027017600dc00f8027002a27f434a869102b2117201bc01f004e20144fe8693013a0b342c8401f802a02644f784ab100a0a644fe85d30736050c05c82b1003e1a6c2c8868b0d661aac3518333020e161200fc9ef0956026407484f913fa050c1cd80b9002a12a427782990cf600dc34f868d05021a9c1a589c9003e1ad201bc4290f0215243434027813227f44f784ad00e2184a00ac9ef095a026403889fd0c26026401b801193de12ac0a180b9002a0a644fe801108ea032c013403793fa19d44f784a713fa00dc2778429100a27f433f802b016619ca01bc09d0ac61632013c9fd004d0076103801c806b076c069400d866e0e84189800d028100b601685628027004c489817d133500ae017802b0c6100be002867d000208ec382402b800a08dc33e401b83f213cc099802f042e11e4069401194120e7c06e84ab0171000e008801b00061c64132899702fa2442008c01b042a072400d80111356000c4c6821d052a02641258207006e033c063827f12ca251c08f826d0aae27cc523810d0cce02f435f8248802305e414a8067006a006c10a824b040e000c4cb8279002200ac01e401189c2010400d8003132e00444a0812704da155c086824880830a64045403d8ce200dc06380108057069c0ce401b84ea006c0fc82cb052a074c046400983920022014c299001b011c0068029004f030c06d401b8036074c0e68047004e00ac0e181ad007a0904020403d8bba08dc2f3401b8006073401b40038396074400d852b03ae) (q (ReplayFast.packedGroup 3 0x2600380050396002400c8265002500260048274800700342748007095a135c008800b0476001437e80150e0612c40014015805627b4005823b0e0e0fa4006800700221bf421484a7065a06ec37d400d800e00bc4f6800b04761c1c4f783990042002c003833904761c0c1e185530e120c6c2fb801b002a039c35c40078016003411d80070c3d002e0058031048e00143328001002d002e0028017002219d400e800f005a163426089f10042005400587e90cf60b542be809913ee195a005c001000a129c259800b0f5a27ba00ec017000a00440078673005619d44f6867f085a02ca00cc1c90429005e00680188007) (ReplayFast.packedGroup 1 0x3c0038001001608fc11d870d000e0034256800309de1eb44f68003000e001400480b705e5))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19094 : (runProg 6 (evenMask 217) (s19094,get4 s19094 0) p19094).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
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
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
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
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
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
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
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
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h36 h46 h54 h58 h63 h64 h76 h87 h94 h100 h109 h114 h127 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u87 (R u71 Z321 71) 87)
  have u69 := (R u87 (R u71 Z325 71) 87)
  have u67 := (R u87 (R u71 Z328 71) 87)
  have u79 := (R u87 (R u71 Z330 71) 87)
  have u103 := (R u87 (R u71 Z332 71) 87)
  have u12 := (R u76 Z546 76)
  have u84 := (R u20 Z970 20)
  have u23 := (R u87 Z1129 87)
  have u92 := (R u28 Z1394 28)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u148 := (R Z3509 u208 208)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s19094 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z6040,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u121 Z1276 121),(R (R (R Z2585 u54 54) u58 58) u178 178),Z5283⟩,⟨⟨(R u7 Z344 7),Z6424,(R u7 Z344 7),(R u7 Z344 7)⟩,(R (R (R Z1630 u30 30) u64 64) u160 160),Z2878,(R (R Z5450 u36 36) u100 100)⟩,⟨⟨Z653,Z6831,Z653,Z653⟩,Z1952,(R u63 Z3231 63),(R (R (R Z5590 u36 36) u100 100) u109 109)⟩,⟨⟨(R u20 Z980 20),Z7562,(R u20 Z980 20),(R u20 Z980 20)⟩,Z2239,(R (R Z4423 u36 36) u100 100),Z5715⟩⟩,⟨⟨⟨(R u1 Z39 1),Z6128,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u28 Z1349 28),Z2662,Z5341⟩,⟨⟨(R Z462 u12 12),Z6512,(R Z462 u12 12),(R Z462 u12 12)⟩,(R u65 Z1694 65),(R u121 Z2949 121),Z5479⟩,⟨⟨(R u7 Z716 7),Z6978,(R u7 Z716 7),(R u7 Z716 7)⟩,(R u7 Z1987 7),Z3382,Z5621⟩,⟨⟨Z1054,Z7630,Z1054,Z1054⟩,(R u76 Z2287 76),Z4976,Z5784⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z6248,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u28 (R u20 Z1405 20) 28),(R (R (R Z2715 u84 84) u100 100) u114 114),Z5386⟩,⟨⟨(R u76 Z529 76),Z6644,(R u76 Z529 76),(R u76 Z529 76)⟩,(R (R Z1761 u100 100) u114 114),(R u126 (R u121 Z2998 121) 126),Z5518⟩,⟨⟨(R u1 Z823 1),Z7223,(R u1 Z823 1),(R u1 Z823 1)⟩,(R (R (R Z2078 u72 72) u100 100) u103 103),Z3498,(R (R Z5665 u36 36) u100 100)⟩,⟨Z1115,(R u63 Z2404 63),Z5019,(R Z5833 u109 109)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z6328,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,Z1553,(R u126 Z2806 126),Z5428⟩,⟨⟨(R (R u76 Z598 76) u92 92),Z6793,(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,Z1879,Z3071,Z5557⟩,⟨⟨(R Z911 u84 84),Z7393,(R Z911 u84 84),(R Z911 u84 84)⟩,(R (R (R Z2161 u46 46) u58 58) u170 170),Z3645,(R (R (R Z5685 u36 36) u100 100) u109 109)⟩,⟨(R u20 Z1195 20),(R Z2504 u128 128),Z5201,Z5964⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z6056,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u28 Z1290 28),Z2620,Z5296⟩,⟨⟨(R u1 Z398 1),Z6444,(R u1 Z398 1),(R u1 Z398 1)⟩,(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z2904 u54 54) u64 64) u184 184),(R Z5456 u109 109)⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z6835,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,Z1963,Z3318,(R (R Z5594 u36 36) u100 100)⟩,⟨⟨(R u28 (R u20 Z985 20) 28),Z7576,(R u28 (R u20 Z985 20) 28),(R u28 (R u20 Z985 20) 28)⟩,Z2243,Z4935,(R Z5741 u114 114)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z6176,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1388 u92 92),Z2666,(R (R Z5353 u36 36) u100 100)⟩,⟨⟨(R u76 Z479 76),Z6532,(R u76 Z479 76),(R u76 Z479 76)⟩,(R u65 Z1701 65),(R u121 Z2955 121),(R Z5486 u109 109)⟩,⟨⟨(R u7 Z723 7),Z7032,(R u7 Z723 7),(R u7 Z723 7)⟩,(R u7 Z1995 7),Z3388,(R Z5630 u109 109)⟩,⟨⟨(R Z1074 u69 69),Z7683,(R Z1074 u69 69),(R Z1074 u69 69)⟩,(R (R (R Z2316 u46 46) u61 61) u173 173),Z4987,(R Z5796 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z6268,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R u28 (R Z1417 u12 12) 28),Z2731,Z5399⟩,⟨⟨(R u76 Z576 76),Z6664,(R u76 Z576 76),(R u76 Z576 76)⟩,(R Z1787 u36 36),(R u57 Z3022 57),(R (R (R Z5524 u36 36) u100 100) u109 109)⟩,⟨⟨(R u65 Z843 65),Z7247,(R u65 Z843 65),(R u65 Z843 65)⟩,(R u57 Z2089 57),Z3519,(R (R Z5669 u36 36) u100 100)⟩,⟨(R u87 (R u71 Z1158 71) 87),(R (R (R (R Z2451 u79 79) u103 103) u109 109) u127 127),(R Z5034 u109 109),Z5845⟩⟩,⟨⟨⟨(R u7 Z308 7),Z6352,(R u7 Z308 7),(R u7 Z308 7)⟩,(R u63 Z1566 63),(R u126 Z2818 126),(R Z5435 u109 109)⟩,⟨⟨Z615,Z6806,Z615,Z615⟩,Z1903,Z3105,(R Z5563 u109 109)⟩,⟨⟨(R (R Z916 u84 84) u114 114),Z7484,(R (R Z916 u84 84) u114 114),(R (R Z916 u84 84) u114 114)⟩,Z2187,Z3691,(R (R Z5690 u36 36) u100 100)⟩,⟨(R u87 Z1212 87),(R u57 Z2509 57),(R (R Z5210 u36 36) u100 100),Z5980⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z6080,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1322,(R Z2635 u179 179),Z5314⟩,⟨⟨(R u65 Z424 65),Z6464,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u1 Z1663 1),(R Z2925 u128 128),(R Z5467 u114 114)⟩,⟨⟨Z689,Z6852,Z689,Z689⟩,Z1972,Z3328,Z5606⟩,⟨⟨(R u28 (R u20 Z990 20) 28),Z7586,(R u28 (R u20 Z990 20) 28),(R u28 (R u20 Z990 20) 28)⟩,Z2269,Z4961,Z5756⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6200,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1392 u92 92),(R u20 Z2673 20),(R (R (R Z5357 u36 36) u100 100) u114 114)⟩,⟨⟨Z483,Z6584,Z483,Z483⟩,Z1712,(R u121 Z2959 121),(R Z5497 u114 114)⟩,⟨⟨(R Z779 u12 12),Z7126,(R Z779 u12 12),(R Z779 u12 12)⟩,Z2038,Z3425,Z5645⟩,⟨⟨Z1082,Z7732,Z1082,Z1082⟩,(R u126 Z2388 126),(R (R (R Z4994 u36 36) u100 100) u109 109),Z5809⟩⟩,⟨⟨⟨Z247,Z6284,Z247,Z247⟩,Z1464,(R (R (R Z2741 u54 54) u61 61) u181 181),Z5413⟩,⟨⟨(R u76 Z585 76),Z6708,(R u76 Z585 76),(R u76 Z585 76)⟩,Z1805,(R u57 Z3032 57),(R (R Z5528 u36 36) u100 100)⟩,⟨⟨(R u65 Z853 65),Z7307,(R u65 Z853 65),(R u65 Z853 65)⟩,(R u121 Z2119 121),Z3583,(R (R (R Z5674 u36 36) u100 100) u114 114)⟩,⟨(R u87 (R u71 Z1167 71) 87),Z2463,(R Z5045 u114 114),(R Z5855 u114 114)⟩⟩,⟨⟨⟨(R u7 Z336 7),Z6376,(R u7 Z336 7),(R u7 Z336 7)⟩,(R u87 Z1581 87),(R u63 Z2830 63),Z5441⟩,⟨⟨Z625,Z6812,Z625,Z625⟩,(R (R (R Z1921 u69 69) u103 103) u109 109),(R u126 (R u121 Z3155 121) 126),Z5578⟩,⟨⟨(R u87 Z961 87),Z7499,(R u87 Z961 87),(R u87 Z961 87)⟩,Z2207,Z3854,(R (R (R Z5695 u36 36) u100 100) u114 114)⟩,⟨(R u57 Z1239 57),(R u121 Z2544 121),(R Z5227 u109 109),Z6004⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z6104,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,(R (R Z1340 u92 92) u94 94),Z2649,Z5325⟩,⟨⟨Z440,Z6484,Z440,Z440⟩,(R u1 Z1677 1),(R u57 Z2939 57),Z5474⟩,⟨⟨(R Z704 u94 94),Z6883,(R Z704 u94 94),(R Z704 u94 94)⟩,Z1976,Z3355,Z5613⟩,⟨⟨(R Z1044 u23 23),Z7602,(R Z1044 u23 23),(R Z1044 u23 23)⟩,(R u76 Z2278 76),(R (R Z4967 u36 36) u100 100),(R Z5768 u114 114)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z6232,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u28 Z1398 28),(R u20 Z2681 20),(R (R Z5361 u36 36) u100 100)⟩,⟨⟨(R Z515 u12 12),Z6620,(R Z515 u12 12),(R Z515 u12 12)⟩,(R Z1735 u36 36),(R u121 Z2963 121),(R (R Z5509 u36 36) u100 100)⟩,⟨⟨(R u76 Z796 76),Z7177,(R u76 Z796 76),(R u76 Z796 76)⟩,Z2054,Z3445,(R (R Z5658 u36 36) u100 100)⟩,⟨⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z7828,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,(R u126 Z2394 126),(R (R Z4998 u36 36) u100 100),(R (R Z5826 u109 109) u114 114)⟩⟩,⟨⟨⟨Z269,Z6304,Z269,Z269⟩,Z1485,Z2767,Z5420⟩,⟨⟨(R u76 Z594 76),Z6750,(R u76 Z594 76),(R u76 Z594 76)⟩,(R (R (R Z1816 u67 67) u100 100) u103 103),(R u121 Z3048 121),Z5538⟩,⟨⟨(R u20 Z879 20),Z7346,(R u20 Z879 20),(R u20 Z879 20)⟩,Z2136,Z3610,(R (R (R (R Z5681 u36 36) u100 100) u109 109) u114 114)⟩,⟨(R u87 (R u71 Z1174 71) 87),Z2485,Z5054,Z5866⟩⟩,⟨⟨⟨(R u7 Z340 7),Z6400,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u28 Z1611 28),(R u87 Z2855 87),(R (R (R Z5446 u36 36) u100 100) u109 109)⟩,⟨⟨(R (R (R Z649 u69 69) u79 79) u109 109),Z6816,(R (R (R Z649 u69 69) u79 79) u109 109),(R (R (R Z649 u69 69) u79 79) u109 109)⟩,Z1928,(R u126 Z3207 126),Z5584⟩,⟨⟨(R u28 (R u20 Z975 20) 28),Z7520,(R u28 (R u20 Z975 20) 28),(R u28 (R u20 Z975 20) 28)⟩,Z2233,Z4313,(R (R Z5700 u36 36) u100 100)⟩,⟨(R u121 Z1268 121),(R u121 Z2551 121),(R Z5241 u114 114),Z6024⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z6044,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u121 Z1279 121),(R (R (R Z2586 u54 54) u58 58) u178 178),(R Z5287 u109 109)⟩,⟨⟨Z387,Z6428,Z387,Z387⟩,Z1640,Z2888,(R (R Z5451 u36 36) u100 100)⟩,⟨⟨Z654,Z6832,Z654,Z654⟩,Z1954,(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),(R (R Z5591 u36 36) u100 100)⟩,⟨⟨(R u28 (R u20 Z981 20) 28),Z7564,(R u28 (R u20 Z981 20) 28),(R u28 (R u20 Z981 20) 28)⟩,Z2240,Z4603,Z5723⟩⟩,⟨⟨⟨(R u1 Z40 1),Z6148,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1358,Z2663,Z5345⟩,⟨⟨(R u76 Z469 76),Z6516,(R u76 Z469 76),(R u76 Z469 76)⟩,(R u65 Z1695 65),(R u121 Z2950 121),(R Z5483 u109 109)⟩,⟨⟨(R u7 Z719 7),Z6988,(R u7 Z719 7),(R u7 Z719 7)⟩,(R u7 Z1990 7),Z3384,Z5623⟩,⟨⟨Z1056,Z7632,Z1056,Z1056⟩,(R Z2289 u100 100),Z4977,Z5786⟩⟩,⟨⟨⟨Z141,Z6252,Z141,Z141⟩,(R u28 Z1407 28),(R (R (R Z2716 u84 84) u100 100) u114 114),(R Z5390 u109 109)⟩,⟨⟨(R (R Z545 u67 67) u79 79),Z6648,(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,(R (R Z1762 u100 100) u114 114),Z3018,Z5519⟩,⟨⟨(R u1 Z828 1),Z7227,(R u1 Z828 1),(R u1 Z828 1)⟩,(R (R (R Z2081 u72 72) u100 100) u103 103),Z3501,(R (R (R Z5666 u36 36) u100 100) u114 114)⟩,⟨(R Z1123 u94 94),(R u63 Z2407 63),Z5022,(R Z5835 u109 109)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),Z6332,(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,Z1554,(R u126 Z2807 126),Z5429⟩,⟨⟨Z599,Z6802,Z599,Z599⟩,Z1885,(R u28 Z3081 28),(R Z5559 u109 109)⟩,⟨⟨(R (R Z912 u84 84) u114 114),Z7398,(R (R Z912 u84 84) u114 114),(R (R Z912 u84 84) u114 114)⟩,Z2183,Z3651,(R (R (R Z5687 u36 36) u100 100) u114 114)⟩,⟨Z1197,(R Z2505 u128 128),Z5206,Z5968⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z6060,(R u1 Z18 1),(R u1 Z18 1)⟩,(R u28 Z1291 28),Z2623,(R Z5301 u114 114)⟩,⟨⟨(R u65 Z415 65),Z6448,(R u65 Z415 65),(R u65 Z415 65)⟩,(R (R Z1656 u94 94) u128 128),Z2911,Z5459⟩,⟨⟨Z679,Z6836,Z679,Z679⟩,Z1965,Z3319,(R (R Z5595 u36 36) u100 100)⟩,⟨⟨(R u28 (R u20 Z987 20) 28),Z7582,(R u28 (R u20 Z987 20) 28),(R u28 (R u20 Z987 20) 28)⟩,Z2245,(R (R Z4940 u36 36) u100 100),Z5745⟩⟩,⟨⟨⟨(R u65 Z64 65),Z6184,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1389 u92 92),Z2667,(R (R Z5354 u36 36) u100 100)⟩,⟨⟨(R u76 Z480 76),Z6572,(R u76 Z480 76),(R u76 Z480 76)⟩,(R u65 Z1703 65),(R u121 Z2956 121),Z5489⟩,⟨⟨(R u7 Z725 7),Z7104,(R u7 Z725 7),(R u7 Z725 7)⟩,(R u7 Z1996 7),Z3390,Z5636⟩,⟨⟨Z1076,Z7701,Z1076,Z1076⟩,(R (R (R Z2318 u46 46) u61 61) u173 173),Z4989,Z5799⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z6272,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,Z1447,Z2735,Z5401⟩,⟨⟨(R u76 Z577 76),Z6672,(R u76 Z577 76),(R u76 Z577 76)⟩,(R Z1788 u36 36),(R u63 (R u57 Z3029 57) 63),(R (R Z5525 u36 36) u100 100)⟩,⟨⟨(R u65 Z845 65),Z7259,(R u65 Z845 65),(R u65 Z845 65)⟩,(R u57 Z2095 57),Z3522,(R (R Z5670 u36 36) u100 100)⟩,⟨(R u87 (R u71 Z1161 71) 87),(R (R (R Z2452 u79 79) u103 103) u127 127),(R Z5036 u114 114),Z5848⟩⟩,⟨⟨⟨(R u7 Z315 7),Z6356,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u63 Z1569 63),(R Z2821 u114 114),(R Z5437 u114 114)⟩,⟨⟨Z620,Z6807,Z620,Z620⟩,(R (R Z1918 u103 103) u109 109),(R (R Z3119 u92 92) u128 128),Z5570⟩,⟨⟨(R u20 Z926 20),Z7493,(R u20 Z926 20),(R u20 Z926 20)⟩,Z2188,Z3696,(R (R Z5691 u36 36) u100 100)⟩,⟨(R u87 Z1217 87),(R u57 Z2512 57),Z5222,Z5984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z6084,(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z1336 u92 92) u94 94),Z2643,(R (R Z5315 u36 36) u100 100)⟩,⟨⟨(R u65 Z427 65),Z6468,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u1 Z1666 1),(R Z2926 u128 128),Z5468⟩,⟨⟨(R Z701 u94 94),Z6854,(R Z701 u94 94),(R Z701 u94 94)⟩,Z1973,Z3351,Z5608⟩,⟨⟨(R (R u20 Z993 20) u148 148),Z7587,(R (R u20 Z993 20) u148 148),(R (R u20 Z993 20) u148 148)⟩,(R u76 Z2272 76),Z4962,Z5759⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6212,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1393,(R u20 Z2675 20),(R (R Z5358 u36 36) u100 100)⟩,⟨⟨Z485,Z6592,Z485,Z485⟩,Z1720,(R u121 Z2960 121),Z5500⟩,⟨⟨(R Z780 u12 12),Z7127,(R Z780 u12 12),(R Z780 u12 12)⟩,Z2044,Z3427,Z5648⟩,⟨⟨Z1088,Z7792,Z1088,Z1088⟩,(R u126 Z2390 126),(R (R Z4995 u36 36) u100 100),Z5812⟩⟩,⟨⟨⟨Z259,Z6288,Z259,Z259⟩,(R (R (R Z1469 u30 30) u61 61) u157 157),Z2761,Z5415⟩,⟨⟨(R u76 Z587 76),Z6712,(R u76 Z587 76),(R u76 Z587 76)⟩,(R (R (R Z1813 u67 67) u100 100) u103 103),(R u57 Z3034 57),(R (R Z5529 u36 36) u100 100)⟩,⟨⟨Z864,Z7323,Z864,Z864⟩,(R u121 Z2123 121),Z3585,(R (R Z5676 u36 36) u100 100)⟩,⟨(R u87 (R u71 Z1169 71) 87),(R (R (R Z2475 u46 46) u64 64) u176 176),Z5047,(R Z5858 u114 114)⟩⟩,⟨⟨⟨(R u7 Z337 7),Z6392,(R u7 Z337 7),(R u7 Z337 7)⟩,(R u87 Z1584 87),(R u63 Z2836 63),(R (R Z5443 u36 36) u100 100)⟩,⟨⟨Z631,Z6813,Z631,Z631⟩,(R (R Z1922 u69 69) u109 109),(R u126 (R u121 Z3157 121) 126),Z5579⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z7508,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,(R Z2212 u171 171),Z3866,(R (R (R Z5696 u36 36) u100 100) u114 114)⟩,⟨(R u57 Z1242 57),(R u121 Z2547 121),Z5231,Z6008⟩⟩⟩,⟨⟨⟨⟨Z35,Z6108,Z35,Z35⟩,Z1341,Z2658,(R (R Z5328 u36 36) u100 100)⟩,⟨⟨Z450,Z6492,Z450,Z450⟩,(R u1 Z1678 1),(R u57 Z2945 57),Z5476⟩,⟨⟨(R u7 Z707 7),Z6946,(R u7 Z707 7),(R u7 Z707 7)⟩,(R u7 Z1981 7),Z3372,Z5615⟩,⟨⟨(R Z1047 u23 23),Z7603,(R Z1047 u23 23),(R Z1047 u23 23)⟩,Z2280,Z4968,Z5772⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z6236,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u28 (R u20 Z1399 20) 28),(R u20 Z2684 20),Z5371⟩,⟨⟨(R Z517 u12 12),Z6628,(R Z517 u12 12),(R Z517 u12 12)⟩,Z1743,(R u121 Z2964 121),(R Z5513 u109 109)⟩,⟨⟨(R u76 Z797 76),Z7179,(R u76 Z797 76),(R u76 Z797 76)⟩,(R Z2055 u36 36),Z3469,(R (R Z5661 u36 36) u100 100)⟩,⟨⟨Z1103,Z7838,Z1103,Z1103⟩,(R Z2396 u109 109),(R (R Z5000 u36 36) u100 100),(R Z5828 u109 109)⟩⟩,⟨⟨⟨Z270,Z6308,Z270,Z270⟩,(R Z1495 u94 94),Z2770,(R Z5423 u109 109)⟩,⟨⟨(R (R u76 Z595 76) u92 92),Z6751,(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,(R (R Z1817 u67 67) u103 103),(R u121 Z3058 121),Z5540⟩,⟨⟨Z882,Z7350,Z882,Z882⟩,Z2151,Z3613,(R (R (R Z5682 u36 36) u100 100) u109 109)⟩,⟨(R u87 (R u71 Z1175 71) 87),Z2487,Z5193,Z5869⟩⟩,⟨⟨⟨(R u7 Z341 7),Z6404,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u28 Z1612 28),(R u87 Z2858 87),(R (R Z5447 u36 36) u100 100)⟩,⟨⟨(R (R Z650 u69 69) u109 109),Z6817,(R (R Z650 u69 69) u109 109),(R (R Z650 u69 69) u109 109)⟩,Z1937,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R Z5587 u36 36) u100 100)⟩,⟨⟨(R u20 Z976 20),Z7535,(R u20 Z976 20),(R u20 Z976 20)⟩,Z2236,Z4369,(R (R Z5702 u36 36) u100 100)⟩,⟨(R u121 Z1270 121),Z2563,Z5245,Z6028⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z6048,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u121 Z1280 121),Z2613,(R Z5290 u109 109)⟩,⟨⟨(R u1 Z389 1),Z6432,(R u1 Z389 1),(R u1 Z389 1)⟩,(R (R Z1653 u92 92) u94 94),(R (R (R Z2899 u54 54) u64 64) u184 184),(R (R Z5452 u36 36) u100 100)⟩,⟨⟨Z657,Z6833,Z657,Z657⟩,Z1957,(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),(R (R (R Z5592 u36 36) u100 100) u114 114)⟩,⟨⟨(R u20 Z982 20),Z7567,(R u20 Z982 20),(R u20 Z982 20)⟩,Z2241,(R (R Z4925 u36 36) u100 100),(R Z5730 u109 109)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z6160,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1379,Z2664,Z5350⟩,⟨⟨(R u76 Z470 76),Z6524,(R u76 Z470 76),(R u76 Z470 76)⟩,(R u65 Z1698 65),(R u121 Z2951 121),(R Z5484 u109 109)⟩,⟨⟨(R u7 Z720 7),Z6990,(R u7 Z720 7),(R u7 Z720 7)⟩,(R u7 Z1992 7),Z3385,(R Z5625 u109 109)⟩,⟨⟨Z1058,Z7639,Z1058,Z1058⟩,Z2310,(R (R Z4979 u36 36) u100 100),(R Z5793 u109 109)⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z6260,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,(R u28 (R u20 Z1409 20) 28),(R (R Z2717 u84 84) u100 100),(R Z5395 u109 109)⟩,⟨⟨(R u76 Z573 76),Z6652,(R u76 Z573 76),(R u76 Z573 76)⟩,(R (R Z1764 u100 100) u114 114),(R u63 (R u57 Z3019 57) 63),(R (R Z5521 u36 36) u100 100)⟩,⟨⟨(R u1 Z830 1),Z7242,(R u1 Z830 1),(R u1 Z830 1)⟩,Z2083,Z3503,(R (R Z5667 u36 36) u100 100)⟩,⟨(R Z1124 u94 94),(R u63 Z2413 63),Z5027,(R Z5840 u114 114)⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),Z6340,(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,(R u63 Z1557 63),(R u126 Z2812 126),(R (R Z5431 u36 36) u100 100)⟩,⟨⟨Z606,Z6803,Z606,Z606⟩,Z1888,(R u28 Z3091 28),(R Z5561 u109 109)⟩,⟨⟨(R (R Z913 u84 84) u114 114),Z7440,(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,Z2185,Z3663,(R (R Z5688 u36 36) u100 100)⟩,⟨(R u20 Z1200 20),(R Z2506 u128 128),Z5208,Z5972⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6068,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u28 Z1302 28),Z2632,Z5305⟩,⟨⟨(R u65 Z418 65),Z6452,(R u65 Z418 65),(R u65 Z418 65)⟩,(R (R (R Z1658 u92 92) u94 94) u128 128),Z2916,Z5461⟩,⟨⟨Z680,Z6837,Z680,Z680⟩,Z1968,Z3322,(R (R Z5596 u36 36) u100 100)⟩,⟨⟨(R u28 (R u20 Z988 20) 28),Z7584,(R u28 (R u20 Z988 20) 28),(R u28 (R u20 Z988 20) 28)⟩,Z2248,(R (R Z4954 u36 36) u100 100),Z5748⟩⟩,⟨⟨⟨(R u65 Z65 65),Z6188,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1390 u92 92),(R u20 Z2670 20),(R (R (R Z5355 u36 36) u100 100) u109 109)⟩,⟨⟨(R u76 Z481 76),Z6576,(R u76 Z481 76),(R u76 Z481 76)⟩,(R u65 Z1704 65),(R u121 Z2957 121),Z5490⟩,⟨⟨Z758,Z7107,Z758,Z758⟩,(R u7 Z1997 7),Z3415,(R Z5641 u114 114)⟩,⟨⟨Z1077,Z7703,Z1077,Z1077⟩,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R Z4992 u36 36) u100 100),Z5800⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z6276,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,Z1459,Z2738,(R Z5406 u114 114)⟩,⟨⟨(R u76 Z579 76),Z6680,(R u76 Z579 76),(R u76 Z579 76)⟩,(R Z1790 u36 36),(R u63 (R u57 Z3030 57) 63),(R (R (R Z5526 u36 36) u100 100) u114 114)⟩,⟨⟨(R u65 Z847 65),Z7261,(R u65 Z847 65),(R u65 Z847 65)⟩,(R u121 Z2112 121),Z3524,(R (R (R Z5672 u36 36) u100 100) u109 109)⟩,⟨(R u87 (R u71 Z1163 71) 87),(R (R (R (R Z2453 u79 79) u103 103) u109 109) u127 127),Z5038,Z5850⟩⟩,⟨⟨⟨(R (R u7 Z317 7) u23 23),Z6360,(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,(R Z1574 u23 23),Z2825,Z5439⟩,⟨⟨Z621,Z6809,Z621,Z621⟩,(R (R (R Z1919 u69 69) u103 103) u109 109),(R (R Z3120 u92 92) u128 128),(R Z5575 u114 114)⟩,⟨⟨(R Z943 u23 23),Z7496,(R Z943 u23 23),(R Z943 u23 23)⟩,Z2189,Z3756,(R (R (R Z5693 u36 36) u100 100) u114 114)⟩,⟨Z1223,(R u57 Z2516 57),(R (R Z5223 u36 36) u100 100),Z5988⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z6092,(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z1337 u92 92) u94 94),Z2645,(R Z5321 u114 114)⟩,⟨⟨(R u65 Z430 65),Z6472,(R u65 Z430 65),(R u65 Z430 65)⟩,(R u1 Z1672 1),(R Z2928 u128 128),Z5470⟩,⟨⟨(R Z702 u94 94),Z6879,(R Z702 u94 94),(R Z702 u94 94)⟩,Z1974,Z3352,Z5610⟩,⟨⟨Z1023,Z7599,Z1023,Z1023⟩,Z2274,Z4964,(R Z5763 u109 109)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6216,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u28 Z1395 28),Z2677,(R (R Z5359 u36 36) u100 100)⟩,⟨⟨Z493,Z6600,Z493,Z493⟩,Z1729,(R u121 Z2961 121),Z5503⟩,⟨⟨Z782,Z7142,Z782,Z782⟩,(R Z2052 u36 36),Z3428,Z5650⟩,⟨⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z7796,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,(R u126 Z2391 126),(R (R (R Z4996 u36 36) u100 100) u114 114),(R Z5820 u109 109)⟩⟩,⟨⟨⟨Z267,Z6292,Z267,Z267⟩,(R (R (R Z1470 u30 30) u61 61) u157 157),Z2764,Z5418⟩,⟨⟨(R u76 Z590 76),Z6718,(R u76 Z590 76),(R u76 Z590 76)⟩,(R (R (R Z1814 u67 67) u100 100) u103 103),(R u121 Z3046 121),(R (R Z5530 u36 36) u100 100)⟩,⟨⟨(R u20 Z875 20),Z7329,(R u20 Z875 20),(R u20 Z875 20)⟩,(R u121 Z2125 121),Z3608,(R (R Z5678 u36 36) u100 100)⟩,⟨(R u87 (R u71 Z1171 71) 87),(R (R (R Z2477 u46 46) u64 64) u176 176),Z5049,(R Z5860 u114 114)⟩⟩,⟨⟨⟨(R u7 Z338 7),Z6394,(R u7 Z338 7),(R u7 Z338 7)⟩,(R (R Z1602 u79 79) u127 127),(R u63 Z2839 63),(R (R Z5444 u36 36) u100 100)⟩,⟨⟨(R (R Z646 u69 69) u79 79),Z6814,(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,(R (R (R Z1923 u69 69) u103 103) u109 109),(R u126 Z3197 126),Z5581⟩,⟨⟨(R u28 (R u20 Z972 20) 28),Z7518,(R u28 (R u20 Z972 20) 28),(R u28 (R u20 Z972 20) 28)⟩,Z2220,Z3868,(R (R Z5698 u36 36) u100 100)⟩,⟨(R u57 Z1248 57),(R u121 Z2548 121),Z5233,Z6012⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z6112,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u28 Z1346 28),Z2660,Z5336⟩,⟨⟨Z459,Z6500,Z459,Z459⟩,(R u65 Z1689 65),(R u57 Z2946 57),Z5477⟩,⟨⟨(R u7 Z710 7),Z6955,(R u7 Z710 7),(R u7 Z710 7)⟩,(R u7 Z1984 7),Z3373,Z5618⟩,⟨⟨(R Z1049 u23 23),Z7625,(R Z1049 u23 23),(R Z1049 u23 23)⟩,(R u76 Z2281 76),(R Z4971 u109 109),(R Z5777 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z6240,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u28 Z1401 28),Z2697,(R Z5382 u109 109)⟩,⟨⟨(R Z518 u12 12),Z6632,(R Z518 u12 12),(R Z518 u12 12)⟩,Z1756,(R u126 (R u121 Z2992 121) 126),Z5516⟩,⟨⟨Z800,Z7185,Z800,Z800⟩,Z2070,Z3471,(R (R Z5663 u36 36) u100 100)⟩,⟨⟨Z1108,Z7844,Z1108,Z1108⟩,Z2401,Z5010,(R Z5829 u109 109)⟩⟩,⟨⟨⟨Z290,Z6316,Z290,Z290⟩,(R Z1496 u94 94),Z2771,Z5426⟩,⟨⟨(R (R u76 Z596 76) u92 92),Z6766,(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,Z1871,(R u121 Z3059 121),Z5546⟩,⟨⟨Z895,Z7351,Z895,Z895⟩,(R (R (R Z2157 u46 46) u58 58) u170 170),Z3632,(R (R (R Z5683 u36 36) u100 100) u109 109)⟩,⟨Z1182,Z2489,Z5195,Z5956⟩⟩,⟨⟨⟨(R u7 Z342 7),Z6408,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1614,(R u87 Z2864 87),(R (R (R Z5448 u36 36) u100 100) u114 114)⟩,⟨⟨(R (R (R Z651 u69 69) u79 79) u109 109),Z6818,(R (R (R Z651 u69 69) u79 79) u109 109),(R (R (R Z651 u69 69) u79 79) u109 109)⟩,(R (R (R Z1948 u46 46) u54 54) u166 166),(R u63 Z3228 63),(R (R Z5588 u36 36) u100 100)⟩,⟨⟨(R u28 (R u20 Z978 20) 28),Z7544,(R u28 (R u20 Z978 20) 28),(R u28 (R u20 Z978 20) 28)⟩,Z2237,Z4405,(R (R Z5703 u36 36) u100 100)⟩,⟨(R u121 Z1271 121),(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R Z5256 u36 36) u100 100),Z6032⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z6052,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1288,Z2619,(R Z5292 u114 114)⟩,⟨⟨(R u1 Z392 1),Z6440,(R u1 Z392 1),(R u1 Z392 1)⟩,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z2900 u54 54) u64 64) u184 184),Z5455⟩,⟨⟨Z663,Z6834,Z663,Z663⟩,Z1959,(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191),(R (R Z5593 u36 36) u100 100)⟩,⟨⟨(R u28 (R u20 Z984 20) 28),Z7575,(R u28 (R u20 Z984 20) 28),(R u28 (R u20 Z984 20) 28)⟩,Z2242,Z4933,Z5736⟩⟩,⟨⟨⟨(R u65 Z62 65),Z6172,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1384,Z2665,(R (R Z5352 u36 36) u100 100)⟩,⟨⟨(R u76 Z478 76),Z6528,(R u76 Z478 76),(R u76 Z478 76)⟩,(R u65 Z1700 65),(R u121 Z2954 121),(R Z5485 u109 109)⟩,⟨⟨(R u7 Z722 7),Z7006,(R u7 Z722 7),(R u7 Z722 7)⟩,(R u7 Z1993 7),Z3386,(R Z5627 u109 109)⟩,⟨⟨Z1067,Z7641,Z1067,Z1067⟩,Z2313,(R Z4983 u109 109),(R Z5794 u109 109)⟩⟩,⟨⟨⟨(R (R (R (R Z190 u67 67) u72 72) u84 84) u100 100),Z6264,(R (R (R (R Z190 u67 67) u72 72) u84 84) u100 100),(R (R (R (R Z190 u67 67) u72 72) u84 84) u100 100)⟩,(R u28 (R u20 Z1412 20) 28),(R (R (R Z2718 u84 84) u100 100) u114 114),(R Z5397 u114 114)⟩,⟨⟨(R u76 Z574 76),Z6656,(R u76 Z574 76),(R u76 Z574 76)⟩,Z1765,(R u57 Z3021 57),(R (R Z5522 u36 36) u100 100)⟩,⟨⟨(R u65 Z840 65),Z7244,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u57 Z2086 57),Z3505,(R (R Z5668 u36 36) u100 100)⟩,⟨(R Z1126 u94 94),(R (R (R Z2450 u79 79) u109 109) u127 127),(R Z5032 u109 109),(R Z5841 u114 114)⟩⟩,⟨⟨⟨(R u7 Z304 7),Z6348,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u63 Z1560 63),(R u126 Z2813 126),Z5433⟩,⟨⟨Z609,Z6804,Z609,Z609⟩,Z1897,(R (R (R Z3092 u58 58) u64 64) u188 188),(R Z5562 u109 109)⟩,⟨⟨(R (R Z914 u84 84) u114 114),Z7457,(R (R Z914 u84 84) u114 114),(R (R Z914 u84 84) u114 114)⟩,Z2186,Z3689,(R (R Z5689 u36 36) u100 100)⟩,⟨(R u87 Z1210 87),Z2507,Z5209,Z5976⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z6076,(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R (R Z1313 u30 30) u58 58) u154 154),(R Z2634 u179 179),Z5310⟩,⟨⟨(R u65 Z422 65),Z6460,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1659,Z2923,Z5462⟩,⟨⟨Z683,Z6838,Z683,Z683⟩,Z1971,Z3323,Z5601⟩,⟨⟨(R u20 Z989 20),Z7585,(R u20 Z989 20),(R u20 Z989 20)⟩,Z2254,Z4955,Z5750⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6192,(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z1391 u92 92),Z2671,(R (R Z5356 u36 36) u100 100)⟩,⟨⟨(R u76 Z482 76),Z6580,(R u76 Z482 76),(R u76 Z482 76)⟩,Z1706,(R u121 Z2958 121),(R Z5494 u114 114)⟩,⟨⟨Z774,Z7122,Z774,Z774⟩,Z2030,Z3422,Z5643⟩,⟨⟨Z1079,Z7728,Z1079,Z1079⟩,(R u126 Z2386 126),(R (R Z4993 u36 36) u100 100),(R Z5805 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z6280,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,Z1461,(R (R (R Z2740 u54 54) u61 61) u181 181),Z5410⟩,⟨⟨(R u76 Z583 76),Z6688,(R u76 Z583 76),(R u76 Z583 76)⟩,Z1791,(R u63 (R u57 Z3031 57) 63),(R (R Z5527 u36 36) u100 100)⟩,⟨⟨(R u65 Z851 65),Z7262,(R u65 Z851 65),(R u65 Z851 65)⟩,(R u121 Z2117 121),Z3581,(R (R Z5673 u36 36) u100 100)⟩,⟨(R u87 (R u71 Z1165 71) 87),Z2454,Z5040,(R Z5854 u114 114)⟩⟩,⟨⟨⟨(R u7 Z335 7),Z6368,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1580,(R u63 Z2827 63),Z5440⟩,⟨⟨Z623,Z6811,Z623,Z623⟩,(R (R Z1920 u69 69) u103 103),(R (R Z3123 u92 92) u128 128),Z5577⟩,⟨⟨Z958,Z7498,Z958,Z958⟩,Z2198,Z3823,(R (R (R Z5694 u36 36) u100 100) u114 114)⟩,⟨(R (R Z1234 u72 72) u84 84),(R u57 Z2518 57),Z5224,Z5996⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z6100,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1339 u94 94),Z2646,Z5323⟩,⟨⟨(R u65 Z431 65),Z6476,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u1 Z1674 1),(R Z2930 u128 128),(R Z5473 u109 109)⟩,⟨⟨(R Z703 u94 94),Z6881,(R Z703 u94 94),(R Z703 u94 94)⟩,Z1975,Z3353,(R Z5611 u114 114)⟩,⟨⟨Z1032,Z7601,Z1032,Z1032⟩,(R u76 Z2275 76),Z4966,(R Z5766 u109 109)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6224,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u28 (R u20 Z1396 20) 28),(R u20 Z2679 20),(R (R Z5360 u36 36) u100 100)⟩,⟨⟨(R Z514 u12 12),Z6604,(R Z514 u12 12),(R Z514 u12 12)⟩,Z1732,(R u121 Z2962 121),Z5504⟩,⟨⟨(R Z783 u12 12),Z7165,(R Z783 u12 12),(R Z783 u12 12)⟩,(R Z2053 u36 36),Z3443,(R (R Z5654 u36 36) u100 100)⟩,⟨⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z7813,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,(R u126 Z2393 126),(R (R Z4997 u36 36) u100 100),(R Z5821 u109 109)⟩⟩,⟨⟨⟨Z268,Z6300,Z268,Z268⟩,(R (R (R Z1471 u30 30) u61 61) u157 157),Z2766,(R (R Z5419 u36 36) u100 100)⟩,⟨⟨(R (R u76 Z593 76) u92 92),Z6720,(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,(R (R Z1815 u67 67) u100 100),(R u121 Z3047 121),(R Z5534 u109 109)⟩,⟨⟨(R u20 Z877 20),Z7330,(R u20 Z877 20),(R u20 Z877 20)⟩,(R Z2131 u109 109),Z3609,(R (R (R Z5680 u36 36) u100 100) u109 109)⟩,⟨(R u87 (R u71 Z1172 71) 87),(R (R (R Z2478 u46 46) u64 64) u176 176),Z5052,Z5864⟩⟩,⟨⟨⟨(R u7 Z339 7),Z6396,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1606,Z2852,(R (R Z5445 u36 36) u100 100)⟩,⟨⟨(R (R (R Z647 u69 69) u79 79) u109 109),Z6815,(R (R (R Z647 u69 69) u79 79) u109 109),(R (R (R Z647 u69 69) u79 79) u109 109)⟩,Z1924,(R u126 Z3198 126),Z5582⟩,⟨⟨(R u20 Z973 20),Z7519,(R u20 Z973 20),(R u20 Z973 20)⟩,Z2222,Z4197,(R (R Z5699 u36 36) u100 100)⟩,⟨(R u121 Z1265 121),(R u121 Z2550 121),(R (R Z5235 u36 36) u100 100),Z6020⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z6120,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u28 Z1347 28),Z2661,(R (R Z5340 u36 36) u100 100)⟩,⟨⟨(R Z461 u12 12),Z6508,(R Z461 u12 12),(R Z461 u12 12)⟩,(R u65 Z1692 65),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),Z5478⟩,⟨⟨(R u7 Z713 7),Z6968,(R u7 Z713 7),(R u7 Z713 7)⟩,(R u7 Z1986 7),Z3375,(R Z5619 u114 114)⟩,⟨⟨(R u87 Z1051 87),Z7628,(R u87 Z1051 87),(R u87 Z1051 87)⟩,(R u76 Z2284 76),Z4975,Z5781⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z6244,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u28 (R u20 Z1403 20) 28),(R (R Z2714 u84 84) u114 114),Z5383⟩,⟨⟨Z519,Z6636,Z519,Z519⟩,(R (R Z1759 u100 100) u114 114),(R u126 (R u121 Z2997 121) 126),Z5517⟩,⟨⟨(R u76 Z803 76),Z7221,(R u76 Z803 76),(R u76 Z803 76)⟩,(R (R Z2077 u100 100) u103 103),Z3472,(R (R (R Z5664 u36 36) u100 100) u109 109)⟩,⟨⟨Z1114,Z7851,Z1114,Z1114⟩,Z2402,Z5016,(R Z5832 u109 109)⟩⟩,⟨⟨⟨Z293,Z6324,Z293,Z293⟩,(R Z1498 u94 94),(R u126 Z2800 126),Z5427⟩,⟨⟨(R (R u76 Z597 76) u92 92),Z6777,(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,Z1873,(R u121 Z3060 121),Z5549⟩,⟨⟨Z907,Z7367,Z907,Z907⟩,(R (R (R Z2159 u46 46) u58 58) u170 170),Z3642,(R (R (R Z5684 u36 36) u100 100) u109 109)⟩,⟨(R u20 Z1193 20),(R Z2503 u128 128),(R (R Z5196 u36 36) u100 100),Z5960⟩⟩,⟨⟨⟨(R u7 Z343 7),Z6416,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u28 Z1623 28),(R (R Z2872 u103 103) u127 127),(R (R Z5449 u36 36) u100 100)⟩,⟨⟨Z652,Z6827,Z652,Z652⟩,(R (R (R Z1950 u46 46) u54 54) u166 166),(R u63 Z3229 63),(R (R Z5589 u36 36) u100 100)⟩,⟨⟨(R u28 (R u20 Z979 20) 28),Z7559,(R u28 (R u20 Z979 20) 28),(R u28 (R u20 Z979 20) 28)⟩,Z2238,(R (R Z4421 u36 36) u100 100),(R (R Z5705 u36 36) u100 100)⟩,⟨(R u121 Z1274 121),(R (R (R Z2582 u54 54) u58 58) u178 178),Z5275,Z6036⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19094 ok19094)
