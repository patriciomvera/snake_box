import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s40939 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342667) (lf 10066984982) (lf 57349)) (node (lf 1008911880453030032) (lf 8412535036313332006936) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 1153027620231151792) (lf 7379562420672666271798) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 131407277777123) (lf 1130491477735243802) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 9731907717) (lf 1008889888743620632) (lf 11140726822) (lf 9731907717)) (node (lf 11879637129) (lf 7379508363183486566428) (lf 11879637129) (lf 11879637129)) (node (lf 8486466157489704943750) (lf 1080983764853276730) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1974385) (lf 16845881406) (lf 1974385) (lf 1974385))) (node (node (lf 10805715081) (lf 963870381587218443) (lf 10805715081) (lf 10805715081)) (node (lf 4228243495) (lf 9150666010240467468316) (lf 4228243495) (lf 4228243495)) (node (lf 12396716465226540187664) (lf 125357748158536) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 17249018081) (lf 108860778528776) (lf 17249018081) (lf 17249018081))) (node (node (lf 85232590957989897477251082) (lf 1117012563684425818) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 103915996995749) (lf 136350985551916) (lf 103915996995749) (lf 103915996995749)) (node (lf 1126020317460381850) (lf 1117024657037197418) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3326241) (lf 693636807732150292) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1138821) (lf 3490145) (lf 90170288537626) (lf 1138821)) (node (lf 15235113123) (lf 8486367048604578218008) (lf 15235113123) (lf 15235113123)) (node (lf 14161600707) (lf 8412679167994082541622) (lf 14161600707) (lf 14161600707)) (node (lf 132506789404901) (lf 1130496975696117792) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 1155085) (lf 85771235573788) (lf 11811815472) (lf 1155085)) (node (lf 58826892337187) (lf 819740901202378780) (lf 58826892337187) (lf 58826892337187)) (node (lf 128106595131529) (lf 1117024657037197370) (lf 128106595131529) (lf 128106595131529)) (node (lf 974947) (lf 1130534361507938372) (lf 974947) (lf 974947))) (node (node (lf 15944596496403) (lf 126452897726522) (lf 15944596496403) (lf 15944596496403)) (node (lf 62125695688749) (lf 8412535047308448284716) (lf 62125695688749) (lf 62125695688749)) (node (lf 1728709) (lf 8486529212276024311894) (lf 1728709) (lf 1728709)) (node (lf 3326211) (lf 9395404812) (lf 3326211) (lf 3326211))) (node (node (lf 2214830101) (lf 15301640203) (lf 2214830101) (lf 2214830101)) (node (lf 135802505322647) (lf 1026919677798334516) (lf 135802505322647) (lf 135802505322647)) (node (lf 123160269373654) (lf 1130514566271811592) (lf 123160269373654) (lf 123160269373654)) (node (lf 3440941) (lf 84667764260884) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1409359877) (lf 3244399) (lf 6494019613846566944800) (lf 1409359877)) (node (lf 125905692565667) (lf 8486511163792654336024) (lf 125905692565667) (lf 125905692565667)) (node (lf 1646789) (lf 1026920777712959542) (lf 1646789) (lf 1646789)) (node (lf 16712016073) (lf 137999715794980) (lf 16712016073) (lf 16712016073))) (node (node (lf 253969) (lf 819749693805658119) (lf 13288210502) (lf 253969)) (node (lf 24741897609229) (lf 8412580074508629049372) (lf 24741897609229) (lf 24741897609229)) (node (lf 15906414733) (lf 8265123235300205346880) (lf 15906414733) (lf 15906414733)) (node (lf 1126035161941164210) (lf 6051162634893771505672) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 84023517546404981246148614) (lf 105560230330375) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 132504104607919) (lf 8855301941074556616748) (lf 132504104607919) (lf 132504104607919)) (node (lf 14430036119) (lf 125358956118106) (lf 14430036119) (lf 14430036119)) (node (lf 3260685) (lf 693631313797922828) (lf 3260685) (lf 3260685))) (node (node (lf 4228112411) (lf 7895909108658213191704) (lf 4228112411) (lf 4228112411)) (node (lf 12685058205) (lf 8855337974269622157364) (lf 12685058205) (lf 12685058205)) (node (lf 6778806339) (lf 1130514566540247052) (lf 6778806339) (lf 6778806339)) (node (lf 3522871) (lf 11811553300) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1105927) (lf 3449251) (lf 93469494558756) (lf 1105927)) (node (lf 10846928735012479320070) (lf 136349643374616) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 56630687883331) (lf 12885426234) (lf 56630687883331) (lf 56630687883331)) (node (lf 62129856929839) (lf 1130507971483648042) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1695919) (lf 864790088797028359) (lf 1044942878440718398) (lf 1695919)) (node (lf 103915460010125) (lf 8486511165991677591580) (lf 103915460010125) (lf 103915460010125)) (node (lf 7449862223) (lf 126456722931776) (lf 7449862223) (lf 7449862223)) (node (lf 25233924214) (lf 7305586267904576503816) (lf 25233924214) (lf 25233924214))) (node (node (lf 1261021641035644936) (lf 981902375839809622) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 3959873587) (lf 8486511174787770613804) (lf 3959873587) (lf 3959873587)) (node (lf 2039961) (lf 131956428636256) (lf 2039961) (lf 2039961)) (node (lf 3277079) (lf 93467883945996) (lf 3277079) (lf 3277079))) (node (node (lf 87046201075363972919820312) (lf 8855211858086892765208) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 105565935550638) (lf 8855473082258443518004) (lf 105565935550638) (lf 105565935550638)) (node (lf 195719848296484) (lf 138004682096660) (lf 195719848296484) (lf 195719848296484)) (node (lf 3195205) (lf 87970996813846) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 548869) (lf 3260753) (lf 1044939577221431318) (lf 548869)) (node (lf 3422855203) (lf 100065759117336) (lf 3422855203) (lf 3422855203)) (node (lf 1153027620096835744) (lf 8486367065097252634678) (lf 1153027620096835744) (lf 1153027620096835744)) (node (lf 131407277777095) (lf 1130500273828397082) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 110511187435657) (lf 1080947482513244184) (lf 96768432144426) (lf 110511187435657)) (node (lf 15637815461) (lf 8412526031313100505116) (lf 15637815461) (lf 15637815461)) (node (lf 44535120453641) (lf 15033172026) (lf 44535120453641) (lf 44535120453641)) (node (lf 202317723467824) (lf 16846143582) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 1543675923) (lf 1008906381418037302) (lf 1543675923) (lf 1543675923)) (node (lf 11879702695) (lf 7379508371979579588652) (lf 11879702695) (lf 11879702695)) (node (lf 6107619411) (lf 1117002666804592712) (lf 6107619411) (lf 6107619411)) (node (lf 17248821441) (lf 15570370568) (lf 17248821441) (lf 17248821441))) (node (node (lf 85772310036618) (lf 1117015860944044039) (lf 85772310036618) (lf 85772310036618)) (node (lf 103366241173668) (lf 7896026217641687826484) (lf 103366241173668) (lf 103366241173668)) (node (lf 794653) (lf 1130480481410842632) (lf 794653) (lf 794653)) (node (lf 3162407) (lf 10066509844) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1204359) (lf 3424613) (lf 96767358402586) (lf 1204359)) (node (lf 55528357404707) (lf 8486403077401597247512) (lf 55528357404707) (lf 55528357404707)) (node (lf 1613893) (lf 117659958689846) (lf 1613893) (lf 1613893)) (node (lf 136905372803303) (lf 1130514567882424352) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 9887652990688889487364) (lf 1008892087766876188) (lf 108864402407486) (lf 9887652990688889487364)) (node (lf 90067113590792198824411146) (lf 963856087936090140) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 58829979639883) (lf 8043681241621995257920) (lf 58829979639883) (lf 58829979639883)) (node (lf 679987) (lf 138004280164422) (lf 679987) (lf 679987))) (node (node (lf 29138736029701) (lf 136348770959418) (lf 29138736029701) (lf 29138736029701)) (node (lf 62125695672337) (lf 100067101294636) (lf 62125695672337) (lf 62125695672337)) (node (lf 52232641372183) (lf 1035945569153761366) (lf 52232641372183) (lf 52232641372183)) (node (lf 3514795) (lf 76971182817292) (lf 3514795) (lf 3514795))) (node (node (lf 103914386186381) (lf 131948912394247) (lf 103914386186381) (lf 103914386186381)) (node (lf 1107989974220161174) (lf 7379562419573154644020) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1843297) (lf 1130534357481406472) (lf 1843297) (lf 1843297)) (node (lf 3211569) (lf 792721498568917012) (lf 3211569) (lf 3211569)))) (node (node (node (lf 2483134469) (lf 3375473) (lf 108862389141536) (lf 2483134469)) (node (lf 15369347237) (lf 123155503644696) (lf 15369347237) (lf 15369347237)) (node (lf 13490495621) (lf 8855473083357955145782) (lf 13490495621) (lf 13490495621)) (node (lf 1630363545429098538) (lf 1130500274633703462) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 385055) (lf 864785690750451723) (lf 13556645962) (lf 385055)) (node (lf 1351104630041640972) (lf 105563585773596) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 129755929673868) (lf 119859653066816) (lf 129755929673868) (lf 129755929673868)) (node (lf 8121147447) (lf 7453115184498247565320) (lf 8121147447) (lf 8121147447))) (node (node (lf 118209782145171) (lf 1080969472745799744) (lf 118209782145171) (lf 118209782145171)) (node (lf 132504104607917) (lf 900814490588217388) (lf 132504104607917) (lf 132504104607917)) (node (lf 1843415) (lf 1080983764853407834) (lf 1843415) (lf 1843415)) (node (lf 3211535) (lf 87970325725196) (lf 3211535) (lf 3211535))) (node (node (lf 6375858207) (lf 702645111867277336) (lf 6375858207) (lf 6375858207)) (node (lf 35738356244535) (lf 8486466143189543338036) (lf 35738356244535) (lf 35738356244535)) (node (lf 15504023779) (lf 137998775795732) (lf 15504023779) (lf 15504023779)) (node (lf 3473723) (lf 655380) (lf 3473723) (lf 3473723)))) (node (node (node (lf 581639) (lf 3187075) (lf 11006509092) (lf 581639)) (node (lf 88859811120685952352403462) (lf 7379472334386467536924) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 98531217821732469624815622) (lf 109958276907066) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 110620845065368920025317422) (lf 138000118448170) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 2214731789) (lf 963869285364187188) (lf 127556100161598) (lf 2214731789)) (node (lf 8707655931444491223180) (lf 123155772080156) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14966972615) (lf 136352327729216) (lf 14966972615) (lf 14966972615)) (node (lf 16712130793) (lf 7453205256490795139080) (lf 16712130793) (lf 16712130793))) (node (node (lf 10805780631) (lf 1035945568885194763) (lf 10805780631) (lf 10805780631)) (node (lf 12282405043) (lf 123156845821996) (lf 12282405043) (lf 12282405043)) (node (lf 6376087635) (lf 126459138850916) (lf 6376087635) (lf 6376087635)) (node (lf 3490073) (lf 108861046964236) (lf 3490073) (lf 3490073))) (node (node (lf 88521223381137) (lf 7084360455804573614104) (lf 88521223381137) (lf 88521223381137)) (node (lf 175926223028272) (lf 136351522422836) (lf 175926223028272) (lf 175926223028272)) (node (lf 128108474179749) (lf 1130494776001740822) (lf 128108474179749) (lf 128108474179749)) (node (lf 3211591) (lf 6493992586751244533782) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 155659) (lf 3490135) (lf 1044943975268007958) (lf 155659)) (node (lf 11208532131) (lf 1008889885857628184) (lf 11208532131) (lf 11208532131)) (node (lf 5570601027) (lf 8265042165009354391606) (lf 5570601027) (lf 5570601027)) (node (lf 131407143526567) (lf 1130512368456482842) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 106507) (lf 10201686040) (lf 11409162282) (lf 106507)) (node (lf 127555161342116) (lf 819740897981153308) (lf 127555161342116) (lf 127555161342116)) (node (lf 1477224663142137864) (lf 1117018059967332410) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 132507057856689) (lf 1130512370872401982) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1812127763) (lf 1080963973643681803) (lf 1812127763) (lf 1812127763)) (node (lf 12819226795) (lf 8486313016404165951532) (lf 12819226795) (lf 12819226795)) (node (lf 1794259) (lf 8265123247394833252438) (lf 1794259) (lf 1794259)) (node (lf 3195139) (lf 855758701360300040) (lf 3195139) (lf 3195139))) (node (node (lf 1286173) (lf 15033171979) (lf 1286173) (lf 1286173)) (node (lf 11437512784544503578662) (lf 8486322028001467220020) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 53332690034719) (lf 1130493675550572552) (lf 53332690034719) (lf 53332690034719)) (node (lf 3309863) (lf 738675003700232212) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1335435) (lf 3359079) (lf 111061009776666) (lf 1335435)) (node (lf 55528357404677) (lf 8265105198911463276568) (lf 55528357404677) (lf 55528357404677)) (node (lf 11953940559313576148996) (lf 8855419040162426601526) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15638257865) (lf 1130534359092019232) (lf 15638257865) (lf 15638257865))) (node (node (lf 10537279629) (lf 1035913685531148316) (lf 15570812990) (lf 10537279629)) (node (lf 783720904639398026) (lf 1035913683047759900) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 12175328519692063694858) (lf 900825485704495168) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 2023635) (lf 138004280197194) (lf 2023635) (lf 2023635))) (node (node (lf 10182836931262867980292) (lf 900825487919087680) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 11216124826914795126800) (lf 1035922479140782124) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 12618104422856248573974) (lf 131955757547606) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3211529) (lf 6493929530858903093260) (lf 3211529) (lf 3211529))) (node (node (lf 846764701413228684) (lf 1117024658312331376) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 34638576050203) (lf 8412580087702768582708) (lf 34638576050203) (lf 34638576050203)) (node (lf 1585320401457250336) (lf 1130491476795719692) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3375413) (lf 765702099425329172) (lf 3375413) (lf 3375413)))) (node (node (node (lf 4630814725) (lf 3539313) (lf 15570567200) (lf 4630814725)) (node (lf 99517413499013) (lf 9150611964845915668504) (lf 99517413499013) (lf 99517413499013)) (node (lf 15369543813) (lf 9150666024534118629430) (lf 15369543813) (lf 15369543813)) (node (lf 1974509) (lf 1130512369261789222) (lf 1974509) (lf 1974509))) (node (node (lf 1187979) (lf 1026915279751708683) (lf 14898937936) (lf 1187979)) (node (lf 97318390292621) (lf 963856089278496796) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436465223) (lf 8855446067257749012544) (lf 5436465223) (lf 5436465223)) (node (lf 16712130791) (lf 765686706262409224) (lf 16712130791) (lf 16712130791))) (node (node (lf 963870386017198214) (lf 12886040640) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 16174686353) (lf 963864885371519020) (lf 16174686353) (lf 16174686353)) (node (lf 15101255881) (lf 8486529217773582450784) (lf 15101255881) (lf 15101255881)) (node (lf 3326223) (lf 7453223273088327909388) (lf 3326223) (lf 3326223))) (node (node (lf 53330676293663) (lf 6641602569237720039448) (lf 53330676293663) (lf 53330676293663)) (node (lf 35738356211743) (lf 8412697181293080428596) (lf 35738356211743) (lf 35738356211743)) (node (lf 15504007331) (lf 138000118136852) (lf 15504007331) (lf 15504007331)) (node (lf 3350935) (lf 909831583300042772) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1630343) (lf 83571943604235) (lf 7453376408669798318116) (lf 1630343)) (node (lf 15503581351) (lf 8412490002516081475612) (lf 15503581351) (lf 15503581351)) (node (lf 127007486189767) (lf 1008923970718318650) (lf 127007486189767) (lf 127007486189767)) (node (lf 132507192058063) (lf 16845766704) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 3288473609) (lf 1026919680415924276) (lf 1071984267817238596) (lf 3288473609)) (node (lf 1433647) (lf 9150611967044938924060) (lf 1433647) (lf 1433647)) (node (lf 53331750412361) (lf 9150548940839411433544) (lf 53331750412361) (lf 53331750412361)) (node (lf 2105595) (lf 90169080578056) (lf 2105595) (lf 2105595))) (node (node (lf 1269787) (lf 1008926172627337306) (lf 1269787) (lf 1269787)) (node (lf 12282388627) (lf 9150611975841031946284) (lf 12282388627) (lf 12282388627)) (node (lf 6107521051) (lf 9150666049822886068324) (lf 6107521051) (lf 6107521051)) (node (lf 3277083) (lf 15570403340) (lf 3277083) (lf 3277083))) (node (node (lf 123705863938193) (lf 8486313005409049673752) (lf 123705863938193) (lf 123705863938193)) (node (lf 106115691421873) (lf 981884780365168694) (lf 106115691421873) (lf 106115691421873)) (node (lf 1062975421309026468) (lf 1130507970141470742) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3342663) (lf 93468555034646) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 548883) (lf 3244383) (lf 87971265249306) (lf 548883)) (node (lf 11476983971) (lf 10201022488) (lf 11476983971) (lf 11476983971)) (node (lf 13624713411) (lf 8855337975369133785142) (lf 13624713411) (lf 13624713411)) (node (lf 8781695141208057757862) (lf 138004279803930) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1155211) (lf 819740897712504839) (lf 8781505956480817807402) (lf 1155211)) (node (lf 127555161325704) (lf 8043600157037493141532) (lf 127555161325704) (lf 127555161325704)) (node (lf 13490512009) (lf 15435874362) (lf 13490512009) (lf 13490512009)) (node (lf 1085498367919587504) (lf 138004280098878) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 14161207443) (lf 119852807700491) (lf 14161207443) (lf 14161207443)) (node (lf 16040583343) (lf 7084369473998944649260) (lf 16040583343) (lf 16040583343)) (node (lf 14430134467) (lf 1008923971389489238) (lf 14430134467) (lf 14430134467)) (node (lf 3260675) (lf 127552476282888) (lf 3260675) (lf 3260675))) (node (node (lf 15944730714125) (lf 1080989262411497483) (lf 15944730714125) (lf 15944730714125)) (node (lf 105015642841239) (lf 900818886352912436) (lf 105015642841239) (lf 105015642841239)) (node (lf 123710025195735) (lf 16845438984) (lf 123710025195735) (lf 123710025195735)) (node (lf 3260715) (lf 10334978068) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1597603) (lf 3391851) (lf 7453376403172240179226) (lf 1597603)) (node (lf 11611185315) (lf 117657945423896) (lf 11611185315) (lf 11611185315)) (node (lf 125907571876035) (lf 1008906379203444790) (lf 125907571876035) (lf 125907571876035)) (node (lf 15638241481) (lf 16845668388) (lf 15638241481) (lf 15638241481))) (node (node (lf 11610988677) (lf 1116978478555529244) (lf 13153992772) (lf 11610988677)) (node (lf 95668988559498) (lf 7379562406379015110684) (lf 95668988559498) (lf 95668988559498)) (node (lf 981897982089117834) (lf 8486466149786613104704) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2056371) (lf 138004682096720) (lf 2056371) (lf 2056371))) (node (node (lf 47832447000599) (lf 1008911876090232843) (lf 47832447000599) (lf 47832447000599)) (node (lf 11879702701) (lf 7379562415175108132908) (lf 11879702701) (lf 11879702701)) (node (lf 14967038151) (lf 1008926170412744794) (lf 14967038151) (lf 14967038151)) (node (lf 3326217) (lf 84671790792716) (lf 3326217) (lf 3326217))) (node (node (lf 2214846487) (lf 6641530511643681980440) (lf 2214846487) (lf 2214846487)) (node (lf 12953559221) (lf 105565196386356) (lf 12953559221) (lf 12953559221)) (node (lf 140752589668512) (lf 1130500272888872972) (lf 140752589668512) (lf 140752589668512)) (node (lf 3506485) (lf 909818389160312852) (lf 3506485) (lf 3506485)))) (node (node (node (lf 11074117765) (lf 3252619) (lf 909815091028377632) (lf 11074117765)) (node (lf 1368103) (lf 126454038577176) (lf 1368103) (lf 1368103)) (node (lf 56629748359235) (lf 963875879145439290) (lf 56629748359235) (lf 56629748359235)) (node (lf 1941677) (lf 138004279902246) (lf 1941677) (lf 1941677))) (node (node (lf 1433739) (lf 11543085063) (lf 130856782774366) (lf 1433739)) (node (lf 130303739125901) (lf 981870487788011548) (lf 130303739125901) (lf 130303739125901)) (node (lf 6375989323) (lf 8855464081656258527296) (lf 6375989323) (lf 6375989323)) (node (lf 16577781943) (lf 909801896485748744) (lf 16577781943) (lf 16577781943))) (node (node (lf 13745439023113) (lf 13422362631) (lf 13745439023113) (lf 13745439023113)) (node (lf 3691421747) (lf 981879283881033772) (lf 3691421747) (lf 3691421747)) (node (lf 2040033) (lf 125359358771296) (lf 2040033) (lf 2040033)) (node (lf 3277077) (lf 7305658327697637818380) (lf 3277077) (lf 3277077))) (node (node (lf 35736342700049) (lf 8264916047727113371672) (lf 35736342700049) (lf 35736342700049)) (node (lf 106115691372719) (lf 123157382692916) (lf 106115691372719) (lf 106115691372719)) (node (lf 195719848542276) (lf 138001997414420) (lf 195719848542276) (lf 195719848542276)) (node (lf 3473729) (lf 6125012669280108625942) (lf 3473729) (lf 3473729)))) (node (node (node (lf 79791760533807327459983364) (lf 963853892201398296) (lf 104464745218086) (lf 79791760533807327459983364)) (node (lf 8486322024707295297670) (lf 94568469331996) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7896134315035445444742) (lf 1008926169741606970) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1080995317645164718) (lf 138000521101360) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 5436219409) (lf 100059450884103) (lf 5436219409) (lf 5436219409)) (node (lf 7449485359) (lf 126454307012636) (lf 7449485359) (lf 7449485359)) (node (lf 53331750363153) (lf 123158724870216) (lf 53331750363153) (lf 53331750363153)) (node (lf 2105533) (lf 93467615510536) (lf 2105533) (lf 2105533))) (node (node (lf 50031738740763) (lf 1035947770391609434) (lf 50031738740763) (lf 50031738740763)) (node (lf 169328347856932) (lf 126455380754476) (lf 169328347856932) (lf 169328347856932)) (node (lf 122610245001371) (lf 1117019159479009382) (lf 122610245001371) (lf 122610245001371)) (node (lf 3211553) (lf 7453376395475658784780) (lf 3211553) (lf 3211553))) (node (node (lf 864779649611399312) (lf 7084369463003828371480) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 141300197744801) (lf 100062672142390) (lf 141300197744801) (lf 141300197744801)) (node (lf 61029808136231) (lf 137998776270870) (lf 61029808136231) (lf 61029808136231)) (node (lf 3195211) (lf 104463671476246) (lf 3195211) (lf 3195211)))))) (node (node (node (node (node (lf 90117) (lf 3178833) (lf 122055857782806) (lf 90117)) (node (lf 1335331) (lf 8486322012608304431128) (lf 1335331) (lf 1335331)) (node (lf 1153027620231151776) (lf 7896071254737473241142) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 128108608643271) (lf 1130493676758532122) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 10268778629) (lf 1026904286984699928) (lf 122056931524646) (lf 10268778629)) (node (lf 15637815463) (lf 7896017197248293535772) (lf 15637815463) (lf 15637815463)) (node (lf 1646665) (lf 14630469690) (lf 1646665) (lf 1646665)) (node (lf 62129856716849) (lf 16845946950) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 11879456905) (lf 981884783653765174) (lf 11879456905) (lf 11879456905)) (node (lf 7449468967) (lf 136349911810076) (lf 7449468967) (lf 7449468967)) (node (lf 12396716473473078771728) (lf 1035937872572366920) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 17249018049) (lf 111059801817096) (lf 17249018049) (lf 17249018049))) (node (node (lf 85232590957988797898440714) (lf 14630469639) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 103366241173668) (lf 819754092120686644) (lf 103366241173668) (lf 103366241173668)) (node (lf 9224371956382669815962) (lf 16107044970) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3178789) (lf 747680004065902612) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1204357) (lf 3514795) (lf 91269800181786) (lf 1204357)) (node (lf 8338730055520019054755) (lf 864774698452910104) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15235342531) (lf 8486466144289054965814) (lf 15235342531) (lf 15235342531)) (node (lf 136904835916005) (lf 1130500274231050272) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 24740152582149) (lf 963856091224653852) (lf 122057602613296) (lf 24740152582149)) (node (lf 58827831877675) (lf 8855256896282189807644) (lf 58827831877675) (lf 58827831877675)) (node (lf 15638012041) (lf 16107044922) (lf 15638012041) (lf 15638012041)) (node (lf 974899) (lf 1130514570432561222) (lf 974899) (lf 974899))) (node (node (lf 29138736029715) (lf 7114014731) (lf 29138736029715) (lf 29138736029715)) (node (lf 62126769446959) (lf 8486322023603420708908) (lf 62126769446959) (lf 62126769446959)) (node (lf 1720516) (lf 1026938369899003990) (lf 1720516) (lf 1720516)) (node (lf 3350935) (lf 855760899175251980) (lf 3350935) (lf 3350935))) (node (node (lf 2214830093) (lf 15301959780) (lf 2214830093) (lf 2214830093)) (node (lf 135801968320663) (lf 1035926877187293236) (lf 135801968320663) (lf 135801968320663)) (node (lf 123160269373646) (lf 137997836746760) (lf 123160269373646) (lf 123160269373646)) (node (lf 3457325) (lf 127553683800084) (lf 3457325) (lf 3457325)))) (node (node (node (lf 2483101701) (lf 3285391) (lf 96767761055776) (lf 2483101701)) (node (lf 125906229436579) (lf 1008889886529028120) (lf 125906229436579) (lf 125906229436579)) (node (lf 15369576645) (lf 8855464076158700388406) (lf 15369576645) (lf 15369576645)) (node (lf 9150666052579048063176) (lf 1130525563267301412) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 647185) (lf 819749693805658123) (lf 122059079008326) (lf 647185)) (node (lf 26941055082509) (lf 8486367050803601473564) (lf 26941055082509) (lf 26941055082509)) (node (lf 15839346884) (lf 8412697187890150195264) (lf 15839346884) (lf 15839346884)) (node (lf 2023543) (lf 6272523563778688778248) (lf 2023543) (lf 2023543))) (node (node (lf 84023517546408279781031942) (lf 105560230330379) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12953460909) (lf 105564659515436) (lf 12953460909) (lf 12953460909)) (node (lf 16577650839) (lf 1035947768177016922) (lf 16577650839) (lf 16577650839)) (node (lf 3293453) (lf 8781343810401557757964) (lf 3293453) (lf 3293453))) (node (node (lf 6375596059) (lf 8264843990133075312664) (lf 6375596059) (lf 6375596059)) (node (lf 12684992669) (lf 109963242962996) (lf 12684992669) (lf 12684992669)) (node (lf 7181492323) (lf 137998105182220) (lf 7181492323) (lf 7181492323)) (node (lf 3359035) (lf 12751192084) (lf 3359035) (lf 3359035)))) (node (node (node (lf 73735) (lf 3473785) (lf 104464611000356) (lf 73735)) (node (lf 10847144907794593103878) (lf 6641602571436743295004) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 56630687948871) (lf 981894675969933370) (lf 56630687948871) (lf 56630687948871)) (node (lf 62129856897071) (lf 1130511270018580522) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 927837190414745734) (lf 864790088797028363) (lf 891817185193279550) (lf 927837190414745734)) (node (lf 130303739076749) (lf 1008892085552283676) (lf 130303739076749) (lf 130303739076749)) (node (lf 13893198023) (lf 1080969471202246720) (lf 13893198023) (lf 13893198023)) (node (lf 25233924214) (lf 84671522357256) (lf 25233924214) (lf 25233924214))) (node (node (lf 1261025489527685128) (lf 1008923970718318603) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 3691405347) (lf 1008900881645305900) (lf 3691405347) (lf 3691405347)) (node (lf 15101141145) (lf 136354475212896) (lf 15101141145) (lf 15101141145)) (node (lf 3293463) (lf 96766418878476) (lf 3293463) (lf 3293463))) (node (node (lf 87046201075363972919820304) (lf 94568200896536) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 12819284142) (lf 126455917625396) (lf 12819284142) (lf 12819284142)) (node (lf 128108474425541) (lf 1130488178931875862) (lf 128108474425541) (lf 128108474425541)) (node (lf 3227973) (lf 7453205264187376533526) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 155655) (lf 3293521) (lf 7453376400973216923670) (lf 155655)) (node (lf 6644080675) (lf 900803493190123544) (lf 6644080675) (lf 6644080675)) (node (lf 1597507) (lf 864791191127326774) (lf 1597507) (lf 1597507)) (node (lf 131407277777063) (lf 16845586458) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 13490069641) (lf 1116976279532273688) (lf 7453277332776530870314) (lf 13490069641)) (node (lf 15637717129) (lf 8486313007608072929308) (lf 15637717129) (lf 15637717129)) (node (lf 44535120437257) (lf 1035953265466703930) (lf 44535120437257) (lf 44535120437257)) (node (lf 132507192107241) (lf 2056424) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1812111379) (lf 1026920777309929483) (lf 1812111379) (lf 1812111379)) (node (lf 12819243183) (lf 7896017206044386557996) (lf 12819243183) (lf 12819243183)) (node (lf 5839151171) (lf 13422641224) (lf 5839151171) (lf 5839151171)) (node (lf 1157561459784024256) (lf 130851011411976) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 119857237680266) (lf 1117015862219309152) (lf 119857237680266) (lf 119857237680266)) (node (lf 12617949348) (lf 8043600170231632674868) (lf 12617949348) (lf 12617949348)) (node (lf 191321466421276) (lf 1130485978969063432) (lf 191321466421276) (lf 191321466421276)) (node (lf 3211559) (lf 891795194289242132) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1335431) (lf 3457381) (lf 7453277323980437848090) (lf 1335431)) (node (lf 55528894275619) (lf 900803495471939608) (lf 55528894275619) (lf 55528894275619)) (node (lf 55530236715075) (lf 8412697182392592056374) (lf 55530236715075) (lf 55530236715075)) (node (lf 132506789404873) (lf 137999447359520) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 9887652997286160605194) (lf 1026906486007955484) (lf 111063425695806) (lf 9887652997286160605194)) (node (lf 90068884478223274941366282) (lf 981870486714007580) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 58829979607107) (lf 8265042170506912530496) (lf 58829979607107) (lf 58829979607107)) (node (lf 1666396739890462770) (lf 1130534361642156102) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 83417800140907063963435012) (lf 475147) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 62126769446929) (lf 963864884029112364) (lf 62126769446929) (lf 62126769446929)) (node (lf 12618104422856248672326) (lf 126458199326806) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3547567) (lf 1071933684510261260) (lf 3547567) (lf 3547567))) (node (node (lf 103914654638221) (lf 136348770959466) (lf 103914654638221) (lf 103914654638221)) (node (lf 1107986125593821334) (lf 7896071253637961613364) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 6510338129) (lf 137998104690700) (lf 6510338129) (lf 6510338129)) (node (lf 3244337) (lf 10737680404) (lf 3244337) (lf 3244337)))) (node (node (node (lf 4630618117) (lf 3408241) (lf 111061412429856) (lf 4630618117)) (node (lf 12148056197) (lf 8486529178191163850776) (lf 12148056197) (lf 12148056197)) (node (lf 125907571875973) (lf 126456051843126) (lf 125907571875973) (lf 125907571875973)) (node (lf 1630363545428901930) (lf 16845684774) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 647199) (lf 963864887586111532) (lf 122059347443786) (lf 647199)) (node (lf 1351106279510409228) (lf 109961632350236) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 15839297676) (lf 8412724209487914467392) (lf 15839297676) (lf 15839297676)) (node (lf 7986798679) (lf 675614712372822024) (lf 7986798679) (lf 7986798679))) (node (node (lf 819738705199775878) (lf 1116998270033264704) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 132503030833297) (lf 109962706092076) (lf 132503030833297) (lf 132503030833297)) (node (lf 1761481) (lf 14630600794) (lf 1761481) (lf 1761481)) (node (lf 3244303) (lf 7010483400919983849484) (lf 3244303) (lf 3244303))) (node (node (lf 1318945) (lf 8855139800492854706200) (lf 1318945) (lf 1318945)) (node (lf 35738356244527) (lf 8855401024664405458996) (lf 35738356244527) (lf 35738356244527)) (node (lf 15369789635) (lf 137999446966292) (lf 15369789635) (lf 15369789635)) (node (lf 3211583) (lf 14898937876) (lf 3211583) (lf 3211583)))) (node (node (node (lf 1122439) (lf 3219847) (lf 122056797306916) (lf 1122439)) (node (lf 12282290339) (lf 7895981168451274506268) (lf 12282290339) (lf 12282290339)) (node (lf 98531217821735768226848774) (lf 1080973869248479290) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 13503521126143666798638) (lf 1130525563669954602) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 3288473613) (lf 981883680853491723) (lf 1071984267414585406) (lf 3288473613)) (node (lf 8707709976289488486540) (lf 8486529180390187106332) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 16040714439) (lf 8412679177889687191624) (lf 16040714439) (lf 16040714439)) (node (lf 17249018089) (lf 720650712538939400) (lf 17249018089) (lf 17249018089))) (node (node (lf 10268893321) (lf 1117010364392734806) (lf 10268893321) (lf 10268893321)) (node (lf 12148170915) (lf 8486529189186280128556) (lf 12148170915) (lf 12148170915)) (node (lf 6376087627) (lf 1080989262411546724) (lf 6376087627) (lf 6376087627)) (node (lf 3162395) (lf 111060070252556) (lf 3162395) (lf 3162395))) (node (node (lf 106113677893785) (lf 7896017195049270280216) (lf 106113677893785) (lf 106113677893785)) (node (lf 175926223028256) (lf 864791188308705334) (lf 175926223028256) (lf 175926223028256)) (node (lf 1062977070778040516) (lf 1130496975025029142) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3227975) (lf 90170020102166) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 286731) (lf 3178845) (lf 8191264178321450680342) (lf 286731)) (node (lf 11476967587) (lf 1026904284635545624) (lf 11476967587) (lf 11476967587)) (node (lf 5033746499) (lf 8412616117599299239990) (lf 5033746499) (lf 5033746499)) (node (lf 131407143297191) (lf 1130514567479771162) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 221195) (lf 774704900767711243) (lf 122057199960106) (lf 221195)) (node (lf 1044931881714614408) (lf 7084369465202851627036) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 13490512069) (lf 15301640250) (lf 13490512069) (lf 13490512069)) (node (lf 141303419314353) (lf 1130514569895690302) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 5570224147) (lf 12214919222) (lf 5570224147) (lf 5570224147)) (node (lf 16040452267) (lf 8855247897879028072492) (lf 16040452267) (lf 16040452267)) (node (lf 1728707) (lf 981902373625217110) (lf 1728707) (lf 1728707)) (node (lf 3219847) (lf 1044939576281907208) (lf 3219847) (lf 3219847))) (node (node (lf 18143888236565) (lf 15033524320) (lf 18143888236565) (lf 18143888236565)) (node (lf 11437512784544503578646) (lf 8855256909476329340980) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 105784551419033653416149022) (lf 1130494775062216712) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3162411) (lf 747682203089190932) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1597579) (lf 3408231) (lf 10335420442) (lf 1597579)) (node (lf 55528894275589) (lf 8412679151501408124952) (lf 55528894275589) (lf 55528894275589)) (node (lf 1459221259681832964) (lf 119858981978166) (lf 1459221259681832964) (lf 1459221259681832964)) (node (lf 136905372803301) (lf 1130494776941264932) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 11611021453) (lf 85769020735499) (lf 130854635290686) (lf 11611021453)) (node (lf 783720904639398026) (lf 85769020981276) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 99740291233317385788735498) (lf 8855337980866691924032) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2023603) (lf 1130534361910591562) (lf 2023603) (lf 2023603))) (node (node (lf 1237015) (lf 963875882433953856) (lf 1237015) (lf 1237015)) (node (lf 91882494649641645491191824) (lf 94565114003500) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 14967038163) (lf 136353804124246) (lf 14967038163) (lf 14967038163)) (node (lf 3227913) (lf 82472767504396) (lf 3227913) (lf 3227913))) (node (node (lf 103364630364300) (lf 16643981323) (lf 103364630364300) (lf 103364630364300)) (node (lf 1414164371814629418) (lf 8486367063997741006900) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 17248821471) (lf 1130493675819008012) (lf 17248821471) (lf 17248821471)) (node (lf 3391797) (lf 792723697592205332) (lf 3391797) (lf 3391797)))) (node (node (node (lf 9463472261) (lf 3359091) (lf 130852622024736) (lf 9463472261)) (node (lf 125906229502117) (lf 125354526933016) (lf 125906229502117) (lf 125906229502117)) (node (lf 15369543813) (lf 131953610063926) (lf 15369543813) (lf 15369543813)) (node (lf 16175177901) (lf 1130514568285077542) (lf 16175177901) (lf 16175177901))) (node (node (lf 1187975) (lf 1026915282369413164) (lf 1900624) (lf 1187975)) (node (lf 103915460059301) (lf 8855401011470265925660) (lf 103915460059301) (lf 103915460059301)) (node (lf 6376005711) (lf 123158187999296) (lf 6376005711) (lf 6376005711)) (node (lf 16712130775) (lf 792708304429285384) (lf 16712130775) (lf 16712130775))) (node (node (lf 963870385950048390) (lf 963880277192015879) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 132504104607889) (lf 8855401020266358947884) (lf 132504104607889) (lf 132504104607889)) (node (lf 15101255833) (lf 1026943867457142880) (lf 15101255833) (lf 15101255833)) (node (lf 3178773) (lf 6272640659568023879692) (lf 3178773) (lf 3178773))) (node (node (lf 35736342732825) (lf 6715389545532692463640) (lf 35736342732825) (lf 35736342732825)) (node (lf 34638576148511) (lf 119858847760436) (lf 34638576148511) (lf 34638576148511)) (node (lf 1035953273856082082) (lf 138000520839188) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3375425) (lf 127556100014100) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1122313) (lf 100064618266635) (lf 93469628776486) (lf 1122313)) (node (lf 15503646887) (lf 8486276978811053899804) (lf 15503646887) (lf 15503646887)) (node (lf 127008023060679) (lf 1026938369496236090) (lf 127008023060679) (lf 127008023060679)) (node (lf 132507192058031) (lf 1130507971886301232) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 5435957257) (lf 1116991672963498036) (lf 127556637032518) (lf 5435957257)) (node (lf 3288719403) (lf 125354795368476) (lf 3288719403) (lf 3288719403)) (node (lf 62127843434569) (lf 117661166649416) (lf 62127843434569) (lf 62127843434569)) (node (lf 2056429) (lf 91268592222216) (lf 2056429) (lf 2056429))) (node (node (lf 32437673631771) (lf 1026940568519524363) (lf 32437673631771) (lf 32437673631771)) (node (lf 819754100241744018) (lf 125355869110316) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 52232909840411) (lf 131956697071716) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326235) (lf 7453340366678639755276) (lf 3326235) (lf 3326235))) (node (node (lf 123708011454621) (lf 8855247886883911794712) (lf 123708011454621) (lf 123708011454621)) (node (lf 106115691421857) (lf 1008906378532044854) (lf 106115691421857) (lf 106115691421857)) (node (lf 1062977070777794724) (lf 1130511268676403222) (lf 1062977070777794724) (lf 1062977070777794724)) (node (lf 3457353) (lf 8191120063133374562326) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 548899) (lf 3277151) (lf 7010483408616565243930) (lf 548899)) (node (lf 12013854883) (lf 7379562404179991855128) (lf 12013854883) (lf 12013854883)) (node (lf 14161584323) (lf 109963377180726) (lf 14161584323) (lf 14161584323)) (node (lf 9076843046387410583718) (lf 1130534358689366042) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1269899) (lf 819740897712504843) (lf 1071984266072408106) (lf 1269899)) (node (lf 1400875) (lf 8264961085922410414108) (lf 1400875) (lf 1400875)) (node (lf 128106595147913) (lf 131948912394298) (lf 128106595147913) (lf 128106595147913)) (node (lf 1153054011731837104) (lf 1130534361105285182) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 12013756563) (lf 119856096297018) (lf 12013756563) (lf 12013756563)) (node (lf 8781505959783715651750) (lf 7379517379178834346028) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14430134419) (lf 8855446079352376918102) (lf 14430134419) (lf 14430134419)) (node (lf 3285391) (lf 693631310173995020) (lf 3285391) (lf 3285391))) (node (node (lf 1946378261) (lf 1080989264223535204) (lf 1946378261) (lf 1946378261)) (node (lf 100617327796375) (lf 963869282075623476) (lf 100617327796375) (lf 100617327796375)) (node (lf 123710025195727) (lf 1130507969201946632) (lf 123710025195727) (lf 123710025195727)) (node (lf 3309867) (lf 855768595756695572) (lf 3309867) (lf 3309867)))) (node (node (node (lf 7158066364012550996100) (lf 3441003) (lf 90170691190816) (lf 7158066364012550996100)) (node (lf 12148056227) (lf 8265123213309972791320) (lf 12148056227) (lf 12148056227)) (node (lf 1614019) (lf 8855446061760190873654) (lf 1614019) (lf 1614019)) (node (lf 136905372803273) (lf 1130507971080994852) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 11611119757) (lf 1116978478823964700) (lf 15570862148) (lf 11611119757)) (node (lf 1417261) (lf 7896071240443822080028) (lf 1417261) (lf 1417261)) (node (lf 15906463941) (lf 963875880487796800) (lf 15906463941) (lf 15906463941)) (node (lf 1859795) (lf 138004280361054) (lf 1859795) (lf 1859795))) (node (node (lf 47832447049751) (lf 1026926274868150283) (lf 47832447049751) (lf 47832447049751)) (node (lf 132503030849709) (lf 8265006130714777223212) (lf 132503030849709) (lf 132503030849709)) (node (lf 16577716439) (lf 9150593986731289870426) (lf 16577716439) (lf 16577716439)) (node (lf 3178765) (lf 7010456379322219577356) (lf 3178765) (lf 3178765))) (node (node (lf 4228128799) (lf 6715317487938654404632) (lf 4228128799) (lf 4228128799)) (node (lf 12953559213) (lf 7896107282434980642868) (lf 12953559213) (lf 12953559213)) (node (lf 1859683) (lf 16845471756) (lf 1859683) (lf 1859683)) (node (lf 3522869) (lf 1071947978161569812) (lf 3522869) (lf 3522869)))) (node (node (node (lf 13221601413) (lf 3375481) (lf 8191264183819008819232) (lf 13221601413)) (node (lf 30239724199971) (lf 1116976278525526040) (lf 30239724199971) (lf 30239724199971)) (node (lf 56630151028807) (lf 1035933474257109050) (lf 56630151028807) (lf 56630151028807)) (node (lf 1957999) (lf 1130534359494672422) (lf 1957999) (lf 1957999))) (node (node (lf 1695883) (lf 11543863340) (lf 15973810286) (lf 1695883)) (node (lf 97318390243469) (lf 9150566931048665137180) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449731147) (lf 9150611986836148224064) (lf 7449731147) (lf 7449731147)) (node (lf 16577650871) (lf 74772159561736) (lf 16577650871) (lf 16577650871))) (node (node (lf 18143619768329) (lf 13422878792) (lf 18143619768329) (lf 18143619768329)) (node (lf 3959857203) (lf 8855419034664868462636) (lf 3959857203) (lf 3959857203)) (node (lf 1843353) (lf 126458870415456) (lf 1843353) (lf 1843353)) (node (lf 3162391) (lf 7453232280287582666764) (lf 3162391) (lf 3162391))) (node (node (lf 53330676293657) (lf 8412490000317058220056) (lf 53330676293657) (lf 53330676293657)) (node (lf 105565935550638) (lf 8486529193584326639668) (lf 105565935550638) (lf 105565935550638)) (node (lf 195719848542244) (lf 138002265882644) (lf 195719848542244) (lf 195719848542244)) (node (lf 3522881) (lf 6272586621870053474326) (lf 3522881) (lf 3522881)))) (node (node (node (lf 9740205138888510980100) (lf 963853892469833752) (lf 107763280150566) (lf 9740205138888510980100)) (node (lf 11879637157) (lf 6715425576528734748700) (lf 11879637157) (lf 11879637157)) (node (lf 8486430125394151096454) (lf 1026940568519524410) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131957436039342) (lf 1130525564072607792) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 9731940489) (lf 100064886734902) (lf 9731940489) (lf 9731940489)) (node (lf 3154468903) (lf 1080949679992946716) (lf 3154468903) (lf 3154468903)) (node (lf 62127843385361) (lf 1026930673317609544) (lf 62127843385361) (lf 62127843385361)) (node (lf 1941693) (lf 96766150443016) (lf 1941693) (lf 1941693))) (node (node (lf 50031738707987) (lf 119853881704455) (lf 50031738707987) (lf 50031738707987)) (node (lf 169328347856916) (lf 1116987273641803820) (lf 169328347856916) (lf 169328347856916)) (node (lf 1126021967331868874) (lf 15435907174) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3244321) (lf 891789697402585100) (lf 3244321) (lf 3244321))) (node (node (lf 1008894837687255184) (lf 7379517368183718068248) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 106115557105825) (lf 1080963973643714614) (lf 106115557105825) (lf 106115557105825)) (node (lf 13208400242012121219142) (lf 1130525562327777302) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3244363) (lf 107762206408726) (lf 3244363) (lf 3244363)))))) (node (node (node (node (node (lf 155653) (lf 3211601) (lf 15570485270) (lf 155653)) (node (lf 2617548835) (lf 819738702179123224) (lf 2617548835) (lf 2617548835)) (node (lf 9445602264933595480224) (lf 8265006136212335362102) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 128108608643239) (lf 1130494776270176282) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 13490004101) (lf 1026904287253135384) (lf 15570616358) (lf 13490004101)) (node (lf 15637733513) (lf 8043591149838238384156) (lf 15637733513) (lf 15637733513)) (node (lf 44535120453701) (lf 1026943867054456890) (lf 44535120453701) (lf 44535120453701)) (node (lf 202317723713616) (lf 16845979722) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 11879587985) (lf 1008906378532012039) (lf 11879587985) (lf 11879587985)) (node (lf 7449600047) (lf 6715425585324827770924) (lf 7449600047) (lf 7449600047)) (node (lf 101553901350691461298454544) (lf 8855473093253559795784) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 17248952545) (lf 9127460872) (lf 17248952545) (lf 17248952545))) (node (node (lf 85232590957989897410068490) (lf 14630838362) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12617949362) (lf 7084369478396991160372) (lf 12617949362) (lf 12617949362)) (node (lf 794715) (lf 16643981418) (lf 794715) (lf 794715)) (node (lf 3195173) (lf 765694402843820052) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1335429) (lf 3375461) (lf 7453232287984164061210) (lf 1335429)) (node (lf 1351717) (lf 8855301930079440338968) (lf 1351717) (lf 1351717)) (node (lf 14161633475) (lf 963870382929657910) (lf 14161633475) (lf 14161633475)) (node (lf 128108608659657) (lf 16845635616) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 80999653353768227677749252) (lf 963856091493089308) (lf 15570698288) (lf 80999653353768227677749252)) (node (lf 58827831894059) (lf 100066027552796) (lf 58827831894059) (lf 58827831894059)) (node (lf 1044945627757707400) (lf 16643981370) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 811091) (lf 138001997496390) (lf 811091) (lf 811091))) (node (node (lf 29139004465171) (lf 9329000506) (lf 29139004465171) (lf 29139004465171)) (node (lf 35737416605713) (lf 819749697295401004) (lf 35737416605713) (lf 35737416605713)) (node (lf 1761367) (lf 8855464093750886432854) (lf 1761367) (lf 1761367)) (node (lf 3449251) (lf 891789696731086860) (lf 3449251) (lf 3449251))) (node (node (lf 10477894764999764770828) (lf 126450951569415) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 855784546461073558) (lf 1080962874132086836) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 123160269340878) (lf 1130525561388253192) (lf 123160269340878) (lf 123160269340878)) (node (lf 3522861) (lf 1071941381091704852) (lf 3522861) (lf 3522861)))) (node (node (node (lf 4630585349) (lf 3309935) (lf 104464342564896) (lf 4630585349)) (node (lf 12148121765) (lf 8855446045267516456984) (lf 12148121765) (lf 12148121765)) (node (lf 13490495621) (lf 125356540198966) (lf 13490495621) (lf 13490495621)) (node (lf 61030076604459) (lf 1130534359360454692) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 385035) (lf 819749699509993516) (lf 15570878534) (lf 385035)) (node (lf 1351106279510458404) (lf 864776897476165660) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 13557596300) (lf 981890278997311552) (lf 13557596300) (lf 13557596300)) (node (lf 8121147495) (lf 6493884492663606050824) (lf 8121147495) (lf 8121147495))) (node (node (lf 100615582834835) (lf 105562445267008) (lf 100615582834835) (lf 100615582834835)) (node (lf 11879686289) (lf 7896107278036934131756) (lf 11879686289) (lf 11879686289)) (node (lf 122609976533143) (lf 8855473103149164445786) (lf 122609976533143) (lf 122609976533143)) (node (lf 3326221) (lf 6272613637970259607564) (lf 3326221) (lf 3326221))) (node (node (lf 4228112407) (lf 8412417942723020161048) (lf 4228112407) (lf 4228112407)) (node (lf 864795044384964764) (lf 8265105214304626065460) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 6913024067) (lf 1130525561656688652) (lf 6913024067) (lf 6913024067)) (node (lf 3391803) (lf 13288128532) (lf 3391803) (lf 3391803)))) (node (node (node (lf 188423) (lf 3506553) (lf 108862657576996) (lf 188423)) (node (lf 10847144912192639614982) (lf 6715389547731715719196) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 98530627489893313900199942) (lf 1008916274136809530) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 61030076833871) (lf 1130512369530224682) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1187857) (lf 900818890849321012) (lf 1044943977952362558) (lf 1187857)) (node (lf 6936768500368374268044) (lf 8855446047466539712540) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14966972619) (lf 1116998268758081600) (lf 14966972619) (lf 14966972619)) (node (lf 25233924214) (lf 7453178234893030866952) (lf 25233924214) (lf 25233924214))) (node (node (lf 1261025489527668744) (lf 1008923973604081750) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 3691405331) (lf 8855446056262632734764) (lf 3691405331) (lf 3691405331)) (node (lf 1117015867253129368) (lf 1035953265735155812) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 3326231) (lf 7305703363693911605260) (lf 3326231) (lf 3326231))) (node (node (lf 87046201075363972919787536) (lf 6715425574329711493144) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1581121) (lf 12080463924) (lf 1581121) (lf 1581121)) (node (lf 125909316706469) (lf 1130491477466808342) (lf 125909316706469) (lf 125909316706469)) (node (lf 3342661) (lf 1044923084546768918) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 286727) (lf 3342673) (lf 891795194960723990) (lf 286727)) (node (lf 2886000675) (lf 963853888912834584) (lf 2886000675) (lf 2886000675)) (node (lf 4765294659) (lf 8855301946572114755638) (lf 4765294659) (lf 4765294659)) (node (lf 135805324288199) (lf 1130507970409906202) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 13490135177) (lf 1116976279800709144) (lf 108863060230186) (lf 13490135177)) (node (lf 15637815433) (lf 8855247889082935050268) (lf 15637815433) (lf 15637815433)) (node (lf 1477224663142154308) (lf 125351439925306) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 132507192074417) (lf 16846274670) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 3422724115) (lf 100064887128118) (lf 3422724115) (lf 3422724115)) (node (lf 16040468655) (lf 8264952087519248678956) (lf 16040468655) (lf 16040468655)) (node (lf 5839151123) (lf 131954818023496) (lf 5839151123) (lf 5839151123)) (node (lf 3162371) (lf 7231979435594699227144) (lf 3162371) (lf 3162371))) (node (node (lf 981870491076804746) (lf 15033171975) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 1499191) (lf 8264961099116549947444) (lf 1499191) (lf 1499191)) (node (lf 1826911) (lf 1130488177992351752) (lf 1826911) (lf 1826911)) (node (lf 3227943) (lf 82468740972564) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1597575) (lf 3506533) (lf 104463939911706) (lf 1597575)) (node (lf 29140078338053) (lf 8855337958876459368472) (lf 29140078338053) (lf 29140078338053)) (node (lf 55530236715013) (lf 8486484158687564480566) (lf 55530236715013) (lf 55530236715013)) (node (lf 16175145191) (lf 1130525562998865952) (lf 16175145191) (lf 16175145191))) (node (node (lf 9887652997285959254020) (lf 1026906483658555403) (lf 12751339582) (lf 9887652997285959254020)) (node (lf 90068884532267570048622602) (lf 1008892084880883740) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 12175256455500754599946) (lf 8412616123096857378880) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 2056439) (lf 138002265931850) (lf 2056439) (lf 2056439))) (node (node (lf 10182728842672787832836) (lf 1138746) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 11215908654132681342992) (lf 981879282807029804) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 12618104422856248672278) (lf 1117010363385987158) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3383707) (lf 6051207673089068548108) (lf 3383707) (lf 3383707))) (node (node (lf 87971467575436) (lf 868363) (lf 87971467575436) (lf 87971467575436)) (node (lf 1107989974220062870) (lf 8043645206227906461748) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 53332689952801) (lf 1130485979237498892) (lf 53332689952801) (lf 53332689952801)) (node (lf 3309873) (lf 855771894291628052) (lf 3309873) (lf 3309873)))) (node (node (node (lf 2483200005) (lf 3457393) (lf 10738073632) (lf 2483200005)) (node (lf 15369412773) (lf 1026904285038542872) (lf 15369412773) (lf 15369412773)) (node (lf 1876165) (lf 1080963973644107830) (lf 1876165) (lf 1876165)) (node (lf 1630361895557480490) (lf 1130507971215212582) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 647215) (lf 981879286095626284) (lf 15570911306) (lf 647215)) (node (lf 97318390292645) (lf 8412679153700431380508) (lf 97318390292645) (lf 97318390292645)) (node (lf 1695823) (lf 8486511185782886891584) (lf 1695823) (lf 1695823)) (node (lf 7986798647) (lf 693629111150739464) (lf 7986798647) (lf 7986798647))) (node (node (lf 963853893275631750) (lf 12885426183) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12953460881) (lf 8265105209906579554348) (lf 12953460881) (lf 12953460881)) (node (lf 2040023) (lf 131956025983066) (lf 2040023) (lf 2040023)) (node (lf 3260687) (lf 7305631306099873546252) (lf 3260687) (lf 3260687))) (node (node (lf 35736342749209) (lf 9150287705672744402968) (lf 35736342749209) (lf 35736342749209)) (node (lf 35738356244511) (lf 117659824472116) (lf 35738356244511) (lf 35738356244511)) (node (lf 15369789603) (lf 137999715434516) (lf 15369789603) (lf 15369789603)) (node (lf 3244351) (lf 1900564) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1237127) (lf 3416479) (lf 15570599972) (lf 1237127)) (node (lf 15503515811) (lf 8043555121041219354652) (lf 15503515811) (lf 15503515811)) (node (lf 98531217821735768159698950) (lf 13422362682) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13503521126143398363182) (lf 138004279935018) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 5435957261) (lf 981883684142137396) (lf 1044943978355015748) (lf 5435957261)) (node (lf 8707709974640019669132) (lf 1026906484061798428) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16040845519) (lf 8486466154184659615816) (lf 16040845519) (lf 16040845519)) (node (lf 140754200477928) (lf 6272631650169745866760) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 10805780617) (lf 1117010364661170262) (lf 10805780617) (lf 10805780617)) (node (lf 12148170899) (lf 1026915280154820652) (lf 12148170899) (lf 12148170899)) (node (lf 6376087579) (lf 1117018059967381604) (lf 6376087579) (lf 6376087579)) (node (lf 3195163) (lf 9395896332) (lf 3195163) (lf 3195163))) (node (node (lf 123705863938201) (lf 8264952076524132401176) (lf 123705863938201) (lf 123705863938201)) (node (lf 1441187619047604256) (lf 900819985864540214) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1062977070778040484) (lf 1130500273559961622) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3260743) (lf 91269531746326) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 548875) (lf 3162463) (lf 6272613645666841002010) (lf 548875)) (node (lf 12013838499) (lf 1035911484024504344) (lf 12013838499) (lf 12013838499)) (node (lf 6644359235) (lf 8486403093894271664182) (lf 6644359235) (lf 6644359235)) (node (lf 9076870068535266394310) (lf 137999044706330) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 352267) (lf 774704907143184412) (lf 15570649130) (lf 352267)) (node (lf 127554490237064) (lf 7379517370382741323804) (lf 127554490237064) (lf 127554490237064)) (node (lf 128106595147973) (lf 126450951569466) (lf 128106595147973) (lf 128106595147973)) (node (lf 1153054011731837160) (lf 138001460625470) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 10403111059) (lf 12214951990) (lf 10403111059) (lf 10403111059)) (node (lf 12819226791) (lf 98967589650476) (lf 12819226791) (lf 12819226791)) (node (lf 1728659) (lf 119861129461846) (lf 1728659) (lf 1728659)) (node (lf 3227907) (lf 1044942874816839688) (lf 3227907) (lf 3227907))) (node (node (lf 18143888236557) (lf 125351439925259) (lf 18143888236557) (lf 18143888236557)) (node (lf 11437512780695877238806) (lf 100067638165556) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 12913153249393756454942) (lf 1130496974085505032) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3195179) (lf 765696601867108372) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1335443) (lf 3457383) (lf 122056126218266) (lf 1335443)) (node (lf 10773132750418740527108) (lf 8486466127796380549144) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 13490495683) (lf 8412724203990356328502) (lf 13490495683) (lf 13490495683)) (node (lf 16175145189) (lf 1130496975964553252) (lf 16175145189) (lf 16175145189))) (node (node (lf 95118293049477) (lf 85771235967004) (lf 108864805060676) (lf 95118293049477)) (node (lf 95669055742090) (lf 1080949679992553500) (lf 95669055742090) (lf 95669055742090)) (node (lf 14698537163) (lf 109964048269376) (lf 14698537163) (lf 14698537163)) (node (lf 2056419) (lf 138003608223824) (lf 2056419) (lf 2056419))) (node (node (lf 47830433718291) (lf 963875879145439243) (lf 47830433718291) (lf 47830433718291)) (node (lf 11216124835161333678096) (lf 1080958476085575724) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 14430134471) (lf 8412724223781565628506) (lf 14430134471) (lf 14430134471)) (node (lf 3260681) (lf 6272586616372495335436) (lf 3260681) (lf 3260681))) (node (node (lf 103364831715468) (lf 16644137080) (lf 103364831715468) (lf 103364831715468)) (node (lf 1414164371814629402) (lf 8855301945472603127860) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15101321377) (lf 1130494775330652172) (lf 15101321377) (lf 15101321377)) (node (lf 3424565) (lf 11006148628) (lf 3424565) (lf 3424565)))) (node (node (node (lf 11074084997) (lf 3391859) (lf 1044939577892519968) (lf 11074084997)) (node (lf 125906229436549) (lf 1035911484293300248) (lf 125906229436549) (lf 125906229436549)) (node (lf 1630279) (lf 136351656640566) (lf 1630279) (lf 1630279)) (node (lf 1941733) (lf 137999850012710) (lf 1941733) (lf 1941733))) (node (node (lf 1433745) (lf 94565113888779) (lf 15972810832) (lf 1433745)) (node (lf 95119232770189) (lf 117658213859356) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449747535) (lf 8486529200181396406336) (lf 7449747535) (lf 7449747535)) (node (lf 16712130743) (lf 9126969352) (lf 16712130743) (lf 16712130743))) (node (node (lf 1253401) (lf 981894679258415176) (lf 1253401) (lf 1253401)) (node (lf 8855301943827497320592) (lf 117659287601196) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 16711868569) (lf 8855464099248444571744) (lf 16711868569) (lf 16711868569)) (node (lf 3195157) (lf 6494001588452941152268) (lf 3195157) (lf 3195157))) (node (node (lf 53328528777241) (lf 774702702684110872) (lf 53328528777241) (lf 53328528777241)) (node (lf 96111964126363120197550110) (lf 8412724202890844700724) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1876069) (lf 2056212) (lf 1876069) (lf 1876069)) (node (lf 3408193) (lf 909835981346619412) (lf 3408193) (lf 3408193)))) (node (node (node (lf 40133852209157) (lf 117656804573195) (lf 96768163708966) (lf 40133852209157)) (node (lf 127005875298467) (lf 774704904928591900) (lf 127005875298467) (lf 127005875298467)) (node (lf 127008023044291) (lf 117654858416186) (lf 127008023044291) (lf 127008023044291)) (node (lf 131957436235982) (lf 1130512369932877872) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 3288604689) (lf 12080021511) (lf 1071984267951456326) (lf 3288604689)) (node (lf 3288719399) (lf 1035913683316555804) (lf 3288719399) (lf 3288719399)) (node (lf 62128917192783) (lf 119860189937736) (lf 62128917192783) (lf 62128917192783)) (node (lf 2056381) (lf 7010510420318724866056) (lf 2056381) (lf 2056381))) (node (node (lf 50029725442067) (lf 1026940571136852058) (lf 50029725442067) (lf 50029725442067)) (node (lf 1482805) (lf 1035922479409578028) (lf 1482805) (lf 1482805)) (node (lf 122610245066955) (lf 136354743648356) (lf 122610245066955) (lf 122610245066955)) (node (lf 3391773) (lf 1044939576550342668) (lf 3391773) (lf 3391773))) (node (node (lf 123708011454617) (lf 98966247473176) (lf 123708011454617) (lf 123708011454617)) (node (lf 106115691323553) (lf 1026920777309962294) (lf 106115691323553) (lf 106115691323553)) (node (lf 1892455) (lf 1130512368188047382) (lf 1892455) (lf 1892455)) (node (lf 3490121) (lf 96767089967126) (lf 3490121) (lf 3490121))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3318163) (lf 7305631313796454940698) (lf 77978150488493595035746308)) (node (lf 15235080355) (lf 7896071238244798824472) (lf 15235080355) (lf 15235080355)) (node (lf 15235326147) (lf 8043744286519220420662) (lf 15235326147) (lf 15235326147)) (node (lf 9076870068535266164902) (lf 1130493677161185312) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1400971) (lf 819740903416971292) (lf 108863462883376) (lf 1400971)) (node (lf 32438747504683) (lf 8412535038512355262492) (lf 32438747504683) (lf 32438747504683)) (node (lf 15638012101) (lf 136347495776314) (lf 15638012101) (lf 15638012101)) (node (lf 1153054011731804336) (lf 1130512371275055172) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 14161240211) (lf 123154631229498) (lf 14161240211) (lf 14161240211)) (node (lf 1450033) (lf 7896026213243641315372) (lf 1450033) (lf 1450033)) (node (lf 14698569923) (lf 9150593984532266614870) (lf 14698569923) (lf 14698569923)) (node (lf 3293443) (lf 765688905285664780) (lf 3293443) (lf 3293443))) (node (node (lf 1946378253) (lf 1117018061242564708) (lf 1946378253) (lf 1946378253)) (node (lf 105015642742935) (lf 981883680853540916) (lf 105015642742935) (lf 105015642742935)) (node (lf 122610245099727) (lf 1130511267736879112) (lf 122610245099727) (lf 122610245099727)) (node (lf 3375405) (lf 891797393312530452) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1089541) (lf 3457387) (lf 91270202834976) (lf 1089541)) (node (lf 15369281699) (lf 119856968712216) (lf 15369281699) (lf 15369281699)) (node (lf 15369543875) (lf 123157516910646) (lf 15369543875) (lf 15369543875)) (node (lf 16712081641) (lf 1130512369127571492) (lf 16712081641) (lf 16712081641))) (node (node (lf 6346382602072256233604) (lf 10470121500) (lf 130855037943876) (lf 6346382602072256233604)) (node (lf 26941055131685) (lf 8043645193033766928412) (lf 26941055131685) (lf 26941055131685)) (node (lf 13624713357) (lf 8855401031261475225664) (lf 13624713357) (lf 13624713357)) (node (lf 1859763) (lf 1130534363252768862) (lf 1859763) (lf 1859763))) (node (node (lf 84022336846697872777953286) (lf 1026926277485690944) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12953460911) (lf 8486367059599694495788) (lf 12953460911) (lf 12953460911)) (node (lf 14967038103) (lf 123159932829786) (lf 14967038103) (lf 14967038103)) (node (lf 3195149) (lf 7305604284502109274124) (lf 3195149) (lf 3195149))) (node (node (lf 6375612447) (lf 702645108646051864) (lf 6375612447) (lf 6375612447)) (node (lf 12953559197) (lf 8412616116499787612212) (lf 12953559197) (lf 12953559197)) (node (lf 6913040483) (lf 1130507969470382092) (lf 6913040483) (lf 6913040483)) (node (lf 3359031) (lf 792726996127137812) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13221798021) (lf 3408249) (lf 8781559994178788212768) (lf 13221798021)) (node (lf 56628540137507) (lf 10201415704) (lf 56628540137507) (lf 56628540137507)) (node (lf 56630687899719) (lf 105560230330426) (lf 56630687899719) (lf 56630687899719)) (node (lf 62129856929895) (lf 1130500274902138922) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1433735) (lf 819754091852234759) (lf 7305793463174249873470) (lf 1433735)) (node (lf 103915728511117) (lf 119857237147676) (lf 103915728511117) (lf 103915728511117)) (node (lf 6375989319) (lf 125357211287616) (lf 6375989319) (lf 6375989319)) (node (lf 1117028512710705334) (lf 127552475791368) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 18143619751945) (lf 13422362635) (lf 18143619751945) (lf 18143619751945)) (node (lf 3557187619) (lf 119858310889516) (lf 3557187619) (lf 3557187619)) (node (lf 2040009) (lf 1117015860944126048) (lf 2040009) (lf 2040009)) (node (lf 3211543) (lf 747674509326467084) (lf 3211543) (lf 3211543))) (node (node (lf 87045020344130017658339344) (lf 8486276976612030644248) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 12886466742) (lf 8855464075059188760628) (lf 12886466742) (lf 12886466742)) (node (lf 1603336999258325028) (lf 16844980244) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3547567) (lf 6493947550754970746902) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9740205143286557491204) (lf 981868290979348504) (lf 108862791794726) (lf 9740205143286557491204)) (node (lf 11208532105) (lf 810733698726395932) (lf 11208532105) (lf 11208532105)) (node (lf 8486466154191170060422) (lf 1035947767908483130) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1080995317645164718) (lf 138004279984176) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 10805715085) (lf 864791188308672523) (lf 10805715085) (lf 10805715085)) (node (lf 4228243499) (lf 1116978477548781596) (lf 4228243499) (lf 4228243499)) (node (lf 62128917192721) (lf 8855464086054305038408) (lf 62128917192721) (lf 62128917192721)) (node (lf 140754267504828) (lf 104462731952136) (lf 140754267504828) (lf 140754267504828))) (node (node (lf 85231410240267290920763402) (lf 119853881704459) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1387137825643986964) (lf 11543593004) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1126021967331868826) (lf 131956831289446) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3277089) (lf 8781541968785162420236) (lf 3277089) (lf 3277089))) (node (node (lf 1008911880453062808) (lf 7896026202248525037592) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 141300197630113) (lf 1116992771199549494) (lf 141300197630113) (lf 141300197630113)) (node (lf 13208400242012121219110) (lf 138004279771158) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3260747) (lf 108861718052886) (lf 3260747) (lf 3260747)))))) (node (node (node (node (node (lf 286725) (lf 3244369) (lf 130851950936086) (lf 286725)) (node (lf 2885984291) (lf 8855256894083166552088) (lf 2885984291) (lf 2885984291)) (node (lf 1153027620231053472) (lf 8412580088802280210486) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 135805726957799) (lf 1130496975293464602) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 10268844169) (lf 83571944275992) (lf 130853024677926) (lf 10268844169)) (node (lf 11879620745) (lf 8264952078723155656732) (lf 11879620745) (lf 11879620745)) (node (lf 40136939708425) (lf 123152416636986) (lf 40136939708425) (lf 40136939708425)) (node (lf 202317723713584) (lf 2056272) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 1204243) (lf 1008906381149601846) (lf 1204243) (lf 1204243)) (node (lf 11879702699) (lf 810742494819418156) (lf 11879702699) (lf 11879702699)) (node (lf 1728595) (lf 126457259802696) (lf 1728595) (lf 1728595)) (node (lf 17248952513) (lf 122054918258696) (lf 17248952513) (lf 17248952513))) (node (node (lf 120407060603027) (lf 14630871130) (lf 120407060603027) (lf 120407060603027)) (node (lf 12148162724) (lf 7379517383576880857140) (lf 12148162724) (lf 12148162724)) (node (lf 745501) (lf 136355548954736) (lf 745501) (lf 745501)) (node (lf 3227941) (lf 792716001010696212) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1597573) (lf 3391845) (lf 93468823470106) (lf 1597573)) (node (lf 29140078338083) (lf 105563317338136) (lf 29140078338083) (lf 29140078338083)) (node (lf 15235375299) (lf 8855401025763917086774) (lf 15235375299) (lf 15235375299)) (node (lf 15638257893) (lf 1130507970812559392) (lf 15638257893) (lf 15638257893))) (node (node (lf 9887580933094851559428) (lf 981870490002604060) (lf 7453340386469849055280) (lf 9887580933094851559428)) (node (lf 58827831861283) (lf 900805692213379100) (lf 58827831861283) (lf 58827831861283)) (node (lf 1663051) (lf 7896107289032050409536) (lf 1663051) (lf 1663051)) (node (lf 811059) (lf 1130525565549002822) (lf 811059) (lf 811059))) (node (node (lf 29139004497941) (lf 131948912001035) (lf 29139004497941) (lf 29139004497941)) (node (lf 62126769446957) (lf 8855256905078282829868) (lf 62126769446957) (lf 62126769446957)) (node (lf 65427317907527) (lf 125358687682646) (lf 65427317907527) (lf 65427317907527)) (node (lf 3482023) (lf 909804095509004300) (lf 3482023) (lf 3482023))) (node (node (lf 88521223397517) (lf 15435874315) (lf 88521223397517) (lf 88521223397517)) (node (lf 1107989974220161190) (lf 12080070708) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 122610177982670) (lf 138004279656456) (lf 122610177982670) (lf 122610177982670)) (node (lf 3178801) (lf 765699900402040852) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1409392645) (lf 3342703) (lf 107762877497376) (lf 1409392645)) (node (lf 11611185285) (lf 9150593950447406153752) (lf 11611185285) (lf 11611185285)) (node (lf 15369576645) (lf 1035927976967716918) (lf 15369576645) (lf 15369576645)) (node (lf 1630363545429098570) (lf 1130496976098770982) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 253959) (lf 94567328596012) (lf 130855172161606) (lf 253959)) (node (lf 1351106279510458380) (lf 8855301932278463594524) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 15839346828) (lf 8855419045659984740416) (lf 15839346828) (lf 15839346828)) (node (lf 8121147479) (lf 76974940848136) (lf 8121147479) (lf 8121147479))) (node (node (lf 118209782161559) (lf 1080969471201902599) (lf 118209782161559) (lf 118209782161559)) (node (lf 16174686381) (lf 8412616112101741101100) (lf 16174686381) (lf 16174686381)) (node (lf 9076798001593970114710) (lf 126458467762266) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3162383) (lf 6493974566855176880140) (lf 3162383) (lf 3162383))) (node (node (lf 6375596055) (lf 8486204919017992585240) (lf 6375596055) (lf 6375596055)) (node (lf 1564735) (lf 8412679166894570913844) (lf 1564735) (lf 1564735)) (node (lf 7181459523) (lf 1130534357749841932) (lf 7181459523) (lf 7181459523)) (node (lf 3440955) (lf 13556596756) (lf 3440955) (lf 3440955)))) (node (node (node (lf 319495) (lf 3539321) (lf 111061680865316) (lf 319495)) (node (lf 10847144912193109417990) (lf 7084324429206577840156) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 98531217785703672605851654) (lf 1026930672914726970) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 61030076833839) (lf 1130514568553513002) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1140957193) (lf 963869282075574279) (lf 1044946176975650878) (lf 1140957193)) (node (lf 8707709976289488486564) (lf 9150593952646429409308) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 16040714443) (lf 12885770304) (lf 16040714443) (lf 16040714443)) (node (lf 3080313) (lf 87970057289736) (lf 3080313) (lf 3080313))) (node (node (lf 88520954929289) (lf 1026938369496236043) (lf 88520954929289) (lf 88520954929289)) (node (lf 3959840787) (lf 9150593961442522431532) (lf 3959840787) (lf 3959840787)) (node (lf 1794139) (lf 8855473108646722584676) (lf 1794139) (lf 1794139)) (node (lf 3408153) (lf 8781442889593360089100) (lf 3408153) (lf 3408153))) (node (node (lf 87046201075363972785569808) (lf 810731499703140376) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 35738356162593) (lf 131953475846196) (lf 35738356162593) (lf 35738356162593)) (node (lf 130307766132933) (lf 1130493676490096662) (lf 130307766132933) (lf 130307766132933)) (node (lf 3162439) (lf 6272631657866327261206) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 548871) (lf 3359063) (lf 8191246163922941165590) (lf 548871)) (node (lf 3422871587) (lf 981868287690752024) (lf 3422871587) (lf 3422871587)) (node (lf 5033730115) (lf 105565330604086) (lf 5033730115) (lf 5033730115)) (node (lf 128108608413863) (lf 1130511268944838682) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 7379382255801213173892) (lf 10201653272) (lf 111062083518506) (lf 7379382255801213173892)) (node (lf 96768164659336) (lf 98966515908636) (lf 96768164659336) (lf 96768164659336)) (node (lf 1477220814650114056) (lf 1080989262411497530) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 141303419363505) (lf 1130511271360757822) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 5570207763) (lf 1080963975187660854) (lf 5570207763) (lf 5570207763)) (node (lf 11745452199) (lf 8412526040109193527340) (lf 11745452199) (lf 11745452199)) (node (lf 1761491) (lf 136352864600136) (lf 1761491) (lf 1761491)) (node (lf 3187075) (lf 7305766411889671651336) (lf 3187075) (lf 3187075))) (node (node (lf 119857170497674) (lf 15033491552) (lf 119857170497674) (lf 119857170497674)) (node (lf 34638307581975) (lf 8412535051706494795828) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332690034775) (lf 1130491476527284232) (lf 53332690034775) (lf 53332690034775)) (node (lf 3260711) (lf 1071939182068416532) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1204363) (lf 3539301) (lf 108861986488346) (lf 1204363)) (node (lf 55528894341157) (lf 109961363914776) (lf 55528894341157) (lf 55528894341157)) (node (lf 1459205866317692932) (lf 981884781439172662) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 16712016103) (lf 138004279853088) (lf 16712016103) (lf 16712016103))) (node (node (lf 9731940485) (lf 1026906486276390940) (lf 122058542137406) (lf 9731940485)) (node (lf 90068884532267569981440010) (lf 1026906483658801180) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 12175328513094792527882) (lf 8486403099391829803072) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 2023651) (lf 1130525565817438282) (lf 2023651) (lf 2023651))) (node (node (lf 10182836929063844724740) (lf 900825483422728203) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 11216124835161333678124) (lf 1026915279751823404) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 12618104419007622332438) (lf 14362165334) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3178761) (lf 6272568601973985820684) (lf 3178761) (lf 3178761))) (node (node (lf 103364831715482) (lf 1117024658043895920) (lf 103364831715482) (lf 103364831715482)) (node (lf 9076653868811560468630) (lf 8265006135112823734324) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510223393) (lf 1130488178260787212) (lf 6510223393) (lf 6510223393)) (node (lf 3326257) (lf 891800691847462932) (lf 3326257) (lf 3326257)))) (node (node (node (lf 4630683653) (lf 3482023) (lf 122056528871456) (lf 4630683653)) (node (lf 15369281669) (lf 8855464059666025971736) (lf 15369281669) (lf 15369281669)) (node (lf 1613957) (lf 12214681654) (lf 1613957) (lf 1613957)) (node (lf 16175177957) (lf 1130511269750145062) (lf 16175177957) (lf 16175177957))) (node (node (lf 81605370723245044590002182) (lf 1008900883859898412) (lf 130855440597066) (lf 81605370723245044590002182)) (node (lf 103915728511147) (lf 8486466129995403804700) (lf 103915728511147) (lf 103915728511147)) (node (lf 5436465227) (lf 1008911876761583680) (lf 5436465227) (lf 5436465227)) (node (lf 7986667575) (lf 738665108095533064) (lf 7986667575) (lf 7986667575))) (node (node (lf 7896026202252887867526) (lf 12885426187) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 16174817457) (lf 8412679162496524402732) (lf 16174817457) (lf 16174817457)) (node (lf 1761433) (lf 136354072559706) (lf 1761433) (lf 1761433)) (node (lf 3293455) (lf 7453205258689818394636) (lf 3293455) (lf 3293455))) (node (node (lf 53328528793625) (lf 85772107743256) (lf 53328528793625) (lf 53328528793625)) (node (lf 35738356211759) (lf 8265123228703135580212) (lf 35738356211759) (lf 35738356211759)) (node (lf 15504007363) (lf 137999849668628) (lf 15504007363) (lf 15504007363)) (node (lf 3277119) (lf 15972810772) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1368199) (lf 3383707) (lf 7453367401470543560740) (lf 1368199)) (node (lf 12282355879) (lf 8264916049926136627228) (lf 12282355879) (lf 12282355879)) (node (lf 127007083520195) (lf 981902372551442490) (lf 127007083520195) (lf 127007083520195)) (node (lf 13503516619794991923246) (lf 1130534359763107882) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 2214731785) (lf 1026919677798285323) (lf 127556502814788) (lf 2214731785)) (node (lf 8707709976289488437388) (lf 8855464061865049227292) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1071978770998051014) (lf 963880278534307912) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 2056411) (lf 6493992579054663139336) (lf 2056411) (lf 2056411))) (node (node (lf 87971199107208) (lf 14362402902) (lf 87971199107208) (lf 87971199107208)) (node (lf 12282388643) (lf 8855464070661142249516) (lf 12282388643) (lf 12282388643)) (node (lf 6107586587) (lf 15301689444) (lf 6107586587) (lf 6107586587)) (node (lf 3244315) (lf 122055186694156) (lf 3244315) (lf 3244315))) (node (node (lf 106113677893777) (lf 8412526029114077249560) (lf 106113677893777) (lf 106113677893777)) (node (lf 175926222913568) (lf 963870381587251254) (lf 175926222913568) (lf 175926222913568)) (node (lf 1044961022799544484) (lf 16845553686) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3293511) (lf 6494019608349008805910) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 286739) (lf 3211615) (lf 6493974574551758274586) (lf 286739)) (node (lf 15235063971) (lf 83569997725720) (lf 15235063971) (lf 15235063971)) (node (lf 13356277955) (lf 900819988146356278) (lf 13356277955) (lf 13356277955)) (node (lf 9076870068535266394278) (lf 1130525562596212762) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 614411) (lf 810733704162213916) (lf 1044939578563608618) (lf 614411)) (node (lf 127555161342088) (lf 7896026204447548293148) (lf 127555161342088) (lf 127555161342088)) (node (lf 15638012103) (lf 1080990361923141690) (lf 15638012103) (lf 15638012103)) (node (lf 9445818464107210014896) (lf 1130525565012131902) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 12013723795) (lf 105557411708939) (lf 12013723795) (lf 12013723795)) (node (lf 16040452263) (lf 819749694074175532) (lf 16040452263) (lf 16040452263)) (node (lf 14698602707) (lf 8412724221582542372950) (lf 14698602707) (lf 14698602707)) (node (lf 3252619) (lf 1044943974328483848) (lf 3252619) (lf 3252619))) (node (node (lf 2214830107) (lf 1080989263955099748) (lf 2214830107) (lf 2214830107)) (node (lf 105015642841255) (lf 864790088797077556) (lf 105015642841255) (lf 105015642841255)) (node (lf 12913148743045081579550) (lf 1130500272620437512) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3244331) (lf 792718200033984532) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1597587) (lf 3359083) (lf 15570518042) (lf 1597587)) (node (lf 10773348923200854310916) (lf 963853890255241240) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 13490495683) (lf 8486511180285328752694) (lf 13490495683) (lf 13490495683)) (node (lf 16712016101) (lf 1130500274499485732) (lf 16712016101) (lf 16712016101))) (node (node (lf 10537246853) (lf 1080949681536499740) (lf 111063828348996) (lf 10537246853)) (node (lf 94569476931722) (lf 10469457948) (lf 94569476931722) (lf 94569476931722)) (node (lf 14698504387) (lf 8412679173491640680512) (lf 14698504387) (lf 14698504387)) (node (lf 2056403) (lf 16846225488) (lf 2056403) (lf 2056403))) (node (node (lf 47830836387863) (lf 1008911878707740736) (lf 47830836387863) (lf 47830836387863)) (node (lf 11216124835161333661712) (lf 11543199788) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 14430134423) (lf 8486511200076538052698) (lf 14430134423) (lf 14430134423)) (node (lf 3293449) (lf 6493947545257412608012) (lf 3293449) (lf 3293449))) (node (node (lf 2214846491) (lf 6346382606463792283672) (lf 2214846491) (lf 2214846491)) (node (lf 1414162721943142426) (lf 9150449850652492824628) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 17248821409) (lf 1130496974353940492) (lf 17248821409) (lf 17248821409)) (node (lf 3473717) (lf 11140382740) (lf 3473717) (lf 3473717)))) (node (node (node (lf 13221568645) (lf 3506547) (lf 7453376406470775062560) (lf 13221568645)) (node (lf 8412526040113556504708) (lf 8855473066865280729112) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 47833655337027) (lf 900825483422728250) (lf 47833655337027) (lf 47833655337027)) (node (lf 15906676909) (lf 1130525563401519142) (lf 15906676909) (lf 15906676909))) (node (node (lf 1695889) (lf 1116987274916986924) (lf 15571075166) (lf 1695889)) (node (lf 103915460059277) (lf 8412697168098940895260) (lf 103915460059277) (lf 103915460059277)) (node (lf 5302214727) (lf 1026926275271098432) (lf 5302214727) (lf 5302214727)) (node (lf 16577781975) (lf 891787497707831304) (lf 16577781975) (lf 16577781975))) (node (node (lf 18143619768341) (lf 1035937874786959432) (lf 18143619768341) (lf 18143619768341)) (node (lf 1466419) (lf 8265123224305089069100) (lf 1466419) (lf 1466419)) (node (lf 1843401) (lf 9150612004428334268512) (lf 1843401) (lf 1843401)) (node (lf 3227925) (lf 91268860657676) (lf 3227925) (lf 3227925))) (node (node (lf 53330676293661) (lf 7379472332187444281368) (lf 53330676293661) (lf 53330676293661)) (node (lf 11732412989545260630046) (lf 8486511179185817124916) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 55531981545509) (lf 138001460477972) (lf 55531981545509) (lf 55531981545509)) (node (lf 3440961) (lf 127556636950548) (lf 3440961) (lf 3440961)))) (node (node (node (lf 9739988966106397196292) (lf 702645114081869848) (lf 7453277330577507614758) (lf 9739988966106397196292)) (node (lf 127005875364007) (lf 8855211860285916020764) (lf 127005875364007) (lf 127005875364007)) (node (lf 127008023109831) (lf 14362001466) (lf 127008023109831) (lf 127008023109831)) (node (lf 131957436235950) (lf 1130514568956166192) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 5436088337) (lf 12080021515) (lf 130857453862992) (lf 5436088337)) (node (lf 4228259887) (lf 8855473069064303984668) (lf 4228259887) (lf 4228259887)) (node (lf 62128917192777) (lf 8412724213885960978504) (lf 62128917192777) (lf 62128917192777)) (node (lf 2105581) (lf 6494019600652427411464) (lf 2105581) (lf 2105581))) (node (node (lf 50031738724379) (lf 1035947767908483083) (lf 50031738724379) (lf 50031738724379)) (node (lf 29140480991253) (lf 8855473077860397006892) (lf 29140480991253) (lf 29140480991253)) (node (lf 122610245066907) (lf 1080990361923174502) (lf 122610245066907) (lf 122610245066907)) (node (lf 3178785) (lf 7453367388276404027404) (lf 3178785) (lf 3178785))) (node (node (lf 123708011454609) (lf 819738698957897752) (lf 123708011454609) (lf 123708011454609)) (node (lf 141300197744817) (lf 1035927976698921014) (lf 141300197744817) (lf 141300197744817)) (node (lf 61029808365639) (lf 1130514567211335702) (lf 61029808365639) (lf 61029808365639)) (node (lf 3162443) (lf 7453277321781414592534) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1106053) (lf 3342687) (lf 7453205266386399789082) (lf 1106053)) (node (lf 12013887651) (lf 8412580072309605793816) (lf 12013887651) (lf 12013887651)) (node (lf 13624729795) (lf 8265105215404137693238) (lf 13624729795) (lf 13624729795)) (node (lf 9076870067985174806694) (lf 1130494776672829472) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1663115) (lf 85765799510027) (lf 111062486171696) (lf 1663115)) (node (lf 58827026571307) (lf 8486322014807327686684) (lf 58827026571307) (lf 58827026571307)) (node (lf 13490495625) (lf 868410) (lf 13490495625) (lf 13490495625)) (node (lf 1153054011597586608) (lf 138001863278660) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 945853788618670227) (lf 125351036928011) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 35737416622125) (lf 8264961094718503436332) (lf 35737416622125) (lf 35737416622125)) (node (lf 14698569875) (lf 123159664394326) (lf 14698569875) (lf 14698569875)) (node (lf 3318163) (lf 792710503452540940) (lf 3318163) (lf 3318163))) (node (node (lf 18143888187405) (lf 15301640199) (lf 18143888187405) (lf 18143888187405)) (node (lf 135802505322663) (lf 1008905279020417076) (lf 135802505322663) (lf 135802505322663)) (node (lf 1008928926708973774) (lf 1130512367248523272) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3391789) (lf 909811792090447892) (lf 3391789) (lf 3391789)))) (node (node (node (lf 872488965) (lf 3539307) (lf 747685504442744864) (lf 872488965)) (node (lf 99517413499043) (lf 8412724187497681911832) (lf 99517413499043) (lf 99517413499043)) (node (lf 15369543875) (lf 8486529194683838267446) (lf 15369543875) (lf 15369543875)) (node (lf 16175145161) (lf 1130514568150859812) (lf 16175145161) (lf 16175145161))) (node (node (lf 139271) (lf 810742494416699403) (lf 111063962566726) (lf 139271)) (node (lf 26941055131661) (lf 8265006121918684200988) (lf 26941055131661) (lf 26941055131661)) (node (lf 15906463885) (lf 117660629778496) (lf 15906463885) (lf 15906463885)) (node (lf 1728691) (lf 138004683096174) (lf 1728691) (lf 1728691))) (node (node (lf 84023517438318590189256710) (lf 1035933474257108999) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 16174686383) (lf 864785693569187884) (lf 16174686383) (lf 16174686383)) (node (lf 16577650887) (lf 9150612001129799385178) (lf 16577650887) (lf 16577650887)) (node (lf 3244301) (lf 7453178237092054122508) (lf 3244301) (lf 3244301))) (node (node (lf 2080595991) (lf 7379400274593406222360) (lf 2080595991) (lf 2080595991)) (node (lf 12685058221) (lf 8486403092794760036404) (lf 12685058221) (lf 12685058221)) (node (lf 7181475939) (lf 1130512367516958732) (lf 7181475939) (lf 7181475939)) (node (lf 3408183) (lf 11408850964) (lf 3408183) (lf 3408183)))) (node (node (node (lf 882795696314450053) (lf 3424633) (lf 91270471270436) (lf 882795696314450053)) (node (lf 56628540203047) (lf 131951596797976) (lf 56628540203047) (lf 56628540203047)) (node (lf 56630151012419) (lf 1116998268757737530) (lf 56630151012419) (lf 56630151012419)) (node (lf 62129856929871) (lf 16845717546) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1695879) (lf 819754091852234763) (lf 882809985938522174) (lf 1695879)) (node (lf 130304007577741) (lf 8412724189696705167388) (lf 130304007577741) (lf 130304007577741)) (node (lf 7449731143) (lf 1035933474525855808) (lf 7449731143) (lf 7449731143)) (node (lf 2039929) (lf 82472499068936) (lf 2039929) (lf 2039929))) (node (node (lf 1261025489527685140) (lf 13422911560) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 3557187603) (lf 8412724198492798189612) (lf 3557187603) (lf 3557187603)) (node (lf 1646745) (lf 15033253984) (lf 1646745) (lf 1646745)) (node (lf 3227927) (lf 8781397853597086302220) (lf 3227927) (lf 3227927))) (node (node (lf 87046200935750735069642768) (lf 774702705905336344) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 12886466734) (lf 125356405981236) (lf 12886466734) (lf 12886466734)) (node (lf 1603336999258325028) (lf 138003608223764) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3178821) (lf 84672461881366) (lf 3178821) (lf 3178821)))) (node (node (node (lf 9740205143287027277830) (lf 1008889888475185176) (lf 111061815083046) (lf 9740205143287027277830)) (node (lf 15637733541) (lf 7084360458003596869660) (lf 15637733541) (lf 15637733541)) (node (lf 8486466157489772093574) (lf 119853881704506) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 131407076245678) (lf 1130534360165761072) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 11879456909) (lf 963870384875814966) (lf 11879456909) (lf 11879456909)) (node (lf 7449468971) (lf 10469851164) (lf 7449468971) (lf 7449468971)) (node (lf 12396644407632502259728) (lf 9150611991234194735176) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 17249018097) (lf 107761266884616) (lf 17249018097) (lf 17249018097))) (node (node (lf 85232590831888008332066826) (lf 119856096428122) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 169328347742228) (lf 131952938975276) (lf 169328347742228) (lf 169328347742228)) (node (lf 1126021967331803290) (lf 136354877866086) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3293473) (lf 1071933684510752780) (lf 3293473) (lf 3293473))) (node (node (lf 1008911880453062800) (lf 8264961083723387158552) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 869299194305052832) (lf 12214288438) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 13208400238163494748198) (lf 1130534358420930582) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3293515) (lf 111060741341206) (lf 3293515) (lf 3293515)))))))
set_option maxRecDepth 524288 in
private def p40939 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc4415a82d5051d48f68f582f90dde47b47038e651cd2365426f86831a8a325c0bc9235819e1d1c3a5870f0e2e1cbc3f591f5a3ea01ea6bed1e10d5a1ad430f8e8d1ce21bcc378869b246a35f291dc8590fd548e61888e5ea45b46541ef83e307ca0e3419a87a70e1e1d1c3c480cf04ce48b291bc2d5056948d634184a31d6d48ce241922aa4631e4440e87eea457025491786ad0d6a187c17c86f30de21a6c9159231244e1e243c6870f0e2e1e9c3a58d770d063a9470a8eb509be070c0674d779aee325c1518330a463025417c8e551c0a395c26a8683038635dc64b80cf05461d3c8f28330a45f019c0348e50a457025417c86ef245613543418d771a8a325c15183310f4e1c3c3a38789019e489c916c1791c0948ae3778e551d4a489c26f87910e3e1fbc233846b0826149475684e50b4d48a6131922584060ae205fc0bf05f248947259227841a098a912c0f901ea030c05f87910e3e1fbc741848308ce103471591231d3d488e1518c96a4431bd437886b90d5a0eac20483dca43f104c294846ca43b1bbc909521b806a0ae290cc06704c2465c1018e5d06220ae290bd1c51c4548560f985a2a42715142d3521180ae023a906ce77228a39d28cac09b232948162da85a2a3c33a3418a91e1237a483490883df07c60e7473883e505fe02546dd82bf0de61bc434d8b7f0d0637e475b81bf04fe385472091b303224812908ce8d241a47848de9199062a01bc90883df07c60e747388dbb07ca1bbc15f800d099a135427088db01c607dc2d18eb4a4230c5437a86f12305003604a82bf01d60032907d1451d4d48368f091bd2332397a905c107022245f470352099c224514709520780ee001409e51f3a3e6033a902c0eb0092480e052832d0e7a480643587a8a3c7478c06751ff90b21d7a8fec5291bdd47ee3af91e990b21d2a8f1c74d226e04f28f0c31523a6478404c91d100de3a3437a86f107be0f8c07183e508120e748e291e90576478a8f9c74f0666479638f87aca3c71bcc37886ef23e6478c8f291f909ca1a6c8fd81bf1bf237dc3418645193605e46a451fb84fe38628fcd1f71c2e071c6f151f7837e070c6fd51f3a3e639c28fac00908cd47ce8f684cd001a03c413e91f184fe369a006c2f90dde0cb48c987a7001a0194034870f1bd637d43c99145055647be3228df6a3db024c04a8e06a3d703e40788da2a3d3084402c86f50de61ae435b86b5070a047c12b913304fe479e21e85eaa3c30c5404c91d100de3a3437a86f107be0f8c1f2839d23a6102407191c523c2397c6f78e711c160bfc0df8093099a01948c980f91d0d479670481bf1bd9478e70381bf1bd5478673891df9c720af472f51dd90d21d6a8edc07723b3033c8c6d18d0e5d475e2948142a3ab210c3b851d38dea1bc407e9182a3a3086415c51cf871a0f948e151cd85ea019c06791930e960f9438b83dd0f1a0e3413051cba32e0f948e4c38d07b9471e0df813ca38b069c8d951c3865a450413051c190d21e228dfc86b0ed946f637a86f305d60bbc04e83112377084c15c47fd90d21f9a38dc86b0e91003e0bf876d0ee21c4c38d87490ffa033c00784aca3730c2c1fa83dea36f1ddc0ef51858dea1bc48c251b587be038c1f284cd03ba033c8c68776a3671bbc8d8c09b0315461e35c86ad00da01bc1d59186a35f1c3c3978076a35b09848d5c76110861e3a8d4c13d00ee469e3ad88690e5d46964358754a34721bc4295199813a4662896c09f225946863b1820d04c2467e38f8790907321b441c519d81ee07728cdc791019e1c7c3a751958dde46528ccc3110569031e06480c7232f08341305195822a063a8c9c32d2323033c8c7c7a7231b21a43a3518b8dde137426c91899d564514759518781ba0f8a426c0d507c51c9e393884ca30b0354081918388120f7a8c0c44d0bd545fe1398616a2fb1bbc8bdc09b031d45e618c83dea2ef1bcc37887c1869e1a7a395c72b0f8145668ac87c28437086c10e86c0828f051c1d551758162132a8b9c429099545c636286e0a2ab45543e1516f86b645b6372837b22d721743d9c86d0f651c9642f87250fae0fa2407c80f0e5b1cb442d86e4a2d31b2c22e852aa2cf0da41c2515ba2b60f7a8b2c6ff22c718f437647d38e5a1f4a8b0c1db07d5457e1f5839322bb1f4c3dec86f0f79456e07085a4a2b321bc3d8515786b20dea538c13907251da62c48a708e531ca43b4515590de216a8a9c86f101d45468a786c08f6b21843da434186a60d04071514f806a00dc2e9514d8d9e04e4296514b865607641f75149861e0aca8a3c655089a130a169c31105650ac610982d30561451604f84e3083e12e28a1c3b9070545063c4913f90d21e9a89ec3bb0df944ee06b81faa2731fb489bc8430ec144d6301860d0d8144ce06d80df007544c610a82170d8144be03884e308f144b627284b8a25704040b381f8a25313b40715127899e140a892c10102ce07ea891c10100d605b424f808e902b21a440a512181a607fa88fc10506a9447623284ff22371f9c88cc8691005445e186867ca22b36842b98da4a22709342f9511187861bf2887c3bd0df9443637185db22172174413c86d104d442632c86fca20f1afc35882730755441636386e4a2071b2437251018a26145401d50ff864e1a2287ec36107920eca87dc219061e09e287cc45d0919) (ReplayFast.packedGroup 6 0x39c417c91e10dde1ae43568067230e0eac910884d10820364070831124c2451425c8027006e102c20c917d0e2e37d46f98deb09be17e491387910e3e1fbc2338483090e362c0b6808e8e2f47b4377914500ce0be472f8e831c16083426f85f9037e098c3c687170e963a1c07c80cea4c30034742525f90de1f0a92ec4190995496e04882c30151487637791cba28a3a92389c20d00ce0aac3c987950e1e1c4c3d3878b23960cb28f4c3791b7745ac371497b837206fc700400d817e37bc8f080bf2442210407086ad0d720eac1ee800d037e071c3778e0b12f63a22006d1e1017e488442083110d5a1ae41d583dd07ca3a3426d8e711cbe00346dd91c51c163a348f080bf10820c4472f864523d2136c04b8e7105f21bcc378869b1d0e03e4341921ca4b30af46d95257808201da90ac6ef037e071c7028e5712f748548d948418d721ab41d583e2817f478474680bf12f6210474192558bf2392a929ce530bf23a8a4bdc97b23d1492e435873ca3234644198524581f239528f4d1e11c9525ee74691e1232a02fc8f4922d12f647b43779245228a3a12922ce8d0bf208340338e7105f2491492582ab0f261e5438787130f4e1e2c8cb838d07ba0f9419792518d063a92925ce8d0bf2199432e8e710de61bc4377869b1d4a353465180f902f24732922ce8d0bf23aa473882f90de61bc415e8e3d05161a6c75291eb09aa1a0c90e82a31945487610680670dde352464d921d02f21c3c06787a70e960cd438b83e50f1a0f7491fc38d232d48b63778e051c2617e48a28e10a3d325ec8ca8e711d1a1bcc378864523d248ac34d8d82a4571a0c70a51e99d1a25ec322857123d148763a38793019e05e415751e98dde352a8d1cea515ee3ad28c1c6ab234620924bdd19523da02fc7468e7105f247843778e471c0e019c2fc8e65228a2bdc8c18e671cd6136c0e18573019e1d1c3a4874b0e1e1c4c38b87a70ff21e344bd8261071a0f741f283351b8b19746a5497b8dde17e473291451cce136c4bd466980b202f205fd1951d1a39c417c91e10dde02fc8a28af70cd221047238e6b1c0e399c2708af71cd615cc0e1809700ce3714067918381f239a26e2c09700ce1d243a587130e2e1fe43c6826312f7006c2564841813a0c4415a82b9245a08e4148849b237a01b437a86f30de2014c07d828b011e0b9c0b38311230519a605f8af7232a3a3473882f923c219a442086451a0a38144bd8e569a0b0254033820d244e0aac3c58b5990d61e524bdce8d23c239c405f86691082191426d829b012a0be437a86f30dde1ad435681c30ae625ec6a18b590c2e0b9c14591eb019e1d2c38b8e4b0f1a489a420c09515ee1bbc8a291951c26394c75781c3041a138468291cc8cd3025457b86ef228a465417c86690d060ca44208e131ca63abc0e18067244e13848cd4d77a3d21e32420c6ef0c8a3ad442080671b8a25ea420c4db0c8a210438b878d244e39524d2c1f308112106420866e8cd32bdc8ca82f91aee136c322866910821c5c3c689a51cae26a60339226934b1bcc37886ef13521a5c31689a5243a350a4d4c6ef1352352490ed2271b8b15cc7024d77812a2bdc3779145232a0be47098e531d5e019c91384e103861e3438b874b019e341607c8eac95ef13a490e40bfa3c21ad4356861f1a0a02fc64c82a31af502fe68291e1245e1ab435a861f232a3a3473882f90de61bc405f8e05244e1e2438787a70d36385407c86831aed02fe37a86f31a0a0a6c6e282e7017e02548f086ad0d6a187c7468e710de21bbc34d8af70d06326472a8ea51d6e083426f828b23d647340bc8d4695ef02ec57b4dc5a3c21ab435a861f16f102fe68291e1245e1ab435a861f232a3a3473882f9237a02fc6e2924b012a36d46d78db1244e03d40db919a9b8b137c9258dbe817f39c47468dc5017e135426f8ea49b8b03e40758dc2817f46f468291e1245e1ab435a861f232a3a3473882f90dde02fc06a80d707be2de40fb82bf0b46371205fd1bd1a0a02fc8f086ad0d6a187c8ca8e711d1a1bcc378869b24562de415f8dbf1b5e370c341848915ee48446c44dc5812a36d46d78dc5248a489a682d1e1245e3a3473882f91a0a48b47238e651b2a137c078923f1b6e48e4919524f836e0654926c0cf014e49063a388690e7548fe68291e1245a3654732924124731224734522d813a0c4415a923f2379341605f806d0dea1bc4682809d06220ad415c83df237a009407d808f02ce10226a2c09900a602f264bca73151608bc5754af78dde351464b817715ed484603686f52422023c0b381aea4231bd46bec053036534167468e6509be46548f680bf23c248bc35686b50c3e01b473882f90de61bc4377869b1cd203e43418d45192e3414916848501aa398c0b59210817f478491786ad0d6a187c8ca8e8d1ce20be437986f10dde35f48de919923da02fc6db8e6501d6137c34d8e690d06351464b9239245948ce01f91f500f6098c397801b0e1e1f9c23340bfa32a35f48f08e8d1ce202fc919524b857e2de205fc0f101d6362404280be9afb120c8f091951ce23a346be924123d648aa924c4db09be3a8a923c7f10e47033c3918750a3eb1e243c8870f0e3e1cbc3f791f4a483478491f922f0d5a1ad430f91951d1a490473852458f1a070c38b92438e96033a920c6f30de21a6c91e523f8132)) (q (ReplayFast.packedGroup 6 0x31fa8cdd19b04c54bee97d8266a5fb1a3470c52fba2820cd297cc47b090601ea42ac86d10aa1aaa945c0a525161e4297bd1451d594b4637792d10792320a97ac6ef19914b9e03192e6a5e70ec41ea52f1a42a1eaa977c5391d214bb607792eb80c601fa974c5250b521682973c04300ed4b962fa867ea5c739bc9558e4492c71bbc35686f10d6e025404b8e211cce499c8a285290a8e16e473485ad12c54b860ad8e24a5bf018c8ed52dd85fa0bcc73952db8b5a14a463851af80c646ba309c6130cfd4b660208dcea4e31bbc93852d7860a39ba96ac3e706694b4e2d68504a353018c903881d0f22098400b80072351481e03187370ec6481a8c5c4e1231535de6bb82669c5f38bc3468e30a5a31bbc61947cf90861f3a8d7d1af0e8d4b3e739838f1bd94b360dc91b30dea1bbc04d818f039606d407f810703220bec1068095027a1d6c3b0886910861ddc3a6878f03be033c13485a90dde026c0c78029099a199407185a3061a462c75e52cb86160f8a38dc01d019e1c6c38852c9903a1e6a963ce371cba46ee04e91baa58b0c3433f52ab84264aaa961c06d0a7a05323f1c8590fc54b0610982eaa57f1f443f852bd81320b4415a52bba482033a95cc749019d4ade0679119a23213fa95ac0cf0a0a446688c8746a5670c3434a52b19cba0ec473952af813a0c3a956c7d707dd4aae04e82cd056d4aa691081dca54b018c07392a4a54f05646ea52a5814a01e4951d2150e7d4a86088813ca53f0ec4154529d86160f7a94dc09505514a6618382b8a52f46540b747c590da1f1294ac06301de06e40ee813d252747fc3bd529190861e620c5c6f501361bbc0c581b5014246546d58dc902ba3792947c80d251b1f443a2528b903a1d0a334c09901fe0b6c3345289a37238223ebc85f0fad1c8e391880c861f086418782b8a50f207438e528389124636067918d00f148960118053036a063242fc86110bd474e3a780cea3a338348ca8df0a27f37bc6d2d1951c151f4e1ad837a8e274a1c3898e0b1d02465437a86f10fa6369435c86ad07511f4e35c86ad07520f943e98c9e9b4b10046d247938f2644fc1964c9b8d06326a6d2c7d318b91e76033919704c248947034713a48a0f7c943879d250638246d28e0505ea019c06191bd0132003492283e5230e474c1f180e3071a139c7098e15012e03e4389832d1c0e1eac15c885904061e341304da5818646f404c924523a23692941d2450d721ab404d9195250645f401a83ab0572369473852878f3a4a1c9228b7d06860f7a943cc9f0d721ab49438e0d16fa0d0c3e983a7050638623e9cc4f0792339a3e1c7d30f854a1e8ca928706862df2943cce70d721ab41d48c9f1d020f24627479d8f3a327a93fc22524fd49f68b58378a4f71a0433b479d85761bd435c86ad24f61f0c437879d24fa46647059195250645dc1d583851ce2026c377818b057646648bb86f50d6a1bcc8dc827b050606d42f680a117ca35bc11782caa4fb49f4740528586b60de2940c09b25014a0e92283e2a5030adc01a917ca4f749ec93ece0b078e49f41e48ce70dde352c04d86f50de2100c0c581f30b0a357a93fc3790f761f744339102a4fb46541e386b90d5a0ea4627527b8dea1ae41da835b070a2f920e7c0f7019e073c27f52798082375a922c319061600328bbd1950dea1ae435686f1063a003418c83e307be0eac13984090cee47148bb827f248936ae0ad81591b9647146d5472d86b60ed439687c2a4ef381c3228e12a30b04048c25115a22a363293ac6f10de613b434f867a8fff044438740c3863a003418c83e32332369418e800d06321ae435686f10de60e341d583df07ca030c27587ad8cfe19ec304869e818746548f6920b245e1eb406180f91cd249cc27384ed1caa385475a8ead1d4a465c20985730f2220743ff84aca4e71ad4356867f0cf618b430d520b85e60bd472347ada45e465419687ab10b21e343d6920b232e392a905d22f1c8e09841028e6d051638d23d6c32d0f5621643c68733245e47b43d6919704c236547328007247201ea3d6c32d0f5a2074405922f1c0a39446c9920b0d0219ec26684ed2326070c72b520b9caa1bbc2688489232214140e185a91cae47ae27685a29b4b0c74006831922f20f941f1838d04e60e7433b867f0d0245dc27584ed04fe0a148f59273066e1eac42c87150ebe475c1798da4a3af01947358e652416071c8eb4da580ca0c6433f84ed09d6139c04a91f323f2071c8be8ea71b4a390c7578107040e010c209801ca4e747ac6f582f3065e37e46fa87ab1bce362c244806910b2010c399807aa4e3137426c8716a4df03ec6a24dcd9b9a055c6f351f38cee19fc34084cd23e549b671481b91bed49ae08081f892f725ec6f181b71bc949a671081b70372381c8ca8deaa4b321a43c95245a48a49646db52678dde399c8a28e64a39b027418882b505720aec10191cca4cb35dc8cb526390b21e32930cdeb1ba2365492bc1590279491616182bf1c6948863bd921590b21cca6f9c06724ad1c7e3228e528e2f394c8a28e508e1f019406791fb028502fe377871e801b47847468e71017e003438b870f1ca51c7e29285290b4e395a387c6ef228a394426f8de900ca491417c86b90d5a0eac91083dd10820f940708311242a391c04a80cf0e8e395438786830f4e0cd238bc0bf1d1a) (q (ReplayFast.packedGroup 6 0xc3c9b382b926060c1c06787470e9621a442c872f0fd63a847278e3d1ca1393e031846508da121c2fc8e4ea4731bbc27285a30b52027c25c84190816129c9338e632472121c3f38869100613fc73453938ada4e649c993ab24914e4e9d08305038215b404980630dde033c3a3874b10d2216440187eb27264abc733939b275239929cdd2af00c61bbc209939b1cd2397434184890a0a4ba4232523980c61bbc2d38525247211929cdd2af050639b29c9d3a1060a024c0e0856d0dde4e9c9c992510ae23a8c57b84e9273637da928c6ef2752394271ec09d0e9621643c6874710d21e9c397830500c639d492882bb056e00d4101821304c238f41c6838f25ce37d40aa814aa4a30c149288330a727027418280930382018c067874b10b21e343f5874710d21cbc22a93ad1ca6494c13182670406006c003838d071e0ae423680771bee03742929392a75b024c03180cf0e9621643f586ef082636cc9d680e10b4e149423284891ca94eb604e874910d61c4404980630572080c1098e33008600740858dce9b67104c04e8063019e1d2c42c87eb0dde17e423685250b4e038415c8203233505d604e809300c6033c2b6830725564af415a82b90576080c0ba8db327571bbc9d4c4e9272314e42d34db38e8e21a439d8093270636fa0bac09300c6033c3a4886b0e221d1c434873b1b66010c71f8e531b6a104c0ba4e3f80c64e426d9c74910d61c443a388690e76024c0318e3f1b66104c01f817582ea02929d3c3050126070403180cf0e9621643f586ef1cce391c9d28e6515ee13a49cd8deaa74b17e49b98e68a74315b49cc8eb327424e8e2678eb8a74339bc04e830f1cb60f1c98181c10126018c37780cf0e8e1d2c43488590e5e1fac7228eab15ee13a46ff939b8b4e04441c785250e1d39162098e45246f122475c4e45813a018c377846500f6149401f80430b4e371c72280e1246d4b8e3a588590f1a1d1c434872f1cde02741878e5b078e4c0c03192e3060e081497382b904c205540158035071a0e3c0a58dfea73313b49cc92af062e19fc3058e6ca7331bbc27685a727324e749cd8539273e3a8c2678ea4a73f135c2688eaca73b0bdc1808e48a7374e6427681c10126018c067874b10b21fac3c6939b273a3994914831325c94e7637784ed0b4e14940e0809315ee1eb472393971bd51eb637886f306261eb2914c0631ca2399404e831324514e6e37784ed0b4e14940319361082611b423285f5091219fc1898e68a7331bbc27685a70d6a1ab4186867b0cfe1a3429c861aa72f04449cac38f0e1d15b62b68e88a72317e48cd4921a722024c0e083b112414e460798eb492433af44908e7b1d6a328e37886f30d061a6c65149218dde45149c88ebd1d4e137c17f8063019e1d1c434872f0e9621643f5878d12420a0c75d49219d7a0bfc75384df00c61ad43568e570c3e08342fc82691242119c235838d071e00242928dfb00f24e4e0aa8150a7231bbc8a28ea709123ad29c7c5f919294af618392bc82eb05d400e466b8d0619ac9c6c48927161974280538b8912018c9c54615850618529c5c46b0b1e13fa9c4d1b91c554e1e1c683e2a70b1064993c0ff09953a860318eab264e3a829c1c03f015148d62fc9234a703494c64c52f980c6027418782b91ca600ac01c820304260c0c71f80cf00861d1c8cd88690bea4be4929537f80c6465a9bec2831d614dee90a8796a6f315b42b88eaea2830cd48a09196a6e7133c031841326e54dde33f85f5099e03cc049806305fa033c3a4874b10d621643b687950fd61e3498e93751d4e184c9138e56a6eb018c9b9c48908cd1e268cb878923ea4da643485f50f4e4da433b4e4380c60c3c15c8e5704260c0499e8e42a6e303c40738db8a6df16b448e5187a30e0d029b6c46500f24dae292815502994da63408334a6cf027418982b900721bbc27384b8a6cb19fc9b1c5f523354d860318e671d5a0274187831301e60ae42448e5304260c0471f933d819e010c99e535f8c263a929aec3b119054d6e75e85291bfd4d6635b86ad08aa151c3778deb1cd64d5e2948d14a6ab0ec40c25353a55e397a9a8c4ad24cd4d3e8a28e93269b1914258534b8ea2033a9a4cdfb0ae637da74dd34905fa0bfc74886131d354d269578e611cca184c96b534790b21c52994d2d7265146263779188a68b1bbc7488e97228a15cc7495343a4ce15cc73553299cc20bfc74d4e8f89724ca420c8e8ea6831bbc64183b11bd639ac2948596a67f033c99ec74710d21cbc03d533b9c42064c6e853398912056403c533782b204fa99ac06302b604fa999c2831d154cc62948df6a65f1c4c93b8e1aa65b1914259532b8dde15cc56e52d785fa4b5a994c74710d21cbc0319327808a121c03d53258dde201c40688590fa21fac3a88467019e102c20982fd0972399a95ac5ad25694c8e43493219006140298fd215100d4c7617e83b10032006c0c284ab055d4c6e2948c76a46b018c91a5319822215cc0bf85890b294c5e8a28eaea62b14a4387529582b64a52924d2491d56135c75953138e8e033a988d2dd05ee3982987d1ed1c0e4c36106919aa4131bbc26c84dd2411463e8c78334a61739f43048e74a61312242825307876231e2982c34705694c0e9818303060a3932981ce5b06023a6a907d20f1d5d4be639792f8a60317e472a52ff8c8a) (ReplayFast.packedGroup 6 0x264263446982ea38f488e875108d21ebc8f08e948f5f1bc437993a088d31d4488e8e3d08d2003474a44698ea24474377817527a24e9426b8469090e4c3404f84b908323a7a234c175223a1d442b686ef0b4e149471e846906323a52234d3d100c619ec33f86810bea3a5473c911907be11a41f287aea7a3395417a8e78a74b1d4488e856d0dde05d42d385251c7a018c74a831907be19ec33f83e50d0217d488c8e7908da1ebe3f883350fa21eba88cc40b08264f2c7564751a23a1bbc2b681750b4616a42d385251c7a024c03184d10912446495793011d1a47847308e7305fe1a0c282880d0fa21d44067817919454c0618b9300a2331224268911d0dde15b40ba85a30b52169c2928e3d0126018c9e78e8d247a4e940bc9119019d4e9635684550d6a187c9d253cf89121344031930105e20c641898e611c9a08349e784650816104c9e58e92a79f1f9c3f78869103a200c3c8850504c61a042fa8674a23b4ccc88e53cd82e206dc4bd8e27278f0e741f1530189a219ec33f86810bea4f1a88ec45502ea38f42b6809300c648dc74684df223a4c0492a87eb10b21d2c06781b7279a4e2471353cda3723a5292ac4df08aa1bbc2d3852500c6495420584132796494c986846aa7971bbc9e4c09f09714c061818e54a4ab137c37785a70a4a018c980846ca23b38f422a8175246e3a3426f86ef0ada168c2d4809300c6122488e911924aa17e49e48e4d05fe46e406781b71c3d495603181750ada1bbc2d185a908aa48dc74684892232137c35686b50c3e024c92a8c98a793115437792530bf2027c25c8e4700724a629e3c46b2236141288cc4df22314476244845502ea48dc74684df0dde15b42d185a90b4e1494031841322394eb640184fea4ab05e406783031c9505d62b684e91d063a1c71e856d09da13940ba925523c215c474941758ada139474293ad0ada13b47468175278b191464f53ada4aa15b427280e11c7a05dc0bd85711d260f8c1ef91b9071a0e741f28e29252a37da92ac56d02ea13949d68e850ada13b435684e90d6a187c746864524aa32529d6ce3d0ada13b4746817505fe139426680e10126018c0bc80cf0e9621643f5878d1c9608342fc937304d24e1c74941758ada13b471e8175275a4abc8f08e60a75b15b427686f10de605d434d84891d1a139427484cd01c2036c0b886b50d5a187c6d882b505764e040bc93a5993217e46518e48a70348f40498063275a39dc3419190a47b0be41818e489b63018c0398e5d1c8e17e491e4175a6a638f42b684ed1d1a139427484cd0126018c35a86ad0c3e4f149c093c702ea4af47308e4723720c0c9d29269248d05d671e8dbd02ea46e40db8db0a78f1bcc05084c6a78b15b4266809302f205dc9e293c302ea4af472f41758ada13b474684e5099a36dc0ba8db4a78b15b42768e8d09ca13347338e5302eb0c0c0ba53c3807e104c053873f0e7a216443587eb100a48e29e0c38f0c8a2fe290ec4e91d4938f62b68e3d01de03cc377921d0b4616d471553af80de0c24071521d8ada139490e4dc39b864af473452378d6a1ab49d7521d9c7a03cc2b88eac9c7b48dc71e921ca73f1bc437984d52742462290ec09f0dde15b427284b90832451474e840b243a0114031848b00f61cc443587e1085d38f671e84d11d0d38f6377856d246e13942d185a90b4e149404f84b90832102c8a28e3d05fa07040498063019e1d1c3a5886910b2200c3f5939f1d3a48749dfc48b09fd4c9e04f86ef0972106401686f306124c9c07153bda72e14f46fa539f80c648e423284871d3d48de2b686ef246e13342d3939f277a14e47514613862e184a9dec56d246e4e7c26786ef099a4eee2d393a98a723a929d3c6b50d5a0c3433d867f27564e9a91bc56d0dde48dc2b893a91d454ee618b867f1d52182c93a53b78dde4df42d385391d553aa618486130cf61a3475453b5a34637e29d9c06326c54e5e0e08093272d4d960319364a6fb13a42768eaaa61b122475652379c7a0bf404981c100c6033c91b8571261a1d1c43488031d5a12249be8e7727631a0c280539380c6002403d530da46e115471e82fd0126070403185711ca64c26929930ca46f15b437886f326124e4c91b8eb309da4e8618b867b0cfe182c34f52379c7a0bf404981c100c6033c3a588590fd61d2443587950eda15b4377931d2762038418b85a70a4a48dc2325393a6123a1471e82fd0126070403180cf0e9621643f5874910d61e543b6874710d2200c3d3829b078e15b4377931d24724ba49c985a70b460c6c292846d0bea19d43408e790b6a4b5471553099c7a0bf404981c100c6033c3a38869100615b437793a106124ec475984ed0cf6168c3408ead0b524c229d8ce3d05fa024c0e08063019e1d2c42c87eb0e9221ac3ca876d0e8e21a4401856d263a48e49c953a188aa15b435a86ad27423acc27693af861a19ec33f93a78d1a186a9d0ce3d05fa024c0e08063019e1d2c42c87eb0e9221ac3ca876d0e8e21a4401856d263a48e49c9830d1d714e4e03186ef25d2169c292846d0bea19fc75c52e989da3ae291cc0630dde122423292e909fd38f60e0856d01264e4c2538e3d1c9e4d9c91c918909aa487291cc4df09a23ae2727c4a724ce13447344ab987ce2ae271ec6ef09ca169c292809f09721064205802d007245141e380632472)))) (q (q (ReplayFast.packedGroup 6 0x70403180cf0e9221ac3fc874710d21cec27284e901c2036c0ba847109124df475184b1095a191400487fe88e3024c0e08063019e1d2443587f90e8e21a439786ad09da1ad4274861f09ca037c0ba84711d46165e9c984ac88e3024c0e08063019e1d2c42c87eb0e9221ac3b6874710d21cbc0ba86ef08e20ec40c28c7d020e006400281110bf2119403c936b1bfd11c604981c100c6033c91a92e2805b05d404980630dde00b423887f10b2e3a5c7268e91038601c48a28e93223a4c0c06787470e9221a4435872f0ff212b4205801b2726120c755511d861a4e9433d47f18dde134c267920e8b2f0704238802d02ea024c03186ef0fe24c0c067874d1086206c72c80710b2e395c64189870b2a0ec42d68e471c3e0c1c6e2c10501c5165e37791450126070403180cf02ea371488e935d0b2d4c162a0814c8b2f1d2443587f902ea024c2cb511d890601c404981c100c6102c00d8eaba6c611ea6e2c6ef02ea37149ae86ef228a1d2443587f9038205d404992e326a20c1c25692f89cb31bbc35a86ad1d56187c6a38c831a96261432e83b11a9a39941838d368fe31bbc91b830d0cf619fc8a2868d0bea1fc472c81c102ea024c0318301019e1d2443587f9095a3ac26dfc063019e1d1c434872f00f6001c8cd47f18fe2396269bc09d056a0d2c07147f18036070404980630602466a238c02d02ea024c03186ef01b6038426684711d2e3a440e1914509d63a4c9818e8d019e1d1c3a4886910d61cec3fc84ad00121fc49a68e608fe34af415a87f11b7911c6266802d02ea024c03186ef038234dc98180cf0e9221ac3fc8dbf228a11c49ae85978de612b488e926688e300b403181751a6e133404981c12606033c6df874910d61db43a6884310361bbc8a2930508e2120c3a588590f1a037c2058019003606141d885970a4a11f42fa82628b2f070426680e101be036c9cb85971bf639ac15c8541277615b2982c1c1099a024c72b8e530b2e165429285ad2632387c9d08de888e31bbc0ba86f10de637149828d4b19ea11c46a3865d1a9a18fc34a53058e9221ac3fc84cd02ea024c25691889b8b1d1c434872f272536fe07080db02ea1bbc35a86ad1d56187c6418d4b1a8e0ec432e8e65260a353269bc1c1099a038406d809309ce13ac7518e510602033c3a3874910d221ac39d876d0f2a1fe42568009263a1ffe73292bd056a36fc3f8c2bb015100b60ba86ef0d6a1ab422a87f1246e187c0168e4d27a63a32016c4550fe248dc981848909a205d404980630dde1ae435681c1019e1d2c3a6885910861fac40d846b0a4a34dc0828dc5013e12e4016803701c60c1c3ff93409b8b1d2c42c87eb0e9221ac3fc86ad08aa1ad430f84d102ea024c6e29375260e12b4929530789a205d435684550d6a187c6e2874910d61fe404984ad1d65371637784611a8d34de03184d10912115491b874b10b21fac235874910d61fe43b6874710d2200c39781c10d5a1ad430f81750dde4c1c69b809f0972102c2808dc526e934de37885b90912134422a8175012634dc9ba92530bf212cc72b8e1f0cba4b4a983c6f10b7205d43778ebd1c624b8c2d693069a6f05d404980630dde002400c841308c201e40bf8e2903aa34da235c45508ca11ac20584132796494c75947f188aa05d437786b50d5a1fc472693d11d1a4f5630f93d38bf2351a9e8c0e109a205d404984e71d26104c9c493730bea19dc9d2c68d1d314e263f48e9f90d61fe425647f189121344049806303821fc498180cf0e8e1d2c43488590e5e1fac74f8525274a4e240aa8079001201049ba8de10bf2373a9d2c0930382018c067874d1086206c07080db02ea4d049ad8e43057214a41018e3f1bd13a7e3a588590fd61d24435876d0e8e21a4401872f0382035c24484d102ea024c031846508d6002400c8079030a05fc0aa83b1032213fc97185a903aa17e40fd8e1e8fe3070407080df01b6134404980631d3e1fc429293a5019e0bf41808e571c8e14a415c8de9277700d40b4814ca74b1fc42928e9f09ce038426887490e9621ac42c876d0fd611a49ba85f50cee1a3471e93a182d24e2606f928d8d721ab46dac3a702a11fc627381c101c2036c24484d10126018c99d80cf05fa0c049b08e4708264af415a84651b6a0aec3f8928d27054cee03187490e9621ac42c876d0fd611a42324e9f89ce0704268809300c61bcc74f80cf05fa0c04723911da57a131a74fc4e701c21224268817500c61d243a5886b10b21db43f5846908ca4dd429285f50cee1a342b68e3d9d7614a46fe456d81be1ae4356856d0fff0e9c0a9456d8382038406d8093006a041c15c818502fe0ec499d4469838205d40498019082606141d8936082eb38f40ba80ef01e203cc74a93891cf105d63ff84690dde15b40ba93ba8fff11a40ba911d27421ffc8f08e9e8fff38f40ba856d0dde169c234911d27423a3426a92af0a4a024c1848e9f07c646e41c6839d279a14e47328df505fe1ffa9d0c6131d0544762b68175223a3a7c006930b8dde169c35c86ad06160f8c29e83aaa5f7033c8fd813ea23b11a40ba856d0de21bcc9d3911d05e219ec33f869f0c124c2c17a8e50a23b15b40ba93a708d23a7c88cc0630de21bcc18c83df07c619ec33f83e5071a1a0434f85f50c124c2c97d8e509d3f11a42b686ef02ea169c71e92ee8ea3) (q (ReplayFast.packedGroup 6 0x3a7c3a44783805a0c24037817501261bbc6888783038206fc9e691b9020a49446f880e30b4e151404c809f12363a446de8e9302e64f0a3c1c783243a00b418483e3073a0e341ef91b91a224abc0ba86ef25423a3498b867b230e0d244bf82a311991e0e688802d0f0624846da8e8f1d2e4eac7484e8fa55e05d43778e8f0b4e4edc9938e9b076231fc32293ab1d453a6e29c8e649d1f1bbc7538e6b1d7a45141d892ff1d5d36d630993b91d4d248604980631a2200b418487831d36033c3a4886b0ff24abc0ba86ef124236d498349219a223aa401647839a2200b495781750126018c24487831d1e4ca4067874910d61fe44908e611d1a4c649938e9292431d2c42c87eb0e9221ac3fc876d005a4abc0ba809300c61bbc49085a70a4a4c9c23292e300324d52490c17501263af4735892126323aba747c48908aa00b418492af0cf61a348d18e8f1d2d468e24480630dde169c2d185250b524c02747c17500e61bbc735937707624b8475747839a2200b495781750126018c37787832652033c3a4886b0ff236d47308e8d26323a4c04f8e8e9b6b3444016830900de05d437791a30e9a210c40d802d255e05d43778c830b2a0ec42d68e208f073444016830900de05d43798db50f06389c08280e3263b026404f84c68f0716343c14db5805a0c24688867f0bea19ec3468681255e01bc0ba86ef1b6a468e082898701c536d62c6848908aa05d4049806300e61bbc37885b9234636d471080cf076211a4970c91b18c612e421a84a4a3471bbc2d692d312e24c92688c02d06124abc8d183c723720f8c9e6838d073a34449498e8d2543024c0318e5f05fe033c3a588590ebe37bc97092a0a52713ac74151fda5260792688d1a3005a0c241f1839d071a0f7c1f283c723724f340ba809300c61bbc2448d111d1a47f474484e5243a0bfc06787470e921d2c434886b10b21ddc3fc87eb0ebe4c2c29285a10b524c647148df702b6079298cc41326594c2e23280190826050c6fb51fd88aa05d435686b70b1a151c8fe86ef1a2934462768e89234600b418483e3073a13b48dc83c7279a4abc0ba809300c61bbc688930b019e4c5c1528d4aa62f1bbc641530b89ce468c016830907c60e741e391b9279a018c3a588590ebe4c2c7148df702b60444294813ea6171d2443587f902ea024c97c4d118d6e1ab422a85470de216e43778e211bd616b42948d10a60f3984748934f1d194be620984aca5df0614002807aa5c71d2c42c87eb0e8e21a440192af25c64e6c73345ab8b56165292ac0cf0e9221ac3b687950ff23aaa928c1c103863a5a90ed35300591e0e37881cb0b5a16e43c151a3805a4abc72f8e8102ea3966377935c9b6b389c17e8e208f071bbc69e44698e9621643f5874910d61db49b9937508d23a4a016c6b90d5a00b418583e307561e0c2668e59234648dc57b8db4a3473a348c584df2345396626684d126161fc23c1ce870f0600b49858e588f073a1c3c1802d1cb24eac7414e59a43a46e437885b91cb23a2290ed1b91c4939660ba86ef0b5a34f23c1c02d23721e0c0db8e248f071e0c7468e4b005a0c2c1f1838d0126018c18185f91aed1e0e3c18e869aef35dc0674783805a46e42768e5909d61e0c7414e59838606dc71647839c9613b43c18e889c830bec8cb4783805a139c06d830b07be024c3c182fb1cb23a142098e4126e539662fa86770d1a0d2415a8e6c9c8305d404993888f07122418583e3071a018c06787470e9621a442c88030fd61e343c19375003609a23c1c65b23720c2c2fa86771c5e1a04969402d805a3a5401681750dde1e0c2668e410b4e4e9c9d484df1d71390626686ef1b6a462c75e84df09b64c5c72c4db5899a1bbc91b91451d6a13647564783838200b404980630f0636d49d39303019e1d2c42c87eb1d7249549288783005a36d40e0809300c64e9c98180cf0e9621643f58eb924aa1bbc2d385250b1a4e5c9da4db582ea1bbc35a86ad09d213b4974921d27aa39523c1c02d1caa0704049802d0f0636d498181750dde390422a92ef26ba1bbc8a284550382024c75a930724ce0c1c97c530780e205d43778987260e038c1838e68a60f05c437a80ff020a370c71581b1032a4caa977c1c10126018c067874910d61fe43ca876d02ea4b8c75591889c8300b40ba86ef0d6a1ab430f92ef1cb136d691b830d0cf601c469b8e551cd20c0410693648f07070401681750126018c37780db01c236d498180cf0e8e21a439d872f0f06320c1d88e691b864aac15c82b5007e390410182bb25ce08d405281271bb94bbe9e98eb89d574c742564db581c2037c0e0802d02ea024c03186b90d5a139c2758ead1d6a395475284130602033c3a4874b10d621643b687eb08e2487c2368df90a4a15b40b48db488e317d433b868d1d6d00b60168eab08e2393401681750dde4c1c2d393a71d1a4bbc37786b50d5a11549ea530782ea024c27484ed09ca3a447468e930bf2104c9c49372a4731fa491ac86b0ff111c601684711d57133426884d5099e4e9c8c44471805a1bbc23885a7274e4c0c29c8eaaa23b027418380e29d571bbc2d38525274e024c0e08063019e1d2c42c87eb08d64ef4728446b80c6122423547ff8762246a238c1c1005a024c03184e909da139498180cf0e8e1d2c434885910061fac2388e511ca6104c91c44718126) (ReplayFast.packedGroup 6 0x18c18280cf0e9e2074422874d1086206c3a4886b0ff21d1c434872f02ea165433684f70b2d0c3e016809d061e392418281c102ea024c03186ef01c20ae4101919b0963352c32e8d4c830301fc016818109624a4c3d744b1805a11a4258911924160bd43d68e5089630c641f1838d0126018c27684eb1ca23a9c17a81c3239a033c9328e6488d339d427587ad0c2644643f38e5c830301fc01681750126018c2348181255e1ebc98884ed09ce13ac9288ea31d224954732418180fe11a437784b3030207040df92511d22484c6f8418180fe11a4259802d02ea024c03186ef0a4e3a4472691450f5a0bd47498e61019e08343a493b310d619fc33a876d0ff2036406a868123220aec15f82bd1b7a38ec02c80bd032212c415181808a4f05d4377935d005a1bc437987170d3e024c031807f08d20bdc067874b10b21e3425987891cca149c03886090906122c23d84171cc51e2618987ad0cfe17d491447178126018c03f846905ee033c3a4886b0ff21db425981750dde19d43c483b1030a006400b93b3095a1c5a3c4c07f08d212cc33a85f50cf60c4c0498063019e1d2c42c878d2452182473644b382ea024c03180db01c213b427592511ca23a4418080cf0e8e1d2c43488590f4e1e3425985f50cee1a048c8833505764b4415a838d232e3992259ce5100c6489c9144469805a05d43778e7509d61eb43c4407f805a05d437786b50d5a1bc4379845508d21a6c03f91e11d1a187c31593d31c9101fe01686f10de611a434d817500fe4abc63783378c563a3203fc02d0de21bcc234869b066e05d40498063260601fc06781c11d1a18ac739407fa6061bc4379869b09121bbc3a3874b10d2216439787eb0f1a11ac29285a7096618ac9ad806d00fd18ae3418e3e80ff14940318e5b26b601ec03f800702aa09841c681508967115435686b50c3e1bbc72493d31cfd11a619b8489005a05d437786f10de611a418c867b0cfe1a7c3158cf488d300b419b87af0dde11a40e092510b4e168c29285a9279d11a619b8489005a024c031846925ba033c3a387490e9621a443588590e5e1db43f5878d1a260ec47268dbf232e01ec03f85f5071a00240aa867f08ca0374292813902a237c2234c02d096611a49ce82f51c9911a625983370912024c03180cf0a4e4d9c18992e508d1149e0498063019e1d2c42c878d0e9221ac3b6874710d21e9c39781751c8e39846df807b0bea00140038675030a098434083c9066912ce0168e731cba4d9c18993990a4e39ea19bc02d02ea1bbc37886f3066e4abc25991e10d3631bc6d881c124a23a3473084e50d063a4c3228d489b6305d40168337255e12cc8f08c6f265212240498063019e1d1c434880327623a32689c1750126018c9774c6f8dde1e269588c8289670cdc07084ed096649449e391f68967139c2768337255e03842448455005a05d403186ef0d5a1adc3c483df07c60f941c6839d0a8e36c425982f31c66344c1528c6e89671224016809300c6033c3a588590fd61d7c9858e331d1212cc9984e339cf614a46f64db188aa39ac7338deb0826475c2948765257e11923c4c4e701c21224016809300c63a3c2738337255e00b40ba809300c6398472e8e6705ee104c4904337891200b40ba86f10de60cdc34d8db10f1207047468e3f0d0638cc7394e3f8dde3532719c0631c923a7c2fc91f48f1300b419b800d005a0cdc6d88789091200b46d881751c6639647264e33812636fc2fc8e8c9b6348f474647898de61bd401680e101b605c424483371b620ad415c821305de0aec22a809300c6033c3a3874b10d2216439788030fd61e2471984ef270239147594e338912115425e85010d063a826d8c4550d5a1ad430f86f10de61a6c6d88e6e8f1339249638e7f040a38fa19bc0e1091200b403184ed066e03240e192511cae39ec1ef83e307ca0e343c187891cd51e0e07080db05720ad410182bb23850cde016833705361e0c90587e785f639223c1c33701c21e0c1f1838d07be0f94273802d0126018c067874b10b21e3473884b326fe394a259c09300c6033c3a588590fd61d2443587f902ea104c9b984b30bea47cc1519316866f03843c183df07ca139c06d8489005a024c0318e4305720ad4101821305763aa490c82f51ca638cc021807b0e5e1ccc43488590fce1eac9b983370bea49ea90cc0e1005a024c0318e77258e104c021807b0e5e21a4386801d0216374a754c0e101b612241ef83e51c860ad415d8063019e1d2c42c878d23263a7e07083e3071a036c90c8e489c87018c72e8e4705ea033c6df93690e8d1e0e27680e101b612240ba80930dde1e0c72b8e970602390c6df8e6b0bea0ec433b8ebb1d3718fc631478389ce038406d8489005a024c0318e9b0f060ae410985271c9a39cc71d82f52679149e32d8489005a05d404980630dde1bc4379939d26c2033c209874908d24cec43585f50a4e1fe433b84b30d3e170c324883719ea21bc31d885b0dc2353a74dc4e701c21224016809300c63a3e96e80cf0e8e11a443485f5100619dc34085008f0700b404980631cba398417b80cf0e8e21a4397807b00823742016c02d06121e0c2668db51d364d7c74684db1d1d3a6e6da84cd09ae3a3e9938eac9b6b133426884d5099e462430993271d45344675c84eb1d491e0e3c18e8692ff13b475a4921819e))) (q (ReplayFast.packedGroup 6 0x1bbc06d818f006a1ad422a80e10c2a3912066c0e101b61bbc0c780350572041c8ca802d0e261ae435683af0fe213940668ea9838a37fc6fb8dc38c8a37aa066d2d701e61334016871300c6370c71e8095019e1d2c42c875f019a018c2fc8dff1bc2398e1c792569b87115435686b50c3e03cc2668c631ca6370c6fb47f1a32a1ae435683af08aa1ad430f80e101b61bbc0c7803505724b5c08391b30322122407984cd005a1c4c0318d131c861fc49ac8095019e1d1c434873b1006140427f85ad262e0a8c0558e630cba3a9e71891c51b8d398e3778d469c87115435686b50c3e3af472b8dfb0bf2370a3f8d2d7091203cc016871300c61fc471e8095019e1d1c3a5886910b2200c3f584ff271a163c6ff93951cb538f673785f91c8d1fc622a86ad0d6a187c96b80f300c638bc04a87f09c5f391c6f58dc3871e312a2d5c0f3099a00b438980631c360c146e192af23da49dc2728d131c2e033c3a3874b0e9a21a442c884310061fac40d938d0b55370e0168e1b060a122422a80f3099a1c4c37786b50d5a187c70285f91b8649dc2728d371a8d370e0168063257a48cc6d74d37805a386c70285f908aa1ab435a861f060a03cc26680631a26385c4d387f1819e1d1c3a5886910b2200c3f5938a88e300b437a86ef061a1e242388e0d1d2a026c8d9818f005238bc01691d11bae056493c8063099a139c27684eb1d263a5c74884131c8511c6186802d0dea1bbc6e18e631b863a6c7538d37246e11c49d587f09a6f0c3471e867a88e30c346e1867b0cfe17d42388789005a018c35c86ad246e01c49d58d370682344c2cb83af232a3814180930e9d4f0c3433d84551c7a48da74dc6f3263938f61a893ae9b8711c401686ef0d5a1adc27684eb1d36370c70a897f232a38f46fc4e9b805a13b468984eb099a036c3c4830d00c638fc04a82fd019e1d1c434872f1d35370e01684ed09d6139c23886ef0d5a1adc6e18e131d5e46546fb8e3d8a8e4d5a6e1cdc3255e00b42768d13099a037c06d8789061a018c3778e3d232a063c01a81071c8a17d49b98c630fda0bf44218e6b1bd637443b08ea18a524cda722c6b90d5a0ea413c4e3d9b864abc01684ed1a2613343c4830d1c0e0bf46374dc3805a13b468984e7099a036c3c4830d0dde38f47298db11c263abc18080951b8538f601684ed1a26133406d830d0dde39148ca818f006a0ae471e82fd1c9f0c047234e3d8826025c2448789061a018c63180cf0bea1d2c33b88590d1a1fac71e84649c8b00b42768d13099a1e241868e050602318c2fa92fd0ced11c63c4830d005a1bd437784711c1a3a5404d91b3031e00a4717802d23a2375c0ac92790e26018c26684e709da13ac7498e971c8a3a42238c789061a00b437a86ef1c9e11c4731ce151cb3026c8d9818f005238be72c80e288e31e24727802d0dea3a8423886131c22026c73191b288e31e2472786ef0de648dc8a287510dde1e247279237228a01c4750830d0cf61a3423882fd012a00b403193a701c6344c3f88105019e1d1c43488031d621a3434087890cb6449c75d85ad1c5d3a8618687891c9e19ec340847105fa0254016806308aa134424492372346344c74fc0cf26461d1a727c02d09da344c27584e7099a036c23882fd012a0c3403186ef019e1d1c3a5886910b21cbc3af8e9b1c9e38544bf9195031e37e40838e9d8a524cdc6ee4e9b805a018c70891951bea3764747c0411ceb056403b4e4f805a018c3778c6f1c263abc8ca818f1bee041c29493371bb5370e8ca818f1bee041c6dac38f262911c6186802d0dea370c23892af1cd2381c6da809b2366393c731d3af1cb303fc08281b49c9f00b470391951bd6026c6e8815900821c4c03184e709da13ac6d88e6b1c7e39162558e43891214a403c84651c771ff43974d43805a1bbc7068e610136350a238c30d08e248dc33f867b00e2182469b8e6c88e3370c186802d01b6139c27684eb1c7638fc6d88d13060211c26e1c0e701e6370a238c097099a0c340168063019e1d2c42c87eb18de38544bf8471232a487c6fc4e3f805a1bbc7088d431cc938ee01686ef1c0a350c7234db1805a1bbc7098e671a87486c0c74d13838a07246fd91951c2d31be04b848900c6318c06785f50e8e19dc43486812641318e0318097248e4dca428ce4d1d1a1bbc35a86ad0c3e3a442fc8d428fcf21443ee87db07dd00b6016878981e63a1a3c1c06322811c5e37a86f10e2e1ae435683a68e3f06440fc47178802165a016c02d1d0d165e96892f48a4f1bbc90744b3a5ee3a92258d1450c3d0c3e031878282eb14942d340cd8e3e396a03fc2b705764642016c02d02ea1bbc35c86ad0de21bcc03f84cd019a134426a84cf0fe246249cf9119061e1a7c259914515ee3a4c72984b1273112ce18784d509a2133c8c484cd02ea1bbc7488ea3013e12e49b38e4f08320ec474e848b1d350c3e26a84d1099e46243f884cd02ea1bbc35c86ad0cf60c4c933830f228a2bdc7498e5309630ebc6fb833787620e3c5f8430f899e134426a9189099a19ec18992670cea05d437786b50d5a3a4430d83b1190213cc3188c6283031bbc906407f805a0604006818100fe00b437886f30d3605d419b407f805a1bc437981810d3601fc0ba86ef1ce639d473f8c6f228a39dc18785271cf612c425945278dde4e42259c1c10126) (q (ReplayFast.packedGroup 6 0x1bbc0c780291c320c4c01b939d0f5a376475d8ddf1c893aee33a86f10de63ade23d84970d3d377e106809500c617d49d9922709b21e446fd8ddf103a0e3c0ac92069c334e7437886f30cfe19ec34f86091ca237246eccdf51c3237623d6cdd11c3237aa305d39d005a1bbc7098e111c0a4e440168e110f5a381c1068713012e382407880630dde344c70b9209276619d43409191054615ac64144b388e211ac3d784710c1646546e4846b0fe24e7425983130c1e3ac67298e459bee376c70cc38f02b246a26e4c02d0dde07140dd8d13240a37923f8c0ef01e2485c9b8460f8826135c04b939d0dde026c0c78107232a018c06787470e921d2c434886b10b21cbc388875f0f1a183c3f880bf9bd2373c05f93368fe31bbc04d818f020e4654031820d003a01046e4838f232d183e8ca8dd11bd6183c723460b88e200b470987f1062e19fc3058e188fe311ac0168e090dea1bbc35c86ad0de238143f885a70b4614f42a885b51bc60ebc70a84051c020e3c24483e718011fc60168e0509660c4c703820d09ae025c17b80f100c6344c067919b0e8e17d4434867510061a0470a84890a0112ce22a927288e311ac01680630dde036c07084cd09da13ac3c48d1308e246540c78035057239642598ea31bea376404b804102b2476a259c46b01c2036c3778471031e00d415c8e59232a00b42768d1301be12cc72285f50c161fc272cd2dd262239723f8c7f11d6d38fe3c480631ba237ac7348041267112ce07080db0dde11ac238818f006a0ae40839195005a13b46898789099a018c9ce8ebb012a033c3a388690e5e31bc2598e531bee183c6ed4c6f8f1239546fc8ddd0c1f05646f944b3899a11ac9ce802d09da344c3c480e118dd11c601684ed1a261e2427584cd01c238247098e151c220bdc637446b805a1c4c03186ef08e211ac70691d11d1a026c0c79279006e375c0ac84b3012a0bfc3228e93228a12e474884cd09ca1e2474a8e970912071c8c644b388d6350c1838e6088d711c437786f3096611ac95783090c2a13bc04f84b9270a4eba235c4b3005a1bbc235860f013e451425c8e11006e063a307c46b08e24c0c259802d0e26018c37786b90d5a183c04d91952366063c30a83af0322041c1838e3f0b4e14947218e590c8a394c6fb8ddb071e01040ac81410eb621a43a9812c9cb346547338deb038a38c2721c0631bfe39bc72d81c5071e468488c4e3f860e1bbc04d818f020e4654016871300c6344c6888e3124ce394c6fb8ddb041a0e3c0ac8bff027a0a8c3b08b2910860cec3c78c530cba09a2718c6ef0136063c0839195005a1c4c031809709b619147238dd11bd605641c7813d0ec2210c3a680cf01de039c71091c51b6d34460168d130dde026c0c78107232a018c7378ebd223202548c5876110861d3468880ce8c1f00b470884ef00e2027418382b5068a038a235c471260612cc01680630dde11ac2d385250c1e129c04f84b9007200dc205917d1c36381491684df08da1fbc40e8791253200b403192271c0d183e25986ef08d6169c29285a308e24c0c01687130c1e185418385530aa216d43c4818b1c6228bc244930d0c8a39a2718c18b232a00b438980631bfe39bc72d8e31071e4b32307c455249200b40318e1b1c0a384c27785f908264aac2368e030fde081440e879104c511ae35684710d6a115430f9303096600b403186ef1a2611ac253809f097200dc205841922fa383c70d922d090e137c23389a70fd621643a58789019d11ae35684710d6a115430f9303096600b438986b90d6e49242358e3f232a18541d78547060e16ac04a8daf0c8a494c757860f1bed36be377809b031e041c8ca802d1a2637fc9ad8e5b071e1c3c688c0ef01ce3a9a235c47108aa49240168d13260612cc38980630dde1ae435680f31a22026c8ca818f0c2a0ebc08383070b56390c04a80cf0e9621643f5875f08d6446429491ee9a2303cc22a9249005a386c7028e130bf2318a30ac6f50dde3962277c02d265d12ce01687130dde13bc6d792af0c2a344473486450965185607080df08e238fc8ca86ef01b6063c01a8e450d6a1ab422a86149cdb37ac94a8e209c7f00b470a4daf805a13bc7178d1301c2036c23886ef260636bc70a9195031e00d408382b923961e248a04e2f81c2036c01687130dde4ba42728e151d5a063c3228035057239a26d7c6ad08e21ad422a861f09de00b435b8eb91c2a395475a85f9232a37e42a3860f8a5234aa2d5c6ad0d6a115430f8e3d1c5d13be07080df01b611c401686ef0d6a1ab42d58e3f1a26468c95792d71b5e46540c780351c8a13bc8a2861489df4abc016871309de183c7368ebf0c8a3ac28d1c02d0b5638fc68984712606468a71fc0e101b600b4389937d2756139471f86451d45468e07984cd01c2036c03186ef1b5e46540c78035020e0ae48a084a7228a499c7288df51bb202541c7815923c54506266802d0e26018c75d8095019e1d2c42c875f223219147298df71cc6376a88cc0631bfe37847318e5a9d77133407080db00c601cc6d88e471bd6025c1c780cf23f649826d7c0f3099a038406d802d0e26018c3778e111c36451493b8e1325564af415a80971c0636bc15d80cf0086490405447f1891203cc26680e101b6018c6318db11bee376c04a804102b246322d5c6ad08e216ac8ca80cd01be) (ReplayFast.packedGroup 6 0x39349578e611cb21914746818125be071c74b847189da1eba0c0c4cd09ae184c74840cd812e00b403f91d11c1a375c0ac91b3032211ac3f892791be61cc4435873d019a06e471391c5014e36f2066c46b00fe39cc01691d11c1a1bbc04d818f1bae05643f88df30e5e21a43ad874705ea025c0838063019e04fc26684d90a4a169c74b407f88d600b4377807f019a01bc9578e59096611c43779145013e129c01680630d5a1bc437986b70b5646240c08e1124ce03c48ca818f012a00dc25c84cd09ca033c752869b0a4e151c3a386830c5621a469888030b1e140a2d5c6ef228a027c03186ad0d6e183c2d591b3031e1fc401b81070972133427285470cd61fac4b480cf012a02446f58e6b1b6e47144b1496980c61d1c3a5886910b2200c3af89691bf23a7475a496989124ec23f5c0631cde37fc6f08eb9012a01040ac92828cd7064401687131cf637b47198dd31cba39e498d804102b2025424482a3254a2d5405d8db88b5700b403186ef1c12378c8f68e1b01e2137c06787470e961d3c4348859103a200c3f588450b564f2c20584191c1e121c23285250a52169c70b460f805a018c8ca8e0923da386c07884df019e1d1c3a5874f10d2216440e872f10061fac42285ab279600dc20584191c1e0114243936c8b5700b470d84df1c1203c437886f309ca385434d8e170cd618aa259c4e70f5d0336377807f005a0334238cd1309ca169c29e8dc8819b11ac9ce86ef00fe4514253802d019a06047088e5101e246546ec40cd88d601fc9ce80bf0dde451404f86b90d5a1adc2389195031e0ebc01b84b9019a13946fc8e551d6a151c1c78529185111c69ce80bf094e00b40318e1b1c12381491684df01e24c3c23893cb0832383c2438dbf23ea004c1314471805a386c26f84a7245a381437791450d5a1ad430f84e50966385469b8976817f1bbc8a2802d00c6139c9b393cb006e10648be8e0f1c1238448f68045090e03c403d872f10d21d1c06784d11c2901fe016871308e201fc95784ef232a3aa4238807f255e13bc377846b0fe2465496b80bf00c616ac7518df71bb6399c0208159012a46bc06784cd23164e4475745ab88e201fc95784ef0dde11ac3f8919525ae018c04b85ab019e133492484d909b64e4475e45ab805a1c4c95787ad00c61d1c434872f0b5619147478dd08b571d1c434872f00c63a3c6f0407f817e11c423586f3260601fc8ca85ab038a06ec6f291c5098d16ae2358471017e4c0c03f87f1232a3ac4238930308d602fc03f85ab0c1e136c9d1460fa502025c377809b031e041c3f8919500c6033c3a3874b10d22164397875f2232183c4b492d91bd239d46e74969812e018c067874b10b21e343a388690f4e1cec15d802d0e260cc432e919b04ce001c102838f0152379c16a8dac8c1f018c6f68dd31cc639222d5c6ef0136063c08391951c62390a03fc02d1c3613bc7048e131c22381404b84db00fe07146898af71bc501fe078809d005a1c4c03180cf0e8e1d2c43488590e5e1e9c3c685ab1bc60e3c6bb82610cba080c03f45ab81e2027401685ab006a0adc15d922b066116ae038809d005a018c2d592e700ee380c01e8045042600ec20b8e0e8b5701c40aa9304817f11c4235802d0e2602fc95784ef232a1fc42d58ea909de465496b84552492018c30789691cce37dc6ed809500820564067874710d21cbc986807892d31bbc04d818f020e465496b802d0e26018c04b87ad019e1d2c42c875f12d2169c2d185250b6a062c09f4969a5ae018c04b80cf0e8e21a43bb872f005a1c4c8ca87ad236606447178e3f278619146d58ea707ce0772307c4ef0dde026c0c78107232a1154924802d0e26018c3078097019e1d2c42c875f0f5a25a4322935b266e37824b4c0631ba23a8473547ad9b8637fa307c0631cce37dc6ed8eaf012a056429492fa8b5739dc72e86451cfd02fe238802d0c16465405f8d131b92033471740bf88d611c4981860b0dde026c0c78107006a46543f8845524921eb405f85a70b4616d42a88553031628bc244930d1d72395404b8db31c6102fe238930308d6182c04d91950fe21bbc0c78035020e1eb422a924900c625a4067874b10b21d7c05f847108d64c0c305919512d21bbc04d818f020e1ae435683af0fe2115492485ab0c1e4a0415d8c6e92d31adc35684550a8e1ad430f80971d6637dc75792530a5225a2637c4550d5a1ad430f80631b5e464c2fc8c99079235da307ce77259e37b471980970e1d16ae305809b232a1fc4377818f006a041c3d684552492018c30785ab1a22025498447ad81c20ae48a0460b805a382a259c09d005a018c07082b90406466c1318d1323ea1224717447188d611c43d784b308e211ac30591951b9211ac23884b30c16026c8ca87f10dde063c70c8313020e4e740318ddf0b4e14943d68e471bd2373c729809502b204fc3ad876110d2210c397874d18de033a3d6c4710dde11ac259860b013646543f8818f005200dc9ce86f10de61eb433a8eb71bb11eb623886ef1bbe169c292846b0966182c04d91950fe2063c70c8313020e4e7403185f50f5a489c04a820d0f224ecc40e87370ec631bc6fb838f028531be2678c6e9bbf11ac23884b30c1646543f88e1906264e740318ddf1c8e4b646f48dcf1cae02540ac927123b5377e23584710966182c04d91950fe2))))) (q (q (q (ReplayFast.packedGroup 6 0x38146f1838f0dde1ab435b80c51c22151c70b85290ad63072063c07f018e033403884eb27560c343798337020611ca066c6b90d5a0ebc05f91ed018a0cdc06680c5246e0ec418786f3098e130c0299122861f133491786f10b724c5c9a484b90222394c7518eaf061e36d225cc4cd0ae64d2472b8e2d12fe04441c780f717e6033c3a4874b10d621643b6875f02fa075409e43378d721ab41d7802d0dde364c6c58d9b222a0cda063c30d0d721ab41d7802d0de636547308e671c8e37ac0358103071e031c27584738ea2038a063cdeb0dde1ab435b80c51cca151c73585290ae6307203fc07f018e4cba234c33d01c5062e19f80e2818f01fc72f80c7051a3a1474c83b1278a3a32063c02d0dde1ad43568d931b3636846d483b10c8a31fc88a8af70c3e4e3c6cf407f9cbe01b4016830d00fe041406392370cfe038c57b802108d2062c6c64469820a01b40b3846908e6023a0c5c02d0dde44543ff8d9a818f01fc082830d005a1ad435684eb018e3634234818b051a12e2063c4ed1d0a031c744418b82ce080489585512421031e27584cd00fe04141868e5f23da1ad43568573018e21ac40b818b02ce11a429285930b5244941009211094612e61a784b38c3619da234c16700da4a320c5c573005a1bbc9ae8d9a818f15cc27584cd0ff2031c97c8e90818f1334063407f861a01b405f802d0316363470a8e01020603dc03f829f9d36038a0c5c30d1cbe02fc8f6818b246e19fc57b85f5053e395c7578e2d1d6a019c10684cf01ee466a14fc6f115ee16e422a830d00da00b414f9115268a15cc08183b11d5a38a49b780e2853f1bc457b85b9061a01b401686ef262e0ec46cd8e951c4e040c2d6897101c5062e72f80bf09da01fc0c5830f053e38b407b897e861f3ab407b8e28853f0ec437785731905062e74a80f71c4d031e3fc87950eda15cc75540c3805a363c07b8da2817f02fc17e82fb1c9902fe7278e6080ff13ac91784ed099a47b4067807f017e030c70584ed005a031c0c0cd9b019b0a3474c40c7871a4de42cb40c3899a13ac91780cf0e9621643c680db061a030c3ce8e0481871334275922f019e1d2c42c878d09da1ae435683a7232e39347298e570ae6165a05fc6f10dea100a03fc74d1086206c3a4886b0eda13347308e671c0e39a47358e210ae616b42c985250ad900b603f80bf005a0c541ef83e307ca0e341ce80c3018e46e44bd818109ca1852063c0c3005a062c03f40c380fe00b418a83df255e1bd437880c7019a10248e291bd018600b403f80cd23c2031c04d831500de46cc1ef86f10dea0f8c20481ef01c613b41ce80bf1bda071c73d40cd818e01fc016831507c60e741c683df07ca4abc8dc861508d206042768e8c818f01fc016831507c60e7495780bf12f647e427791b908e100b603f86ef018e027c0169195031e00dc25c80e1108100b6063809f019a02fc06080c900fe00b43778e051c120a7c703831107be0f8c15c83e5071a00e418784b8853f03340168e091c0a031c03f800d017e0304064807f0632139c1ef83e30cf60f941c686810f05031e06380cd00fe0a7c006446b90861d62234c0bf005a1c4c934864524d90a7e03f9195063221020c0c6ef0136063c08391b30322465405f8181252a071c71641819bca06f46fd40c7819a02fc06080c900fe00b40318e051c12031c04e919906220ae415d83df07c6080c8e740c7805a384c05f80c1019201fc2778e0706320f7c1f183e5071a1e0c06386810f2219ec33b881d09d617d43f78e1526e63842062c4ed246d02fe03f80c5017e06040c5c4b323c1060603f80c50f1202fc18a83e3073a0e341ef83e5255e027c37791b90c1646cc0c785270c2a064408384e71cda0bfc74640bf818a027c37780bf031e00dc25c80e108d502fe06280cd00fe00b47028e0905ea02fc00640c58f1201fc0c0831507c60e741ef92af0dea1bc42d5860f236606440c591e1081247148de862b018a030e8bb80c2818b031403f802d0e26374c72e8db908d239e40208159053e1224952462b9bda0bcc6f5418b8dde183c04d818f020e46cc0c8807f07c60e341ef83e5005a1c4c03986f52372062c94b8e6d036a0a9414f80bb13a9183e03f83df005a1c4c2778e0705e60a9414f8e092372183c33d91870692231a307ce151c02378c35686f10d6e13b42758e170a8e16e496d8e108b5701fc0c0831507be01bc03186f50dde1bc4305809b2366063c0838527081207bc07184cd0b56033c04a80971b6116ae03f831507c60e34031874b10b21d7c2d592a7027916ae016913e8a4f1bbc04d818f020e46cc0c8807f062a0f8c1ce838d07be0f94957806f00c646e430a818b1cda035c2668095236a033c6e58041235d060603f86b90d5a060429391950fe20eac965452781e203bc03f802d251238020c0c07f0d721ab40c082f107c6182c8ca83aa830301fc0c0924508d74654420807e830303340168e091c2638140c084cf1c2906060168e13012e01fc03180cf239a1d2c2778e0710b20c643c6923f07c5033603f802d0d721ab418583e31b4a0eaa03fc02d00c61bbc235807f1c1a39cc8e8809b232a063c3f88035006e041c0668e93228a12e474880e1099a139c2728d4305724ca47468e97012a071c4b480ce819b00b403f91d11c1a375c0ac846b0fe249e43898097019a) (q (ReplayFast.packedGroup 6 0x102c22c848308f6415a30ac09505ee12ac0c7907f041a18540aa866b10b21e5c1578717876240c2335c7331e063f1c315c0f11be5185610682f700da052c01181070c1e40c2309c20d00ce02543cb879510b221ac38a87330f1a1d2400e807b244e033c22c84830bea133423d90388c1f03f404c83af032202f4305c1fb080e07e22b6c709227912ae84f818f20fe12ac847456b8cb20b9a255c2f7012a0834255856d0c163cfc80f82bf05561e5443587a90ad5182e10682f71ed6412c07582bf032a02541d882af0f3620743a183af000a02922b5c2f70ad515b6818820d012a0bdc1d882af0ada0ebc2d5c10b1f8d15b607d81911a8a0aec3ca886b0f520bdc825856b81ea0f9c19644ab841a025417b806d0202059c0a58107095615ac79f8f9f01d60afc02382ab0f2a1e6c435881d0f521d0c19680a507ca1c7a2b5c20d05ee0ebc7b581991f8d154e15f82bd1ea112ae03681670296041c10682f70956064481883af812a07041d883af02f912ae080912b224a351438483bb080112a69008794880f1c241dd9108831f42ac0c7902b20ee422c7fb809303820ec4180820d071e101c157418fa0fe063c84744818cb2130a0c7d031041a025417b83b1055e1e5c42c878d00ce0bdc0c7919688e316140ef44358b6a07ea203c79510d61f2c1eb43ff80e212021d7c2af061f4a443b842698602019c0e092f3232e1e3442c87cc839f101c37c83fe831f41fc0a1c38f1ffd031e3e88800817f21a43b5403d807a3a12051c2f501d6465c15f928a807b00f40518e81007a02fc061809702e21ae4356919507521c4c37886f50802165c25480c7255e09f472c81431cb239c471281c500ca03d41f391df2325050e04b91951bca37b421a83e7061d031e01e86b90d5a46541d486f1017e1bd420080c3075e0a2c8ca81710e264e7406382690b2e12a40e7806b01361bd437786b90d6a1bcc8d9818f006a041c0da838501f602ec12b85eb0886023c0aa8def038a04f48fd8142880b024407582c3009202921d7c6f10dea10148ca86b90d5a0ebc04b81710e26165c25484ab232a09a49ce843501361bbc0c7810708e2387c70e8dcb071e0814026852784c212ce00e92870f2111c68d98191038a4e748ca826908e203d41f380cf23261d1c15d886925021ddc0ee81571b9a0af46e8447184d239246e98e37259e08148d68180886b46546f28ded1bce06ec07a83e723260aec15e92811bd50c3e9578069128237d429387ac8287025c0a180cf1cf203d471541818212055c09e40bf805a02fc1408d98817f00f405f80a3a38a028a063c30f1bdd030e0168d98817f00b40c080c7007a030c1438103017d073e04d86f50dde489205fc6f50de2100c01e91950d721ab41d780bf1d0a1ad435c82230b2e01ac8ca826902e21c4c04d86f3012e12a42558e5f1bde071418784c70986014c725820d232e1e4440e874f0e3a202c2388155011e120c21a803b020e00740e78dcb009a38720e7c1cf1d0d11c63a78763019e04f40848dcb01ee3772187c38f1c9509a603280671bd1030e0b88713232a026c0168d931b42363c6c580670602025c0dd838f018636a426d86451b2a4a0495592bd057636446c480e9009201fa061c09700ce00b41868da30186133c067874b10b21e3418782690406083415c8d94861f0c3401685f50cee1a346d3403d9c163a0401e92af0dea1bcc2a9856b07620c3c142827d05ce3a1423884b31cfa3a346518e8689670c5c93a447187621bbc7388e890ae62cb415e8e38861f15ac1d88553007a4abc01684b308e247c40168d970dea1bbc3798d9105ce0c3a238c02d08e24452259c02d1b2e368437886f31b521a6c259456ba6a600f22a9d333007915460168da68a4f13ac309403d9c1600f474044ef862619fa01ec03d1d0912e60678683231d12ce0168d951b460ec43228c9a88e713a430f4337858603ac8c9430f857a2cb201ec03d0ae21c5a131c06704c50aa627586b50d5a1bc4379869f096505e60358178853f1d3406741798aa615440474143899e033c07c80f71c450336074924e807b00f4063d2bd0145031600e93470e7d028e37984c680ff4aec054403d8d6a1ab401e807f265e07040df92511d2639347308e8d1be22bdc322861f1d2221442fc8179192901fe0518e0d038a344c03f8de2814707040df92511be201fe57b80c4807b47b4016807f018e4cbc066830f03021ae435683af076200f47298df7071e2ffa01ec3b108aa1ae435683af017e1bbc14f8103007a15c463f87ad0c8a0e3c72d403d87621bbc47c88fb17e22fe425485730f5a191425581111cb63af49be820d0b4e14949cb81430ec21d7c42188590e321e643b7801d055205f401e80a30576064405e8dc6861f00b40c086ad018e1ad430f80cd265e1ae403f83af07620c3c7298df71d66494c1c78bf6861f0334063932f0d721ab403f83af07620a7c18786ad0d6a187c725838f1bea37fc3d6938e861f2fe4322828d1d7d0a7e0168d931b164f046d440cd818e4cbc35c86ad00fe0ebc05f802d0dde36547308e671c8e37ac0338111071e033422a829f09d2169c29281430ec2210c3c782871c6a0814130429f8dde4d0c61940cd8dde1ad43568e650c3e38f42b88c2c818f1ae4356807f075e00b418680c71c1a384c6c6806b02060334275829e819b) (ReplayFast.packedGroup 6 0xb8617182e10df90ba63d291b6819f08d407a81cb20fe083406788410e9605540b582e91ffd1d2e029808f046a03d40db81cb20fe083403382f3012a1d2c8e992c905560aec05e81af0df6130c25090cc8e97014c04790c909a2126485f42e9a3921d2a11ac23505d241fc078820d05e63dac15f82ab25921d0c3dd455380ee00fc7b54411841a4704130838d07b5102e2c2817e846b412c174907f019e10440aa80fd01e200b4039820d00ce0bcc04a83c71f8e042c0ac8fff046a419c41b840b040216a42da85b72192432c37e81c309a613043d2881d216d102e02c8837012a0f941fc840b0dfa0aec32a8553106a0e841cc814d070a14dc421d13104ad20ae90a807a903b200c3ee4791882e11ea208c41100b203f410682f31f8e042c31580410e5e1cc492c91a505561e1e15d80bd0b8b06440964553829620d432a84c3083b17a414b4411a0ce03c417982bd10390c3e2db86fc85d341fc208830f041a0bcc20e82e889370c6433e441d90560bcc2a98f6b083a419a208d04b0f22126c7814235841a019c1798095057a204c02687af05561e5c3c392630e2a08dc11a82610b8a0d6436683eb0faa209c42a84110bb1126e83f882b01fa0554029808f0522126c2508843057a419a421c20d00ce0bcc04a82ab0f2e3f1c83390bf216e042c0268842908b1034233430f81d63daa174cec9057e0aac96487431d920c3c76c804701490b9617486fb05c9210e2068714908302541f2840b057649bc41ec3bd035d1e463c88f02906f016407e82e1106306ac05e47918f220af44184835806a045c1c282569063419c415c28b21991d2e3a691ab0e951e4683f820d05e60aac3cb87570f223f1c08590cd10560a2c833482b809a04b23c8c19b1f8d1aae3c886aa90530f941ed4823a42a4baa410d21500ed207e0db819300820ab2238c0770e5e1cd405f875908e205fa40ec20700860aac9bd80769037010438fc71f00ed1fd615f82f3012a1fd4003840a902f1d5c0964813812a0af4103840a9017469c03b441d8092081c15592c90e86202a20dc41d08361b02408c1c30f490eb60cc83ac901b03ac02482c30fe9202e0ce80a490031cc492580a68fff053438bc6db074d0eb608583ae819f41fc01e80cf071a1c5c853902b21160bf41d8820d055e1e5c9318260874b0e9435983ac8e2f1c5c84747f984ce1fde91884668e2f41fc17a803d019e0e34106874d0f162d6415787172155003e04b800e88170bcc20547f58122480a051c09101450cde048833680ff024403f47f380ce466a3f8c0671aed1cb6364872c8fd7135c63147e580d247d21d7c2fd075d1f8604a929e8fbb03cc9df47db89a64b4a3e8c2f725a906060dc81808553038415447cd83724cd23ddc09127051ebe17d8d0480f7018c03d407780c601da03ec06300f901e6031807882fb024c0be426180ce0982054c091015102b604880ac85570254155417f812605fa0c2c0930309119e0348466814b024405244af812e12ba232c06908c911b6034846c84cb019c132426780ce099a09fc065027d05060328140827b019409e44ad812e12b2053c091014d02ae04880aa855f025415741838126060a3d6c86110511e7e436879e8eeb21b43ba471590b21c523c3c8590f0d1d5e42c87568f4b21a4989470d90d21c323d1c8690fed1e763ee87da8f371f743dd47958fba1e923c9c82310411e4641188108f1b208c3fa4789909e20f23c2c84f10691e0e42787f28efb213c415472190de1c823b8c86f106d1db643788308ed71f4442347638fa2207a3b0c7d110191d7e3e887e48eb72074422475990861df2388c86b0e211d5643587e08e9f21ac3c246ab90ae1aaa390c8530d55162e409858a803b1c8400e471d8e3a007238cc71900391c5638a801c8e231c4400e470d8e1a0072156c0ef00c60ab23a6c0671c811d2e0888065238d1d2604e914885a7027416942b1813a0ac213cc06f04f10ae604e82b88567027415942b5813a0ad215bc09d056d15f6377857c8aff1bbc2bf45818dde16022bdc6ef0af511ee038847a829701b40a5415180da05420a9c06d02a5023e035808e817b026405e414f80da053a0a6c06d0299062604d8188831b026c0c645838dde160a23ec07108f911fe038847e88f301c423c473d883e44ba399c057224519ae03790fa8c2700b46d144ab805a367a22fc02d1b39033e06790aa88171e4c155418f81ea042c0ae819300821cf2067c18f0956102c067909e855b4aa403b40cfa11e0bdc0368095019e3e7c8128ee51e7e0104033820d01e20afc15587970f2a1e6c42c886b103a1ccc3c687a90e8618ac8cb832d014a055409083d1029600dc30940cf812a0bdc03681c107620ab410682af0f2e2164067814b02aa19aa067c2f7012a0ec410682af0f2a21ac3a4879710b21e34399871500ce070401b8107075e0c3c07880cf244e13342fa874b0332010400e807b08be120c23d8f788e9717d42668f27007e007403d845f090611ec7ea430f9db2066476442ad812a3d6c7dc82bf02160664156830f02f9102e84f840b211d1d1e38586fc8e7b37cc38fc73110d61d540964615909e1e8a205c4ab031e185483f903100da3f1c17b8095041a0ec4157879510d61d243cb88590f1a1ccc38a81c100ce042c1d781931dd203c402080cf244e007403d84cd0bea))) (q (ReplayFast.packedGroup 6 0xa8c48648a79c8a22547308e5f0d920eb445388b50b0e25c438486fd07720eb4476809f01321324214844d1cce25d245ac8951cbe229c2c38e311cc20eb406d8033004225c445a81f510fa15242ab896112aa11e46f481391ffa3b7c2449000916b1bec37b80d907c6100a453c3ad114e027c04e809b116a0a8c8138571211d399e1178e149ccb3ce416090209cc707d42044e618b120eb472f8585114d397e04c809b077a06ca71ac099013638d2467c24d0bd923367d58f99032a3c8244ac3ad119a161c2c288951c86233a72ec1fb03aa406272dc85d0f661f4a72cc6512639395e2ed8e558efa1eda71ec3bb013202741a48e3c9ca70d64093837a9ca3026404d81b29c870ef404c809b1c85393e48483ad0b0a240a726c4db0cdb19b43ad91d28f6b1ed49424e4990ba1ecc9424e478b7e176a4a8c2a3013a2544723819503323e9a723c9510132027478e81931e89391606c809f07c600f2721c1f3036129c63678a709c8326041d6c09f01360eb271fc6010d8138f632982ea92a3026404e809b1e6a40540cf8f94922b24541e489509c5f026404d8e2d9c5a38ba395c6c90e5538b67168fad03323d2a717ce2f20351cae1c986e50e56219a454c5870b0a22a271bc5170b0138d61de81eb036138ce04c809b036138c6017814b0a9e054a6e6c3bb1b9938be7cd819f1e7538b60c981951e4538ae35086a50a55088610f82210d8138a62da85a49c4f019c102870c90d7105c4354e239b924f22710c09709b21e9270fc4eb08fd3876824909d21520c2c1edc3f507b5386602a808e9c2f16fc8864e158bc2383e88586e29c1b16fc2ef4e0b8e4e218a704cd892205380e2de85c31881258e4b184649c030bd417c8fba9bff15cc2564dfb85e60bd47a94817902e1cfa6fcc03f014d37de32a85ea9beb04240888f1a9be7046c8bd4def8e221cc26f6c06525f537ae02e803a9bd304040b6808e9bcf173c36c86c089530bcc19684a9253537961798207057a0aaa6f1c6830669378608a81529bbf14e46eec4e908fd36fe2718dbe9bb70da46ecc3c10709375e2da857c9ba702ec0da4dd18b7a176a6e7c76d104937361a184089b971c0c37e4dc98a2e15f26e3c6ff10d1370e276867c9b7f107c23d4dbd8bb21eb441d4db98dfe1bf26dac79b06f136ce28885229b63024404a8d769b5f14446d6c44d0a4536ae36d83a89b531c1437e4da787721bf26d2c369070d368e1dc83849b4311342f84d9f83e6100a6cec5cd0075366e37d86f90d293666383834f0811365e18883de9b2b1d544024d9390ba1b926c8c7070df9363e21485d89b1b17342e5803a9b1714442bd464b812e02543254d898fae0faa0f8c1f101c535de19382c69a8b1e541644d4386b60eda69bc2130565344e04b80951935344642f883a9a0b0d0c2004ca390be1b9264dc5bf0c9931be18883e298c7025c26d87a4985b026407e80e2983b1bec2614bff882e124c23c4b2da4ba4f2257bd24b0fd127562338e3b00f525fe023806501d225dc0c0897ba3ba1cea4bbc19f014925a6022848708ce258e71d80788b3b167428b857a91f304540c4484f8cb213223ccc0d701aa19ea307c11b031115160e2838f02790f5620b8545109d0ebe076804b0151050e0c491b1023a15ea065c0cb211d033e397807a8197033c47c814301950eb6288858082873f1c0ae904a819f40c406780cb20fe050c47c42af8ba61b020a1d1b9041a42ac1d68155005a42ac0a1820d020a07e40c883ae8287083417d83b1055e1e643e781c107ca0f541c681431f8e052c08580230c1d23ee16e86fc8b571bec263442388461084360447187820e0a065c0cb11f203cc86443fd87fa0fec37e44118882023a065c0cb211d05ce1b48382819741fc06788f902e640c423881b70616032c2088f4f007e01dc39791c1270e1d32208c0cb06160bec1fa8410819711c48dc80ff0132070c0db80cb06160bec2d5905b00da21b411a84e920ba416482b85f909121f944d4486b892a11ea2a9c4d30f491046208872f0aa511c68dc904b08e23f1a0b9c1732061200601f848b0f23200403c43ad875a3daa0b9c8f920fe1e440e082fb041a3f44085804100ee1cbc3989259234a0abc0b9812c8f2341fc47c82fb041a21ac3c882af07623dcc01f80770e62492c47d8fd08f230bec04a80670f2e2d6490a9263257201dc97589a9099a011401f848308b617d47bb87911ef121ae067907f11f221ac855468f861a0d54328868f0df911c60858041032611c2435c2fb041a025403383b110d60abc0c8879716b219a490a926325724b9c03b92eb13521334022848308b617d4837879120e123ee0cc80a6875b0eb47e348f9819e21be4378f02918f47748db45ab836e06fc7f143af8b560eba437c28d219921b603680e290d721ac3978077000a001c1d7486b87620bf405f925910d6005c157486b876207040be48698ca21bf2430c40d08c9033e067909e90b3053401b847890af029c9258778819f033c847449b89da126a429c3a107321b0211ac3192251033e818907f041a0bd406782bf05564b243a180eb046a065405540cf819e40c20c7d31f09fd033e7b5823520fe033c0c78f0290a348840ef484f89d211e20c7c18f1f8d033e07d80ce908f02fc0bf4841900201da40ec35b07651d2e1bc87b30faa0fa2171c0d507bd) (q (ReplayFast.packedGroup 6 0x3a3c0c4819300e240ba428c1b910a13e562bc84c6901f1b1c407852a9f1306e40778850904320843bd4f798b5a13e27b9c19f1ee53dde069801f05aa02f2106c095041a1c427b9c0e9014d229e453873a9edf10a46d94f61808e03a47594f53889a17ac7a8c6bb0a453d3e2b28f4d8a1e148a75fc09100c20bd40758ebf23253ae6038806b1d723c027a5c1891dc53d1617a82fb1ded21460ad885100ed3cfe39780769e7b17242f54f3b90c61b9a391c7230a053c9e10282609e470a8c87e48839106123278ec58f12dd3ad676a8eb51f893c6e32c83549dd308bc1bf8ee59caa17824d4c2fb13513b6632986fc9d7f0374035802b05760acc75f8ec1057a3b0a764c6c91b7736ec8ab4ebf857e0b0c7764ebda09a12248244ebb90a24b9a75cceff090a3c1275bc07100d63c02747ce8f00e23f12747ce8f1d6b12247e44e8f80d63b52730c6e10e42216a008c7ed247644dc9218011027d22e62e485ec91071e3443240cd812603323c3c589117118763d9837e8c33187435786188e6f43042e2c487217113e6038820b1f8a01c4105806b1e02430c0368ffd00de41f427c84f702b201040848eb50e5e1cc439b91dd249646948f2854521523adc7b48787110605bc2e28e609107082c03580711e0201b47fe815909063a3c44185648f0f01b40388ffd021201ac780804102b201bc83e80d3003e427417a878706613ade03580711e02010401580a70f7606440cf82bb20920b4c730908d057e427275ac06b00e23c04020806d1ffa056403b4eb3833e205a758c1910e3d3abe757901d03323d32757c19f03263cf272dc5bf130126be7478564932f16fc445c9810dcd220e2458e8f11161b9c42e88271105221e2878dac9107143c291844d110617642df88869293196405d84ca926f081473d420b891201ac1058f08916f104c256488987960eca43ac7b306f113c62de85d888db396c3734415845e1782105c485091213c427c80d300de01b403580610052007c0618ef31dbe3bfc76a89d510ea082c38389490ca21bf41dd83bd017a06247638ee3008e066405381bf2575082e244848500d63bfc4ea887500da3b7c76a810909e213dc2418e8f00c226bc373844d10ba190c4cb88270bea22242b285250bb217841058415009a007495f846c911301b4035816f03d6162445b487580d601b476f8ed502123c1c0378ef309e213e427b8e8f00c23ab443a89af126e2224373816f10ce072c3ce83eb038a0e3c18091e290eb3ab4037806b1de6252443a4ead81a605541008e9090eb01ac0368edf1daa04240698ead0a4a153c43a820103723b9a756c0df0b49205e40b80a693ab01ac04880971d8e12f478148759bda21d42a7887092930c0c17a8f0b0d1a3bea487ceab1e01241e4878906926f24dc27b8948803701ac78440078036001c4ea4e9b8c9e17aa748c06d00d63a6a747ce8f01be15342ae85a512b63a4403584891e0d243e27b890e9d57122424590b49d531cbc3fe84649d4f1b544624ea58912430a751c6570df91d2e1ac874a92d310344b44ea1914a3742747c0df1d1e434274dce991d363b54036806b1d3b055c76f4e9b80da3a640358ee69d333a640ad815d1f113a667d581591fc13a5e0ac90009d2b034c10083bd03f53a4e783900302b23f2a748c07121853a3e2a685a49d1b007c01586550cb2095a6e9c3c31ba53a163d9837a9d0301c40378e7f8b92186a73ec7350fda1224232800900f139ee17a87f28fcb1f941314e79837e07048af4e77a2ba0faa73ac6bb0d7e088a739c54102d60532738c2051cdf0c0c131482b89fe20ac4034e6d80a603ec047447ba26611ea735c4eb08f539a618a93c69ccf035c06a867e9cc304141fa8e5d8b6a07fa2bbc57722f5393e0e4830507ad391603281c723a51a7621386c08d331a6437b869c8b3b12d42ce4e4183b636266c486e6965b2cb42634dbd8ee21ec26dac4a70c8d260642e88270bb125c628786db0d8125962df85d88c4b172431249618b7e36f4323491d86da0e22225c3c30cb202ec17544398872112c01d491ba0e641fc322908691971b44462c7030dd922d62df85db114b36d44174895912a032a450c099013a195c12982ec912b026404e8343048a0b92448c2450715032e0658895123a390c4508587112122562c28891875a246a43dd0951ee20afc85240cb8196156406588951c82390c2c388ba81972254065898b075a16144c046258c4a17aa1d8c2c31ec1032e44880cb10f60ef406d8099013a026c1d6854d0362232c2cf8f6f206a424c1d882bf215e0fd4851487b819622441d6854d114a036c04d89610b3e2312065c09f013616342bf88911cbe39144b88703116a027c04d809d019615cc068809b0a9a15844b288a51cba21ea722c0d1013a026c4b8854d0ac2232c4b288a510f607ec151817703aa40524b8c54d12c1224644889038b1a240c45ec09f013615fa453c2fb0f49224645e88a7077a14943818e3101b603641f185a5080607ac44848b581b200c413c88b512ab1b443764891813a026c81a90af0762224409c8ff2917b149406d809b075a167c4819035130e05dc45e4903930e163c4c948ed88261c6a462c177206922d606c80310c5e09e2453ce4f114e390c44e8177116a2312453c3ad1205225644a8e5f114e22741d6890302ee22d604e809b204e) (ReplayFast.packedGroup 6 0x3ac3fa47eb81e61faa438c09910e13846024925a9c0f03b40534977808e25da702c6510d3d20060768800903f057440f47e185fa1f823edc0f70fb51f4607a87d08d23133c34843ed81fe0fb26d3c0471ee5260608a8e72830301940c047bb81ce1eea459c0930dde025c70991451c22025470392af1c0a4d9c70d86b50d5a2602450c3110561224e1df88a0907f024404a88b3112620fc4564d9580b2095a6a2c4190a45247e4d7891e800f17e400349d58c7e12924d7c093012a350a4c0c5f90c3e269a4b5c4e90a722ffa499c22f059120fe689822f1a8a20fa418c0fd1061241e35e861a91d31a2470586e68fcb1afc1d54007800e1f92453c6cb0d8e35fa451c6db0db211f243cc4891e3515de683865d1a15047608e857690e301ac07d823490a308141808260905314442be47498d82106c39bc5d100751a4e383869a8d23103c25646778c1239aa10cc2190e9119d61e1862b8e0a3b621cdc09f00da0e8c1cd821b0d82109c01d4545842209e227cc67501c219da250c74f0f150fb6168830f80b602f2166c42f1b2a13fa14fc0570942023a12dc1fb0ada07e2106c6c50b7a2604371420b8bf239ba097c19f1f3d03762be93c881a71e2c13040c58342077a030d19f04c500ae2bc818c805306e407a8dec803f024404b8f5a80373a3c014806b09f201b400d8edf09123a5a00dce8f00523a440aa84f9090601ac0ac8eb9003614942948f070b6a26ba00dc25b00d600a474781591d22055406184f901a601bc78284d10036007c75681f90b6e16d478381c713aa00ac37e8851051d00ae0c8806f00d63bcc06e8061005606ac1e18ec7056603b405388a71df1007e037806b00523a3c0ac8ef31e0a006c778820504b6007c1f2806b00523a3c0ac80c302aa3a44782801b09f213440378ef30b6a07cc7838fa7038e3b1c06283fd1d7e3bea062c6fb07161524451812711d1007e0148e8f02b227540848e9102aa13e4069806b00c207ec0c8801f098212ec7638f0301da029c20980c4803f00a40aa8e911d2a01ac061812e803701ac0148e8f02b2082c763809104b601bc7798e910396055427c80d300c21344076801b1d5a07e42da85490ab20644783893312d6029c0e386e70e76219c3d2879d05ea0c041f6401b80523a3c0ac801b0bd201ac1058ec701da13e412d806f1de6042406e802b07ca007c32c84bb05663c0c1448ef91e8a104c1068efb057e1ea4196401f80d600a474881550186007c74a812f9b2204ba00fc01f005616dc2b68da704ad04be037806b00523a3c0ac8ef31d220554061806d1d2a1bf41fc812e841701bc03580291d1e05647798e9102aa030c069806d0415096e037806b00523a3c0ac8ef31d22055406180d300da011c027804d1d8e3bfc778820b906e130437e8f050b6e08041fc8707025f0e9477e838f120d00a627c8e8f00da01ac0978edf02123c1424284d100363bfc10581c70a520a7c77d82cd00d604bc747806d1dbe042478284f909a2121477f820b038e14a414f8efb04b61d748d2802900d601b476f810900de3bcc069812d03220c3c0ff81fb07ea153c1d28efd071e23fa187c5490ab621e216ec55b03f10a7e035806d1dbe01bc77982f501f227546f6420b805204bc03584f904163c1212dc029025e01ac27c8f051d1e01b476f81091036082e78385b50416263a014c12f00d63c1400d84f909a23a3c0368edf021201bc77980dd00c205bc7738871037203dc7bc802923fe15140c0813f1dfa0e3422b825b053e1d6441481e484b721c4035806d1dbe04240378ef300c20bd412d8efb0e2a0b3602682891de100a6035806d1dbe06e4014877b03be06440c98f4a841b0244037806b1de60374030802b24961c4410682051df23bc415982bb059a02a40758efa825f13e424490d3025e03c427c8489214204bc07780e709f2122403580c301a601c400f8f6d1d7a0c3c34886930dfa0b74418430f80e213e42448737025e039c7b680ef1d7a01ac06180dd01a613041fe835501760b741879120825f3a3c02080770e6218ac0978e8f09f212249258041005212f47b680a7032206640c49032825f3a3c27c848900da4004084806f21021cc48d2872f0082018486480970826389c1069069212204b4097819106ea3ddc74684c690ff095c1474873a1b2432c32290929037071c294813e8c5713e424485c489f33a3c03680711ffa3adc0ac8041218203cc79f8eb71d1e01b40388ffd02b2042440d90c101e613e42da90c3038e134c43983c70396477409e838d1c3a01c4037907d00d60184015831d05ea3ac227cceb700e23a3c0368ffd02b24304079810900de41f40358061005613e486181c709a621cc43f909d05ea18ac3978eb18f4a0254048908d1ed20a3c16a82d290ff3adc747806d00e23ff40ac81090082206c86080f309f2430c0e384d310e6034c1fa8eb103fd21ce03680711ffa01bc83e8061074a42a4180838f10e6478a3ebc7d70dcd13e675b8e8f00da01c47fe8159103643042c684f910fe037c2a78e289f4f034c00f81f903f602f4260856c9f3f0b0c0524f9b838e04f27ccc32707dd3c6e876848b21e5214606e80d30ca23c6a40dc07120923e6475b80ef1d1e0104038806d10363de44288ffc9ef316a47bc481b9f323adc747806d00e24034084815d01de206a7ccc0290322)))) (q (q (ReplayFast.packedGroup 6 0xae26e4c3691bcd0b1615182c48b3316646e452d5a0da3dc416090949d3b3a647738e9d1da936f66de8648a5a7117469952d1857a0fa2967c43f0a26148a75cc6d71d714b361718200a1131be40da43b1a1120ec483052ad813e4ab2963c3c9172949660c39258a58b0c1c15a52bd85460eca703c04b1c0d4ace10982b6a56304540a552ad883200ea954c109027d4a9e1a482eea54b0c4415c52a1a79600f294fc5230a921ac435f85152202156c108929b829a0eaa8e2d1c50b014a6618c867ea5134a245c05297994a0f2462a47ff8ffe0e9275ecebd1dcd39ae7358698a52b1b6493d86c0a5270f2464f5291808201e2946c3ab2517046436052899b0a0a8c65252878a6614ec898528386d60db401d527f878210fc78e527b86de49ea93ec5430a6e1b0293dc371007549e633f86989e3b24741c4836b007526164c78f1d130949de36d851b06e21b020a3c6db028d49d605d84c6a4e71afc1d3527187922862936ca3d24d3163c51c52678daa4982932c0d7040149861b883a6a4bb07a4071525b840206b292cc51f0af9495e3628d2aa1f708bc87d4ee59dca0de292acca7180204e450d52539816288c09c8cbaa4a31b24629524f9bc206ba924c29b24911c8e3418722a493129c326524781aa0f82920c4c1036548fe13583aaa47b105c23e52378b7e191a919c2971c320a42918c85f0d4e3cea917d211070548b6214820c9d2f197474b51fba51e140a165d1fb059548ae06b85a6a4531b1c69352278e0e0d0420452258dae1b0439bc5cf0e6d487e3288441098547362e891cca43b144c909521b9a7600ea845c7610f013cee79d85da8f8319443e04e0d8e0e422a452c8a51c19486619390ff0b5e0fba90bd101242710ec29152118476092c01d446f8db209cc2e7846f0c35483e32884caa41b14646f3520ba51e13fa904c7a30e753cee3be8f3aa217442c373520781f21a0c17c91909cc31b24730510ba216391a462c4a7193518a636886291189481605b81b4a3e708bc8f95203864e471a900c5bf0c9147ee3ca882ea3f30d648fbc22f11691f9e3f38688a3eb16145d647678f661d9a34ec4e70d3a4f2200ec763003947ce1ac8ea0a3e3108c1ff51ef81ae16923ecc7270fb147b6276859ea3c3129c26151df894e10a426151d78a12163c8a651d1864e1a1a8e7c637118921263b68848a39b09b430d51cb840e1c543cb929aa39317242f750158c9e40528e3c1db07dd39ee2fc8e7aa38b13942d251c3a792131a8dec6c90d8a312a8ddc14d074946e62e1865d0c9146de36486c7171146d65e9858f179938ce06882011c6546be06b859ea35b1b243638c02a35713dc87f51a9835e06cc07e8200a34f0c9c1f451a3860e0aca8d0c24f0bdd466e36386c9183d465e36c82730b92189c30b51958a0e148a7adc6d91eb5463e1ac927ea31b186c30b918b89d611e28c4c6550c49461e32a844d1db145de31786eca2d718bc4655163a4de12925bac20d16e9457e093837ea2bb1b24627474b864e08bc3a54fc79f8e0dfa69cc22f1c2a105435188a495b334e42c48ad89a7334e42c38ae2a2b32c9472989dea29331047298a4ca2831624550513f95fe44f62c48d5e9a7f16245474d3b8db217443604ae79a7e16146ab4adb95b634ec2c38ae695b716142c48adaa25f16145ec512b816e2f4622784ca979f2f442c28bd4950b2a145438587179d2a162c28589150930ae61a858518552afe2c28adc957b2af42c28abe8f5b1eb42efd10d0bbd44a62e6823d0bd9448e32785c90c4217aa890c5c32139446636b86c0a22b09b42e88222a21b10a429150fb9cae0dfa876ca7f0b122eba49bc0f5126d433636c8748a197144485cc05d0a451f0638387c08e4b1c943714e0f9c1e259282cc31d20b1427e0f581b48c7718ec84f4ad98b0a2b62730c3591cc142de5948b550272278a85ac0fd0179429e83b8ffea13f0d3c34c509d88ba1b9443187850bf542462de86c522191b361ac86cd0e4136761a8869e88a317cc2f684511b39423e32d8f4b0d35422e1a78400a0ef4acc34f50718c6a1a7a837d2c50d3d419e36c83aaa0bb08bc7fbcff72205415e37f9056a0b70d3c349505983960fba0c5c351031527b60eb81d313d9415e36a9162a073196c34d502b845e40961ac83788d3b109434e502184f61a6280dc3592035407e18e82e6a03b109c2e9501b844a0de280ac5c90c4217b2806c4e70d353ffe273867e9fef0d6493e4ff386321a6a4a7c3e7129d3f8e3e9837b06b22fd27eac1d703a628fa7e8c6e710ba1ecc3e9837b06b22fe230ec61d0dc93f1e8b586e69a8b027c6a2803a9cdf39bc5604fbb83ae27227dcc44f0a453eb61dd8dca9f4f0f247044f9f8036256a7bcc035006e0ae47bbc0e127913dce0b88d429eb709cc1d34f4b863a0fba7a2d2ad0dc93cfe3b888489d7f1c1475f4f3d8b861b1473046258886189278dc1150319217e93e86e6907720ec42f86e69db3188c79e4ebf868e1a6a3ebc7d707dd187630e885c9d73146c3604e9f81f23a7a75bc7050b713ac627386929d5b350c8ac92849d2f11742fd4e958c4e17b2748c05d0995111622284ca9d1f18d42f64e8d849217ca73ed1bb05dd39be0ea8a1e9c3b076c4dc4345868a0bba70dc6c9172920ae079882a8147019c051412f81ea04ba709c0f31cf9378e07c8de28feb) (q (ReplayFast.packedGroup 6 0x3b6c76e84d100d202441f285a90372078c3bc87770f02492c3d287610a06029c055804906423b3c1448ed29bf7028496e8aca9beb1e044bbc76109fd1fde2f485ce865b4bc419647f1904207923bfc41309ae119a300c03f00f116ae2448f8a89733e747d084891d9910461b083b483032c4c3e98b3481470acc768401783963a72002c1cb0e120f942d4841101f6040c2dc896b0a9214842ad8005269a05440a6838d06e200d40838409039e1bd41dc83bb07420e74169922b251a159c2c0806b0522178c80e85f50c02060400b85ab0146409c17984b88b5706dc81381b7019212e615f832d0f561ea4931924b135225dc7c940179bf612a400b81b71e7112a604a80931e69005e00b8f5f1efe3df426887f0802f12a43f88f5d1eb201a400b44a989aa137c7bd418183023cdc7b28f671eaa024c0db84df06061fc20c0d029036e028e0ca81e302fe46fc3bc406b8bca173a00bc2f90971002e10382bd095100160e587090822156c07d92dd0a4215642a485b9020603542d48409039e1bec37a83b91f2a001400587f707c60dc408f400b87ca3ccc0dc93571bea07948fe877b0efe1d5c8f2801700163c7c7948de31e55002e0c9800a802f3d0479b8de31e85002e4e689b9025a01347fb40058822040c0e581cf01aa4e1c0488057082203ec0818709039616e44b585570a9214847ca840907761bd437d81cf0ab201ac2d58107002e1fdc3498181000a0864109800b1c02042c7ef400b8016024405141819a8a1604915400582060012051c1b9021204447cb8fa11f4a3e4426a82c3240d001606a83e304d60dbc69d844d0c8600140c081111f45001600b8005012238040cf810b1fb63f740518fd88fef040c06a80d100ae01ac91583e30b021064956927b04d64c1469d83ab09361abc73d45ab80ae104407d81030e12072c2dc85211f2a102437a81cf01ae0354068806b0b5610643fb83e324f6047c86692989cf71a7c14582228fef104407d810303961c2429080570b7225ac7ca85ab012210241dd81cf01aa03440358f8505a6086410187f71fea3f7c7fe900720023fb40db84d11cf538067c68f8b1f0e3e047c78f8309a238040db8fbe8fef02440dc87f71f823f247e28fcf1f6e38042688fbf8bf21fca7c2c41901220f8c93d811f255a09ac7c2806503721fdc7e08fbf1f923f147e782bf09a2481a7c2c0911fe23e347c58f871f023e147c7806909a206dc15f92069fe3067c0238ff51fe2028c7f645ab83961c242d584089f2b072c38484090df64b747ca91b0a3fb06e48fe47f782ae1fda8fed1fd02794d5e0ab8f20a6ab025417982bd232510462ad805708211d7e3af8744a6a719047364ae195c2271c0ed8ac2a6a319a41688222a69f172431185eca69b04540a64a1d820208021ffc4e3083e0ffa4e0ca1d03b6075c4e04a1d943a075455d5349a692334c51381d515914d269a48ae903a629229a4c1db03ae273a74ac5c91d294d1e032806707294d16736828ea68747fc38a850b25514d06529855b1ab14cfe0f583bd1b314cf626785008b9f017412b4383849a17241c186fb0bd911d62e784750c35220e44186e0a6770ee40b95339869e1c1c83853378cd60a42116c22d25094c262df877d0f124c242ed533580ba4ab2999c54f0b494cc62fc90c4a65303e49d8532780c64cfa992c0410216064c077898582fe4b8403c496f89ae104c232495b821606dc0bf4913822a00aa1fcc3f907e61bf20c0cda712f60602447d3270fa901b6036806b26490f2e220919481bf0f2c1f4401b92de4ca400d80df0b4a01b4489895b0abe223c09c9003265e2612489c01b00de01b4489895b07561afc27e532f8a2213f2991c3c926454cb6084850d0a59097e12f85fca657137c102820aa6531ac400d84fd12b54c9e3e29322a64b07ac0b7532386b60ed227ec4410a45033e27e80cea44303bc0ee922100f143be24390eea6431c1c434531b8d0e382e70586e2a63301bc03693178d7a1abc1d5531586b61c82989c35b232a1c82988cef30bf23c02713c0431055033e0218e27019d4c3e24e8522a61b13444154def9bde01ea985c5290f990e461b083c907214c26900822505360b9a983c6571ea217c2982c4ed00720dbc9e485751a7613ba981c221057112ce10284b310a104be023812e9c2713447094de385f2378a97dc15725f54bbe31692eea60302ec42752ff87820e2a97ec3b91b31478e31f87c09b4319546d04e1181d638424bbc0e912ed393604b8e4c9d7701948f14e79836e39e2759c0ef1d75004603280108fef011c759420b8bf21fdc10552fb83724aa24b1c48b008a01e23e6c15b1c26122489b87cd003200144b151a1877e4422891c3bf0df90d061a092270df61a6a83bc2250bc13a3e3278e8ea0df0d6c740c12722d90c361868dc4919f41bc34a446f8b92233a21cc37106de1b6474085c908de10e48d0927a9fff1134327870520ee1a548918fff09854be632786351ea5132604c809f09914bde37c869ea5eb05241d5525b81360264068925aa5e705141d552ef867e19cc34c518d8db209cc8c651e78b96479a974c3bd03e63662972c26b04454b8e3998294a5c346fc39852dd877a07cc0da52db8db2186a93fc45324fd4b66288851522f54b5e06a8200a52f0dc48bd5257a52e33a2453c8a724ad379e17682ef0676) (ReplayFast.packedGroup 6 0x4c928f4c53d02a13b961ad8ee48887110c73d4fef8d8a47a2715c6cb1c5617fa7f3c4e5270502860508f2d1fce0b0c7f753ab884611e29d4c0d503f14e9e3178c5aa74b0f2465a4dff89b237fa754d32909a23aa2476c09711d94e8e06881fea4370a8c8dc4dc986d2372490d53a18776194c7684253877e094c78e4767824e057c3b39156a73f108c23e539da0ae30f29cdcd630ac229229ccd28325421b029cbc58517a50b2e16585daa72b19446d453938792074c70453918a1e144c8c643498e0e194c1a4869ea71f0ee41c5538d83a636229c5c3c3035d4e26373815f0e5221920a3c369028d4e1e69e93858d8e152468a4173877e09140b9538388324f22596c6fb16594e0604f84e501c54dfe37b86fb08014df61d484fca6f740047e481591e094de62c78d30a6ef16142c38ae8a6eb112402f43a98d621afc1d44d9f8e120ef46cf5371a69a159436a83a8a6df0a0c200519181220bcc15f9190842301bc108437d86b608bc79c82a3126606641be536d86b23a029b5c6ef22454da632e8684a48b49141ef5365885241da927d24f02dd38a62728e288f0f1e1c4c75217a42e00ea93ac65924e94d8e35e86af074d3a5632b82491d294d8626981c90f494d7e18c80e29b230ef46c8530581ea4c123b9c19f1019031e084838f0965002626980ed0ae605fc3b991d5018e1d042568009014d154e07b8552a6bb0ee48b345438a6e150c10d535b80b64ab2985c0ef26154d662da8378842308446f55357900e13fa99cc045091601ea994c48900f54c1617c9242908b1344242884486831c1c1a052f18c1219e280cc41720314ad60b4814c8b4f15e42d3437989ca0de2945d1370e6a01f2939c38f04c1388e2738e22a23306f488c5271808a20aa936c4d5060a490a008c01108c9481e013808ea3fb1214430518381e64c9a8c0c10510d93a7e3418e9ea2ab045c945511989a64ad2866c683066140a60dd82f70f49409e04a82fd2485407e0b492c29bd7106c6f54e3f804637a203dc0f300f5109627284248c0f181c71f5019892a19da80bcaf30b0e3502466c653068e3df225cc4b91199401e29f8ff1041a495a7f8cce119320f24625453f988a33741e48c928a6b14fc29a86c09fd32d0c7eecb2907922cda7edca0924e2289a7ecc54505313f3e8818c449e6316f42ff4f2d9e5a0b0415e8f309e5b3cb415f8fe89f5738b47e784b91f553f3e1f384b91f813efe21085229d77042475d4fb39bda00447d7c01908c93ea65c68b1f045e30d263bcc7718520f2465f4f158912121478a4fa58a1e44627d1c273052d3e861268e9488df19542374f978caa3e5a7ced10322aa43f27cbc44d09913e561128e949f270f04728497592ea161c4574f918132027437b86f905d93e3e16082bf1f653d1e822815b1ff13bbe0ac8fc29d8b074c7d48f470332405a476c4d711d93b0e32793389d5f0a8c49447799d5e1de2760cec31dde3b0415e8ec49ddf0afc1608eee920f1acc4834ef781b20f7a776c6d91dd934161dd8d049ddb09cc30d86bd074d3b0e7618eed05863bda228c65508a11a9601c803706e5177e28386a50bbd3e3612292fe9b73194c6dc4f8b877224727c3c44d1ea236827c2c6c71c1d31e601b851d155b06242c04aab955a31e42c48aaa955b161c2c28aac9f072b74660c5891a792af655e85890b0e33027c0c1eb1ba5213e21d84b7109d3dfe25a859b0af509062e682411b413df61df824505cd04961af812506f53dee25392369ecf040470c4f6584b20a3a71ece3d01953d7e08481c7027d21d641388750d4e17721bcc5790b3d05060848140841f081410783789ebb1a9c1bc4e3b9c7625ba7acd1830bb10bd617a82629eab0714954496381e6258a7a1c0ff03693d069368a489e730d6c15183b69e6f4214802838f21613cd61e490fd07d20a6c80f4f2b8b7e3cac37145758a721cf2212c4250aea4f22799c42923293cae42d8e0f08524c4a794c3ab251a25c40a64f25845e48c278fc0f125cd3bae31385c91dc319548c045ed8492195c2f64edd820207ea186c4ed0619316e36a86ec967b2cf466f82a318b53b5e0318ed69db703c407a80f91dd53b5e03280691dc13b4e2d681e2901b0f9c17b880c83631bec0d84ed18dde1bf2767d2a1083200f2705c00b240116ae276817c8973382c25c85aa9d9b13549944ecb8f16492c7084e7b8caa17ca705c19f0b5538061c286f50d8137ee358927288eb1b5c8e684750075001e26f8006933b039c03d48f3837603dc9a5485786260ae2410c27305211aa6354852e8ef33c947d781951f3916ae7a481931e71082e26f820a8973066480c429d9c161a220d1c99d11ae08bc479417d863219ea055c111027d028e1de81b0802f0884159400581460a7407480050346011c2d483e50156156c2a48017269a3b8c0db817c853b03a40d180a3008e16a41f2885703cd02ae2d483e501d2028c02381a302ba20840f340a3839603a4002855b0a92068c38483e50b5216e42ab896b1bf6028c01f80ab02fb215c0f140ab836e06e425c934d0b563e32051c0e9000a068c2a481cb0ab61c242ab8dfb0b7216a40518e011d95028e76d896b1dae134403480e901220f949a692c3097200d408381b703c61de43bb91bf24961e940be80ab05e20aec14e80a29c0303a400281a303961c242dc896b1dae))) (q (ReplayFast.packedGroup 6 0x78298dc65d23a143ce08890f2a5a313442325123807e20aa879c56702fd11c623890ef8d7e148a875c3c925a243f278cc6c50cba4c6a78bc65b23a1263e18e88ff878602ec32c82ee9157030403c401b8a96006a417c3c10f2b148c35f83848f0f194c891401b8aae006a1bec825105e497c3ca879b06f901b61dc8da3271e3c5c8b386bf06da08942ad85610a9e3c64908806d131e1e1c47f86e121d622aa47fc6c70d9223fa875c85d104e44342f048ab8b1222aa78ccda30d7e484a43cc8791e3243bc8794f178772459c44a4f1586223d6243cc8791e2a3c5a873c1d91e8a03c40b24f538caa3d4a84bc65f09e61a12322d0eb21ce191484b530ba1ae431426e90c520a2434c802930b1e1150966a982a31909508e240926ea8434abc173528f8136038a8dad1b517b13d8e9478f6d01f23d8a947c0eb01da42827d9cf71033e414200ac54f011d00467d98015002114ae363852a8153133c27f928f0151404e8808522a01f1b1c70b500ba026402c26c900ea027137426b90128863013c218451d8a3e147401d541989aa1a0c282400b8d8a19748b88d1121224c6c431800b0e4e03e4342477988ba1de2970c95b25c25062777ceef1df922461df8890a83f13040da541d843246641d34af78a3e047a1d7d1fd15ee0eba408c0931021476e078806305f2137c8ed53fba7f62adaa0dc58f19e5392672486e09a2345c468891b8968b2d144eb8b1b16124eec5344f8f9f1e3c82a0cc04101de057403b5417812a0bcc9215239916e48e44b754158e0a1a7c26380ff22dd500e35f85130a2a484423853878d661af430b516f898e0c3c2615071a756187a447c171111d1db622e86cb0df21bec412876d1d0b40e49e14ae384d60a5251dc3470df241c228bc5170a92500a4e1c3c922c1145e28b89c314765054571858922de161c9c34ae38a920f0c57485490a2e0f0c2c28f82957f2b7c2c38d348d470fbc7a287d50d463a1251dc5490a2e0f0c1df8a849387152428b83bf07862a142a789c2911f223c1f549c38a2e0f0c4e18abf0b12270e2a4851707862b8c51d858713852b8e2a483c3024e143c2918ae3089a2b7a571c3c30a92049c287852308521b9c42e882712ca2b8a505caa7024e282aa0ac517078615245555413868e41c2a08c09905c93fce1ef830b1fe538be71788baa80f501c547540f8292047aa06cc830b0e2adaa05c5871549502611c824700754fee9fd8ac8a80f161c5e945178a92145a963c5891525265e9638ba68a2f15341e183bf2802153c28b94050b123224524812708d9145e28b8aff0a46221c214899715e550162c48bd8a8070f0c2a69401960616246b14bd181722f429ffc3c908214ff669f8bd8a7f70f2455253f98c1e45440c4539b9f8641140ab8ff8a20b0a0c95782e4a043411c8248ee72076413475e840d00a23aa27ddc6fb1cda132a521cfbb199e2b8c0e98a42a02b291451281d713953d6635986b90d7e4c0a441c11702a5188688685d88a571b2461440718c42156c2af854f02aa01c222ac5bf1eb101c639e847901b60d5c35f845500e2451c2918fb9085249ec295858527351b3e3678c548a57220c8ae86e510b6454c69785090a56163c6af48839106161468b919b1c1d220e36385090b0a441442e88550b7e4d02310c54f0abe11e439e84e91b1633d42a7855f08f21cf42748d8b08fa462c2b0855b0d7e115468a8d4f1a7a1b1c3108d4d09ee220a310c6bd0d661afc6a5852308523e146a090150c42408430b53f78d8e3452441d10d11054c960db9324a0e3193c8384e23884e388a939c30124e531e625b8c789e631b1479843838c4e0e0a45bc4d7116d4e8638393a0a3fb13448fe536b8cb24daa300c651098501ae10b806a81cf039c300499d807e26729fac1671439256e0c9895a914f1b7c45352a78ca64a9a254c09109514fce35686b509f2186c27586ef228a05f401e528d86e24a326f3c6531bcd4fc6363909c906b008c41a52a787764a9a69dc36f1a753ac63288eb0815f02bc2224fbf882e3efa9f7c73d098d3f667ec8296815706fc05553ed87e20fdc37e53eb8af244b29f4c3131a6d1fe618187f88fcb1ac43f2466d839219b2487c90f21814f9e35786bd0d6a4e7a7ddcfbb03aa076c5624fbb9f76288a9f2c65b232d4f8e3299110a7c30f249ec4e9b889a3d4474d53df82724e222a3c50f0a8d4f761de834d03de10229edc21310ad36e61e18db884eb09d411153d986c229c29ebc4ed0cf54f5639e8480a7a717246d053d1890a4f0a746c6391d194f3e31c8442934b0ef44d253cd84e60e9209ac137026a1c6a9e5c3c90822064c70453c78ca615b29e2c317052d4f0e2de85faa7831b14106842922e24c4c42d53bf845e3a827a3cd7f1b0e19746c24f2f9e8e3bf23fcc4df0bf21fe2796c5d1057102860508f2d1e5d4ef608282008d4b1a9421153bb82721d9a9dcc6371d4d4ede81e8fed02b63bca9dac28f062a09e29d9c36110a94e0e26885008ebf012c217875f014d3d7611788270f663d742ed531980ca018c0b15063a0be418c1c78feaa44f14f49a640a3869a1022037c319014645e41de806f2706026c27692270f3101be9d9806f0c623e7a037c07100de0c6427683e326324b6c94c53b389da4a623e6c4d10f994ebe0dc81dea7070c6411a809b0147028c1ef532582ba) (q (ReplayFast.packedGroup 6 0x4cdaa43c6c70d92308a80dd01b11fd30de54f8589186d104697c84108487090c88054858dbe1042991cfa703264c8a5d2cbe5174a2c4a0c0cec903022f945d2cbb528ea2e925b7cd6b18862dbc647947519b14d9e91585b88f0f1e1c46693670079520e7368292a90339b414c547f8a1e1604307936aa8fb1624665547b953a162461a54799aa61624576547799ba35bc5b98c9328eb0a8c7ce54738e6e185a23bc67108ee1862a38c27d075510f62e5843ca8df4d8c8aa4df781ae0d5221ec43d1bed497692e81b4a8db145411e4e8d8cae3a32a35c709221d147628e857aa8d30d0c4d254678cae15b211ec24f047a00ea339d4530b710b7627682dd0b7109de36c867304ee185a0ebcae103a6075c5204e6b9b7e39ac1a8834722dd36d697e86511b6a5052a32c1d31e89429e38292fd0ca2429ca0a4db58cb636d293bd14f24ed50be2c48acca74b162454449d5889202144ea509f877a427a9d0cd23169e31cc79c8bc6a7171c1c9bf8696a6d71bbc28886c0a5ef1bec97b4f2da2024a52188c3111e594d9620b918a920f150448352fd8e0a194434a52f38e0a3812974c58915e52fb62888beca44b332c2c48ac0a1974914950505d83ee0d340e74e3797be294c8378c929b931b641398d930e5a37226c9c37125e52bde0c38af69987127c2914bed8dde432c4214b998b0a4cbc6614a0b8a964d323dfd28d25351cb61258da48a33146491240a383ee028a2efcd0f0823306c3968a0b0bbe2b2c5cc8411078e2b2c364855b145e364c3d98e5317da2f0a208cc6d15960d842ad8549145e33cc53887bf0f661f147298411178605c40bb8cf5105216d497e4bed87723832505c5df18ae306c5058c6c9733162467c4a0b996a2b2c8818e0910ba1f140cb84109353498c4d445df94161cb45cc8c6d1a02306c67c8d0b0d9216fc372885d104e4ecc2ef8bc320ba2d2c2c293a119e9177e1de94650bbd2e6650592e90e59282e62b8a0b18352a9e7c99402941731b46808cb522063e9c42e81cb0f8a10440b881af27160f045a5905d17851cb63968d0e80bb368c291838b06da0dac02e92168e5b1cb471b8a0b18360d843648acb178645b42c4812719f2156c5174a0b97da2e64364835922da2a9c2ad8a0a8e5b38dc3968d0117863c94918942f16951cb671b8c570e5a4e9442e87c518da306c2088171178632d47928e0916963e2e0e5938a9c6f306c3648e3718da4d946808acb274a16242c3885d19f233d441c87090a224dac5a58d0b1c2e0a8c1128c9b1f16129c556536598ae306c3648e3718da1b8442e87c508222b2c65a81971c1138de60d8c6d28ce1b24370885d10b6209c3e287bd00da34047c983c1145e38dc1e38d9f19f2161467a85111f72484c29193651e3938de1e0841127b205c467981b30a1e15242918cf9097a161471b8cf4a8cf306c63683c118ae1b24370885d0f8a10440b881af03963e9c65a5465844a0e2a731c7091cc54e9637186c91835315ea318c5718013e260218f8898af518c9d28c56a8c731b41e48c1aa8c3088415b476783a61d9aa2fc96b0c314f062de93c0a8bb0a8c90053bb83aa4eea799cf3310a9516e09c9004a8b3143c9124c6583a63e62608ca950b123042553caa70b123192a2bc4a728ab0a8c64d4251823e3ee401d423f877e148c0f385150a26094411f803aa7331afc35e92131f724e621a5d0c51ee2435c8699005069642eaa29c0d703f10b7616e81fea8a30d6c8fb4caba2f606ca654ccab0b0a32a2a27d025044a33f2a26c4291cc34654730544b90ce0894a24c79d19f9511e20d801aa88b08bc7724f3f854619748dc8f3f23a139de1e481db1cee4f6282ccfb9242d37669418dd899ff3efc4834cfd9ba6416447f4c67a2162f925dec21b051d2d161e18b448e5b319c67f8cfd195a304c3968bbca8870a54a1e8290a8830a7c147543f852a0a4402b943d8206023aa1dd34d235150e695891a8a7231aec9c850718d761afc83850138e6639b40da4469869a11a200dc01b20254a3e00d928e8a3b006c28e54038036500aa04c01b2811062e00d818a84a7006c129538180364e0239bc01b0e6d489600d9224a733006c9cc4dc9803637229adc01b26b537ae00d8deaa66b006c99a535f80364d7a90bc01b242d4a5600d92949b1b006c6c64469803611a223ac01b08e90d0600d8340861b006c186525d80364972956c01b25594a7e00d929ea507006c941527f803649fa78ec01b1e3949ee00d927aa423006c9084451803611426a2c01b1a891d2600d8748a23b006c88e4dc580363712616c01b185907c600d81f0846b006c11a40e38036038a01dc01b0075440600d9100a86f0a2434d543588522522a19c2251c8d15fe0a1857ea8630a6c18e844aa85f0894a154f7b86c24ffc1e4872b1cf20fac088819702fe02fc2c54b478cb63dea396c3c90d921cb43928e0902e20c9c0e5938b168d50b6328910e9f5b19647d6542b868623faa14c05b10612d1632c80bb05d92ce605d81b294d3212c8e849d79672275c5a281d314d148be00d922e8fb33e643ec91d09bcf1954265434b8a520eba19dc01b017623fc19d834b03664a3c93a84b51bce00d48bd5155a2aa053274bc5c31d2d3fe67778ff89f3f1034217401b80363e7aa13c22511fd4e3e3f28522934b1c244d241e7a1de0e220f0c1e70182) (ReplayFast.packedGroup 6 0x1b9c42e88270cb2385c4b282250852148c26486bb0d7e132c05c8e6d003609b49a8828e8d471a8c9c482f70269360e7e88be49a93023c1384c81a176431424290d298f32f947648c0b140a51945504b5b8c4e472219ccf9324fd09c61388339051d0d1632c80b3068925368728f13090e438215cc2ef05720bb2484cb4511fe0ae619c82b890af297457f8c4f19ce4e4c64f461f84e20ce414844b790ae186202ec89100b911be9c58e6d05dd02be9a4905480bb0174313846e80bb02bc9ae80af00ba0da436c8273074e4bbc1ef40af80ba12dc057855b00ba02bc2a78e592972187a289c6bf0a2a144c90883868c3f14ac370885d104e0c5c7c1851118f236cca57842920ee0e1a057c05d015e12de1dc8e0c815f12dc02e862d0a92155c05783c11f26500c29190130aa24e52057c62d0a561b84433879d10ba20e4382865125fa5054702865b094e0c740579491062d02be1f780af07d112de30f805d0c5a1b7c31084b7157a225699785648c3f017472c850f0c3e484c719461f80ba18b428784b7157a167463c94af0ca218b41c286f903161a7a25bc1fd07ba42c482880af929a3f6a036d2c505210176057806d00ba187c057c4b700bb02bc44a890907720172057c0af24a21b8c42e882716de2d6c7c994030a4610a44b28d8296b74944371885d0f8a2bec2c38b5b1b0631867b78e0e96b735246638c31190251d45ad46219f26526c2b240af815e1884036861f9b4a1b641398369074e3bdc1b486d904e60e9c9228d930e5a37249088737084245e430f489d9a1634048078cf28c4302bc25bd35d06d21b6413983a7075649141e383df01b23694112819d22aa459c2dd83c11e760a9e5298cdd271a2bca0cec3690db209cc1d58149241a4842057c0af0bea1b7c2ef82a7033a01b429583170ab61b844318727096e30f459491ab181d12de37088670f3a52f46d984291c1e12da0cec2a7015e17d40ce9292858f1c6c286852e833b1b7c2ef852b0c422254484819d189e31147078e17085208944179143154a52bc63c858718650676384890907721b8442d87bd033a327c52e8d2f06c229c41e38d9f0802100c57f833d020a161c0718f7f1a9506761dc86e110ba1f143cf819d1c1e385c214889c833b1c246938a5316e6324c09c836105461cac1db83c71b3e1004579831d033a0b1a310c52b0dc2219c3ce83170c42313c5048b29181e383c70b8327085208941f48f9908e225360e993fa8c431b84433879d10b61ef442e8839295618847078e170b7e344c214842d044a11c497f8a27129a3184a5b8cbea5ff51d47cc8ab703a62862949c0af0dbe0a9c2b24da38b12333a310cce710ce1e7442d87bd252652aa153c549054d12de5be929319cd0a9e28794b1015e1b7c2ef85f5096e0eb444a82a6896f02bc36f85df0dae18841dc8f831b461af41b6947f096e52ca7c1d3771f053e96a178af28c43143c2fa82a7062e1b9c42e88270c421bbc7d28c79295d0a9e55e82a7163e0c9c47484f7187918862dd86209c670f0471992fe95af16142c48ad6a9870e1ca60c6bf242652baa5fc58914e952f6a5e94bb157952f615394bb9f2652e697f843b105d0a9e36486e110ce1e7442d87bd10c61c9c42e87c515562b647ce8fa707924ffc1c89097012a0a9415383e9036e0cac3f954b786c24ecc28685c6a96b1b2437088630e4e51d487f84f7190952ce908838aa9633e4c90992fe963f29942c48b1e98f732142c28c7aa95f3ee49415141a28230e2a56c13502c152ae5a18b3713c64f845aa5293864e4a4c1f454a9999e34649f08c868d5304e43548a70815f02bc917cf93293502be057935d015e225427e890987721afc28a8513245d02be2af8557015e1b641b48273074e0eac2a5924522aa1aec27e40af888202bc37d8db30a961b9c42d87bd10ba1f144138abd15b22aac9ec8c2b1c8e227611281e6852722742c48908815f11046d986310882152c373885b0f7a21743e28827157a2b6455593d91856391c11280af06d61744136822309964b149378292815f1324318801b010a02bc252914522dd4f66a3a93ff07923e9c0cb8a6b27b226daa53d32f1855529609185c6a85f16246ac52e1a85e345a51fca3f0b12271269acd3515be16149704d358b12161c6d98d34a9472abc2c48c84a49f0ef40f5924e8b8f1ef409c8a71072a081418082630f161c442e3850b0e41528637b86f905cd09567fb82251cf5090e238852304aa090a221c24d0885527e2c48a44a93b30ec2c48aa295f72a8c57d8a77158e3c8c55a4e6387760d0c73154878882152ca108bd5186a2b7c8cd936d0abe28faa10c5850b124b866d98ad69e3b08fc2248437048a3c72857c58914911e6e822879b10ce1b9436486c5187d4116942902517e940b6148866b05cd3f0e81690ab1dfa42bc8228fc30ae64b829c5d42105252cae6398b2b20562fba5cdcbe517562e6c5858f231711458e36294868a8b19442a58441243e132c1ff9162862f51dc6224315869e0a6414b8545062e0c549c5549b878220bc1c29499889210dc94154979fee2eba97fd2ff04963762a4acbe5045e3fdc9428bf8888b02dc2225493a5060e12a45d48b1729383670692ef07c5524691b8ce6a91f074c4ff466d89c219b2a46cb19045e301aa45cb29045e3112a44c44d1cf54cde4668245068e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c1434d47cd81f25062367c6c70d9d109e35d8426887303dc21c445181de1f3221ec43d08a10ce619c82439f26090a5a8c7031a09220e1cc8882826b019409a411382264d0a063c067018d12ce03384b2960f018c6f748ed80d223b2538c0eb2321238627592f09127122475442539126094a41fc6c926d903d607a90288aa706f42a9400983860022213c42701b9001e1818006887306f4769437b8c6210e2030c6cb1d2d004e030918900ba20fc030801302c2155c373885b10ba0dec47094a713a3209c79285bf12ca2c7458b84290d8e4c4a470c55711ce529a1bdc05d107e018400981610dce219c3ce8c4106f648c411288e082c3155c5f291b7171a16145c585110a4610a42238e0f171d004e030918900c20174373885d0f8a209c431883f02c2004c2ab863117ca27445cd83dd21623f6c29f813912ca40142148a33829e145429149d1878650e4802874f13de04e45e3474f868e194c984865b0d3105860b080138d9201842ab86e710ce1e7442e87c510b620fc2fa8ec91fee08944e890770e9e110467e8db300263c8c63d49d19fee089403086e710ce1e7442e87c5107e238430f8b6d19ae25068758c8c8c3f1b9c42d87bd1e4a187c59f48e18aae18c41e19439200a33f4929416180ba2f9436480610aae1b9c433879d10b61ef442e88390f8a209c41f85f502c216fc4b28e471a2625040288b9b174a266447089e9296e2e5a4ccc96727c22c1c9018b9e92cf274479189e692832f94473c6e70e57217441c88270b7e12864b28e4703e310a4094c2250411018641f86df00c2159497c81290c5a3a2c33a92f90dce2174413805d03e20dec25092f91889128633a8f25162e1cac236437b98823c9459241f18c5a3a2c33a8be5171e522c72341298252018436f862d0aca20fc74586751d9207c483b947683e307c46b7412980c21b7c2b286e7107e01743168e8b0cea216c3de885d0f8a2e6c5d389f527c22ee2030ceeb00c220fc094837b0e561284622466199fa089482244a1907e018436f85df02520dec39586e710b617d43648ff7094219843a7c93b143e1fcc65b46618bea004c113835910ce1e7442d87bd10c61c9c42e879f0cc21d3c52987f3809a1ef41ac934729491d3e6d889988cc328cc4b38d25212e452c8e88f990cc207340ab87f30729004e4ed8013169d12867fb86c90e561b9c15d8237143e004c65b42379fee0894373944910cd004e026885b0f7a0d649a3885d1072048c09c85c7072a004c3258e71094208da395c6e710ce1e7442e882710b616fc4b28e471e4a41dc214822506ee465439086c7235a33f458e437b8252018441f8ec9188a1b9c42e87b306f61a9c7e3822508da3b2441c882712ca3c942148b1704132d1492493008253017403086df0bbe1b9c41f91b702522f7c0c0c85b22a6217441c8827032216fc4b28e471a26170421480510a46141c3908209021a04c43a9870d00ca01a429788e6825301745dc86df0bbe0184373885d104e05840948e4682c301745ef412980c2017437388670f3a219439488630e4e217441c87c5104e259468985c100a204a45cd81611726237458289e5212e474487f82292296198424594ac82c31b9c42e87b3030205844f3947513a10586432872910b61ef4431872727c204e45838161091643fa094c6e710ba209c03089650852252441f40619dd61b7c2ef805d17ca1b9c433879d10b61ef4431872710ba1ecc2fa8d8300c2335c6918995188229346b586c706b23fdc09c914b025229c41ca83cf07a2083c13187f30f1613cc3a790ff046d018602e883f0dbe177c6c18be50dce219c3ce885b0f7a217441385f51e4a48c4119822504560ddc2e0806119fa187e4ef8b2516a24f8459940618dce216c3de91ad24a6288c605894312821cac1ca81230e3a0c0403045c1885617042ec41f180ba2f94373885b0f7a3c94918823306ee07c459f89df164a2d4453883c9166507c611286df0aca16a441f861f0786394470e90510b6a07c40a890d7099a40140e3806524a61b9c433879d07de362418e82f729023d8c03f8f709c3b06440e581b5035e39b49588f091f1240126dacac1138a076c56f483f80ba20fc318855703fa41448c48a4311822f76a439077150f27b44fc8a9303aa30124f6c9ed0b12523a4f6ca9b03b626ea460d0ed10af27b470e8a86907f1b7c2b28eeb1c66215c2fa88c10c5a450c373885d107220fc5ee8a0118422a743638e810d4e36d241fd0771fee3b2436486e710ce1e7442d8705107e049c0d08a1f1e9638128a1c05d10ae38cc8db86e110ba20e4460862d17be2f762df8db4918338cc42b86df0bbe01742fa86e710ce1e745ee90e10d46310c5908a01180e319454e46a38dce219c3ce88630e4e217441c88271e4a391c4b28d1304562c9c58c89d314ca230458e82330856425c8a5938d03a6049c35150e18dce219c3ce885d0f66216c3648ec9204a41dc41f81270342293c50f8f9913b520fe02687bd06b24d1c4e28acd107e529283bc6e710ba209c2df944d12c92f7637388670f3a41dc58789ef15122f746328bb0a0ef1b9c42e882712ca403e2148db3280d3f465c28b93160a27946328a7a9c1b1b9c42e87b31c1938ce02e8be510ae1b9c42e87b31dd638367068f2522922bb2706d15914e9215e42b8e950a56383429f82a69c1b) (ReplayFast.packedGroup 6 0x170c43189c9089a26e454689bd8c6a3ffa4dcc85b232a1b32462c9a715162b3c4e385b79fee1fcc76445958026458c370885b00162bfc3de89b88017002c2c5c24d1f0d002e36f856505ca004c8b186e110ba209c0058c4f0b1616dc6008c071812300c4b2845d0852483c2ca86008b6f458c3708c4f0b6e219c3ce885d1072209c46294850b861c144de8a01184219440e9908f27e126f64b28429137a274c300945713ed26f638281d307de0c743288601168e1a6a462ca031fe24e322dbd1630dc2217441c8a65153e2a74106865108522a44a2b84c28b17458c37088630e4e1e1442e8827290a36d44b2801d0b1630242db8c0c8b17458c37088630f0a1c9c42e882712ca10a4433879d0b0e12042db8db3186112065918a0318ca312200ecaa3152e018454f400b85ca004c240800b290a007466e91630dc2217441c882712ca10a42c586e110ba209c4b284290b7e23148ca93b2918b3164907860108ba1656736873d121d162e3008b3d11890076a4291630dc2217400e87c50b1616544a3c9db1e46284a2cad3931925162e8b186e110ba216c3de88650e52219c3ce801d0b1620e43e288271c8e25942e084290b0e4f642ca8a0f141a14447bf920f08ba11fc736890e8b2b344c0e9938d07de4c641e883cf13ce3fa22c5c7c50b162dac7918c8a8b171a0441c87c5104e391c9ec8b31142a15a60e9938d07de4c641e883cf064a0af464d8e4d2401007656491630dc2217400e94850dc221743e28569136e3c8c4de45698dc2216c8a987bd10ba170c2d487c527b22aa422e813927e21aa4298852f0cca0f442b48595102a162a00ec7c514e63c8c558400b8b52458c37088630e4e1e1442e8827290a002c4e28ce119b2259400e85b7144900762e186e110b6454c3de88630e4e1e1442e8839104e391c4b28d130b8210b42db8947197a2d042c3845d0272427411486a90a6214bc33281c90b2a143400e49c5a90a458c370885b0f7a218c393885d0f8a4f644e28a3b158e276c98d8a4e958f1b8443187270f0a217441389650b6e297a51dd1630dc221742c3948510ce1e74432872910c61c9c3c28839104e074c9c683ef26320f441e78a3b1ae6219c3ce88630f0a01847cc8b4e9477391c4b28d130b8216dc59a89e7864a0af464d920109b624824e2d1630dc2216c3de885d0f8a4f642c388670f3a209c50a81d3138a2dac7cc8d66938b25942148db318f9002e8b186e110ba20e44e28a6715822b0c563921b001527168b186e110c62be44e289c98e4e1e1432e806123a229aa4e2c6e110ba1f1457d448185ca004c8b186e110b6454c2408cb11976337c66b925308ba27141064481a2c61b8424088670f3a21743e289c914aa277c526909121d6285a4e4d1630dc2216c8a986df2726177c64a8c8d18ea083422e8139138b10a43cdd1950a5d120642d87bd158a272456893e115650b962408653068e0b9451d82490c6a11ba172c6df0aca2b9424083470ca6004c8b186df0bbe0b943cd89c515ea279c4fb8a012782280a4f3c70522c641bc7408bf717de1a9c4f34af58e0a2e3c5c88b890b7e279e81c93f0938b29ec54f8a9d27822a423cdcbe5154228148378bf885cb1b7c24086530bbe2b941a3801322c61b8442d87bd15ea26e417282251c2e1e6c5d08bc717624f844f742e58dc221743e282e51d9220fc83b8a132646287a172c6e110ba0d1c32988650e52218c3c28827138a170c2fe8259051e01cc73682e5053639847ce816313cd39865d8917312c9058e0e9938d071e058a2fec705207217f2719c65305de36a453ece6d018527165d989f127262e8a4dcc9b920ee27145668ac127c22aba4dcca8314fe26e49f08a7c9bdf2a2c83b8aea95eb1c1437088630f0a21743d98be518463b246978af508ba3a12572c4810dbe1e1e2b28653068e1c141ee87870d35297656381db15c9120624084b384923e1a21fc5c31a22197478c829b0bfa0c7417282592689094e1248a5d087e114c12944818026458c37088630f0a21743d99485090212cc6da8def18472bb45268e5317c912ce36f80130c861204a4291630dc2218c3c2885d10721ecc4138e33189e170472389651a2610b46118c0d17262a8c6138c49140e049422e938d09663cc2611d1630dc221744138965085a20e46898e470b82219c3ce88650e52218c3938785212e16dc5c88a03153e3024611822b03a6452c9c6812707de057c17b81349c671b84431878510ba209c7198e4712ca08947308e6f1d2e117479890c504b211f401394429d2f175c5e54e6f8bae2f82730c6e110ba209c4b288630e4e1e142db907717c538ce5f28ec91a5e175c85d923d15ea387622e90c495eb2bd40938a548baf3fdc21485d71cc134be5688127146d1206a42801322c61b844318785090234bc6dacc43187e31040308c209a5f458c370885d104e34bc62744818dbe12042b24db19b6a3f547378cca8903521400984811bde36c26feccd519b333640308cb69bdf458c37088630f0a349c6b980611ad136c65768a4d19ae4e4c6464481848a004c8b186e110ba209c2408d2f92ca10a41228a5d877e079a2dbc65d27a24da2240c3bf123a053ca4286df0c8616dc65d8cdf24a611741069011085211fc27184808b6f297469781391bfa46842db8fe503a62bfa6c1c6bf295d0cee1e1833a972f)) (q (ReplayFast.packedGroup 6 0xc741f483ef07a2057475942c793de4f845d041818dc2216c8a9885d10721f1441389651a26170483b818112ce10b49ef8139039a0764163490190ba1f143d987f3169e2f1c7918b2a8fe741dc5cd4787847e1044105800b0026458c370885d0f8a209c43186df154e0f0419c8523085248f42b2896520261e1c22d879b969e3c8c63947878e4e1e143c380611ae51e1e5a7931b1a49104611f820b0016004c8b186e1082216dc370885d0f662f8c46290248b6f1b8442d87bd10ba1f144eb859720ee259c9f08ba28b2f269c52585b717b5104642d87bd10ba209c55383390a4610a44b28646847f082c005801322c61b84433879d10b61ef443187830dbe08fc5f28ff70c3e0894208859725f2216c3de8a4d1a464f84646459786b23e1c42d87bd10c61c9c5268d2316da190c6b5813923a224041ca44119f0e359211fc6df154e0f042918429247a1594809801d067208fc208845b88ba12ac9ca4411841a348a19cc24d067108fe36f8643041a29346918d6b16da11747cc848f02ba3f5a105c00b0026458c370885b0f7a218c3c283c3047e10446588caf194e495450d85c308b62ea41ac86cd072a142c12e87870ca60d1c97c8597195a082c9844787a90a32cc124843e88b7091419c9484882308fc005801322c61b8442d86df08b610441e188670f3a218c3c2885d0f8a458ca4282490cae0ce479a86a9087e31aa354c9a7177e28a43cd8cec88b71ef46778a2b27c231a211fc00b0786004c8b186e110ba209c42d86df08b6339c11f86a90ca60d1c97c87870fe611742cb8a268fe7277465b4787a2c61b8442d86a3934e1a8c5d946a98dbe004c8b186e10016116c673823f10b6454c43187850bfa0d643548f3d0a0e1e1c030845d0a12289466381390a6216342bd92590e7a05347fe4787938a32f2354c01322c61b8443187850016116c67386df047e17f442d89a70d4728842db8cb8847f218c3c2885d104e3e4c1228787047e0ce421489651bf9116e00583c30026458c370885b10ba209c36f845b11221a8c329834725f21fcc4ed89e508ba27d42cbd1530f7a1b7c09c852f0d5214242cb8da90ac927965e389dda84e391a4edc85d0f6640941128e330ac91fce97c89f725f2458c4d386e10fe6275e5e490771a411a8e35180130016116c44885c322c61b8443187850dbe27144eb845d27e217fc480864312130924120890893af170c5e590771372113469249c59a2250c478c4901a66223b67df847c8d47004c8b186e110ba002c44888670f3a1ecc351944f13e11a8e3518013134e458c370845b11221fce5f1879b90ba1ecc42d90250fe6455a351c01322c61b8442e800b1122219c3ce87b3289e2f22323ca4b1a424f84645459585ce0bbc335934488b7002c172c01322c6058e37088670f3a21743d9889100eb513c5f2401d9a5229549f08c948017004c8b186e110c61e1442e87b305ca002c03a801d02c6116c6008b8513f22c646048c03024e3c94030837f180e3034112844d090318d473d445b80ea306c009800b05ca01d48b186e110c61e1436f801d02c6120422d86351ffe159222dc58908b628044e98f2513c9116e8b186e110ba219c3ce88650e52218c3c287b303a64e341f7831d05ee165409281271d020dfc873816502be1a9c1128073038a0a3c12c86470bfe117422d89010e1d191e5918f25187d16565c6865115e9120600991630dc2218c3c282e5001601d400e816310ce1e7442d8fd10902170c2ca844d232a4c5432389fd00c2281a323c44d22c61b84432872910c61c9c42e87b303a6049c1bf8165044a36849f38eab17f643fc58b4595a2c61b8443187850d4636d20b1d1630dc2219439488630f0a21743d98be5188e28146058c25182e049c74081d308ba0dfc63c81650d4e17fc112831d00e63d9200ed16314ca29ec54b8a9f15422a5400e8f2508ba170c54e85ff0bf6193c31a933123ce11f203ac2e50016004c8b186e110c61e142ca89db00ea058c4e28ba90bfa162431a8fff175d17f65d58bb300c22ed20b1c6df0aca01d400991630dc20b94005859513b6058c4eb89bd10c61c9c2fe8a29263628b22fec8670f3a21743d98e5303a63e645e0416380ea1654172800b0026458c4ed89bd0dc2219c3ce88630f0a058c2fe85c3139227cc03089ea8bfb27c452b89dd1d9206847cc41638dc2219c3ce885b22a6218c3c2885d0f66394c0e9844d02c615a47cc8bcb08ba04e43cd456996160184589416397c23e6458840758b2a0b9400589db00ea2ee441f9077143d01d6172800b00ea34044eb8f25178501d636f85650b2a0b94005801322c61b8442e87b313b6219c3ce88650e5220e4413856913ce194403a89f520ee294a03ac7050b861b8442e88670f3a219439488630f0a20e40e9938d07de0f441e7831d0bfa1a6c12e8163071e196c078807502be191c2fd812111d9279e36f91630dc2219c3ce864313ce06847e649e787de414418e93a928a63f6423f8733190115a64f386810ad227de4f89077149515a67298b1117b615a472349e7a1c22c445f08c6513e1276e5f28e0d138b3fdc462c2251f0d165600582e515fe165453f8a671fee0d648fb82251f0e2b022cac6df0aca165400991630dc2216c0058aff118a170c4e28a81139311344dc49c58b2a004c8b186e110b6002c57f82e5118a) (q (ReplayFast.packedGroup 6 0x458c1e18e510242110409482e4866304e480284970946148c76b8ffd26f63b7c283846126523cf4397836506c61c32094c6e110ba20e441381290b8626e43548db3179d04a6370885d1072209c42d85971c8e16fc09442e588821b8442e8839104e275c2e189b90d522f1a0f3c01d0016004c8b186e110ce1e7442e87c50f66079c220882f17ca187c812820b92822db20f3c2e5003904861e18f1c803b002c009801d0aae079c10584470241082e8b186e10c72155c10585c303fa111c31c89b90662215c82843318c72110a105c1fd03ae41420f3c00b003a18e42ab81fd1486414200ec00b0026458c0f3801d0416155c1ab420b8dc2217441389650852155c090cdb3157900760f38121003a002c00991630662082c0ec8357888234d2105d1630dc2218c42d87bd0e4e217441389650852155c10589cf0b12276498d832514890cc637088630e4e155c1988589169a4c6c1928d1a866329ac98d8ad3064b18fc2a241e78016079c57685570b12354a0f3c01d03b208342148db315b104860f3812084bb36cc5d641218026002c090825d0aae521a0f3c01300160074090825d22c61b84431878503ce120c42e8839104e391c4b28d1300a2175c192825f0aae07f44609051094641347739183027605447f043258026458c370885d104e25942eb81d9150616245e2425d84ba0604560855728f9060612283bf22c61b8442e88270301097612283bf04ba0c941988557147d0cc648e814f0272155c0fe8db11fca127469a4325a2c61b84433879d10b61ef442e87c5104e259421485570416273c2c485871ef62842105d3e10415097e2e1866508c617ea12ed1630aae1b84433879d10ba1f1456a85890b0e3dec63841e78b86199c12f412182422f940f38ac5107e288a0f3c12117ca3b24697801322c61b8442e87b318463fdc119801d0b7a002c24188670f3a216c2ab81fd148641441f586cd093a125c25183d1079e14246d99049209a3b9c4be846323050486005801322c61b8442d9153077e091448e814f0242079c511925303b207f45218ccf1fca475c24e8db31989079e009800b048a04841df91630dc2216c8a987bd03b2290c7d38389142e2494a5491d7293236cc63f41d98aae002a090cad10b12155c68c401d8016004c8b186e110b61ef400e81d902420974561858903cd0976370885b0f7a191c370885b0f7a21743e2882712ca10a49ec8557041736cc55541d9a2c61b8442d81d90b2e37bc83b85890aae2f5a0eccacf179220fc51a41218026458c370885d104e216c3de801d134e002c1df82451a5607645618a21127e3354723896500a2082c090838906ae171a105d3df03aa079e2ab8ccc83b3004c8b186e110ba209c42d87bd003a09141df86470303259421481e6803b007466f400b8026458c37088630e4e1e140c0800b1802305460b948503b22c6c98d92f91831076612492f9087e3062005c1810016004c8b186e110c61e14105825d08b607641928c0300c211741ae8c0c864b004c8b186e110c61e1400581810416097422d81d906621c9c250845d06ba060412e845b0b86004c8b186e110c61e14393800b0416076419884a108ba17fc9f88667082221743d9820f04c21e3c3e7919f0cca01845938911089a0c92250cb1d26364be461344119712018422e8b9306bb193c31a91e708fa4312198d16304924be421f8c5283b3458c37081d906620d7458c8f25180d0d762e191630dc2218c3c2835d08ba17fc033878310ba1ecc42d93f10cca199c10782610f1e498c8cf87cf13a2242c5008b21064a10a491e90f9091e03cc921813708210c969f8845d0dc2216c8a99195262645a42978e451c9e0c94392435d98423c9458e43318b86218c3c2885d104e2e2446f88dd171e2c1422e93f11c8e170411482310bfe199c5c182610f161c44286836710a907662e186df22c61b84431878510ba20e441386a30d02128419881d9181d0cc6214923d12ca308422e8e830cea15920ecc2bb0b86216c8a988630f0a21748ca8855262a0d7c1ae878708ba4fc48b485ff0a5e199c0e382610f1e498c89b87cf0f5604f472787251b12076419847879072209c61086a98252391a250c839104e12845c746a3894236d22fec4290411116e0c08c4e84bb06040098c4a847f0924983420b8016004c8b186e110c61e1442e88270dbe2a9c1e083390a4610a491e85652026082c62789651842116c6da420b987e259462341818016060411f820b175232c47fb9077044a3e1c656420b8026002c1058181047e458c370825d0bfa521497c85c310c61c9c4e48b0926362f022fecb4917ca3c947fb88c519f509763548d02847f0ce4a4241818416002c00991630dc2216c0c08ce7047e1a8c12e878725f2170c37088630f0a27242fe478799ce11745dc85c322c61b8483b89b9143e48f42b4c139082305447fe425d8b8621743e28bab0fe626e42268cb6847f1b8442e8827154e0ce4291842912ca33720c0c18125f206043c3823f0822170c105801322c61b8412e89c910c61e140308be684bb170c8b186e110c62724393878517964c6c2b441818dbe1e1c11f84110b86082c00581910026458c37088670f3a216c3de88630f0a1e0c42e87b3120211749f885ff0cca199c033825904ba0604163902522ae26e41128429091e159403985a9051e) (ReplayFast.packedGroup 6 0x1ecc4138161199616fc4b28e4708520894238820904a9058666e86c920ee385c707822508521614238825c8243074c52e40cf92b225dc47940758186128c745400b80ea313c1b2800b0b1601d409080cf02c21b9c433879d150e060458f8f9929390606067807502420584373885d10ce209c41c8a870f3a51ec58f865112ca391c1f78429057a478464d400b819e01d4090800b110e04dea3d8b1f1e4a0762067c0cf04a604dc067824500ba002c28b807502421b7c0b086e710ce1e744f6865907de0c747be82ef0cd6152c3219482826f1b9c03a8121019e017409b885d1072209c466829b0ca651ec4b291df1935033e005851700ea04840fe86e710ba219c41387b30f3a0ce40678e9502c251ec4f686590a9625941f79485063a0d5c1778e6d1dcd033e090800b0a2e01d4373886310ba209c3d98339019e219c3ce8181181e195c28b89ed0a960fbc18e8594830301d436f812103fa002c0b089ed0a96190c8284161a58e3012067c1fd019e060474a862d02c236c48284339844a09247238a9d171e457c500412180ea048419c882f08521b9c72d8c4482430d941e5812100ea002c287837f0822152c37388670f3a218c3938c53187a10fc4fd91ab13a510fe0ed8e411f323f72208c6e710ba20e458c8c0d17d6486c7758c0886ff1b9c433879d08220dfc5b78a01186a480c590441186fe301a1e5d2f90016143c03a8c4506ff1b9c42e8827221a25921b2c54900150486259807502421b9c433879d10ba1ecc47383638cc22e3a0c0c181019d0486607807580161524090913f297601d41b281210d921b84433879d10ba1f143d9800b17ca0d8c812435d881a224a03ac36502421b24370885d0f8a01d402e833906ba4ffc7d381711f1501d61b281210d921b84433879d10ba1ecc03a43658242002c1bf812100160f2c1b2888719ad0d9659f86c90dc221743d9836529290f2e09086c90796104419c8cd68823017466f86e110ba209ca1a84f0879704845f281210016152428b86c90dc221743d98ccf18ba4a142c28225198a23fc5a283450b3a44721cacab307131624643437f958a15246d1436580ba337c19c882f245a335a1b1c54906c640ac875888719190d8e5b189df13862cca1aec82f085232341068c94866307f49a4905085cb13dc9b441218242221c0054271851a030a12acbaf20562cea0b0c63f0e9d033e1a38653019e05820f3c1db131e0fba090c00b0a92002c09081e704aa3e920f3d10310ba209c448882f0852259418b41218242002c0f386c90dc2219c3ce885d0f8a09c42a4894705ca321429f916085cb51d41e4916116bd09c636486e110ba1f1483b89670a9209c45868f23173d09c64cb8e4083cf095466e412180161b2437088670f3a21743d9812103ce0b9412a8bdf0cb2143c28b86df204a08941a28fb90a92023c0fe8db1018641441f78331063a1b5c138930305cd095636486e110ba209c12a435789164132198c1610c850b96090800b0d921b84433879d10ba1ecc12f854905ca19844f742e58cc22f540ed82c79f4e2e8212fc6c90251079e2a5800a82431b24370885d104e002c09081e713d2287c1ac85bf1e6625920f3c6c90dc221743d9882703ce09564b284291e99079e5d88e531581048636486e110ba20e40908cdc83030d1c329862d08dd05861a386530b2904de31a93368243385c2df81f11c1d014618482788027193c889400b8026002c00ec6391ea5004e00e800b00a2004c55085890aae30e2009c01d00a231040098c470242002c8b186e110ce1e7442e882702c22f942ab813682c348b44174137987228140ed8c410c3e0fbc18e94271ba1014600e800b026e01442ab947a80a304dc0288121003a002c009855722c61b8442e88271c8e219c3ce88630e4e20e461b8181163e27b498d83ef057a326c253921f293904de028922f00150146090801d0016120c00991630dc2219c3ce88650e52218c3c2885d0f6605840288b8f153a242c5008c21187e074c9c6812721ce097c1f7816506fe057c17b8043026e4c9a028c1610242007400580130aae458c0ec8051186d076653d8589171901460fe86e110ba209c4b284291c8e014411288391a2616fc24188670f3a08ac5ee83ef20a2465424b84a310aa412476d90211dce0d7c2308b0682c30074005801322c61b8442e885b03ce07644e8816083cf458c5c78c3f1c060f2c98a8bf483b3004c8b181298e561b82090c01d0016004c8b186e110ba209c4fc8c091816301c7018965024204a42ab8c04825310a441792c682431b8442e8827180e391c112896510722e14a4685fd152641bc5f540cf8c7e40b200ec00b0026458c37088670f3a216c3de885d0f8a00740678639088e0ce42ab8e8d04aa2f945cd812113323a6c5d2412193d204e40a89004819f0074005922f0252033c00581d902422e646654121a0ee2ee2067c12903b20074005801322c61b8442d885d0f66335c66f80cf167e11044179494819f16f44a18cbb128a494c66784830f7a0f0c090943917ca40141ac86cd0c7e128c7f783950a1a142c6719001019e3b7a094c01d0016004c8b186e110ba1f1441381e702520b9491785b70882170c42d87bd10ba20e43e288271372259c1638e4712ca344c028815106610b963cd89650fe610a4417412983ce076400e800b0026)))) (q (q (ReplayFast.packedGroup 6 0xe2c1ab80d70196491c35980d127310e2e065838b07ba03440fc861e8c8f13e400592571e8e42ca320c3ad1c6207f43208f2f122a24b2320c8810b0a21f230fce310132026c74e8fdb1c5a21da309c9cd0b12291a2fec15b1fb51786736920e87170e2c125921d2925175e0708df68b8f161c6a7424384863b9a2e2c1d7144116de7a390d88b63071c81a459d8c823a9a2cbc65d1ad1165624f849d052d15de8e2857c82b73c24828815b200915166a3858f1a5514d66b18d4f0b1e34ca28cc48521e112ae27b85b089431bcc76784ca891b0264122446f89f211ba238c0d103f511be1b290da88c712247fe44618c0614d2221c4610886121c24590e288c3437c786848921b9117e11a869288b73ae428c803a83033e4c0c044439e1e1214788441188223bca1dcc1591ff9032e1dc889101950ee61dc8794887f1cf41634411a0fa122484043d1a0ca1224834424384864132160d05f1eae0b0483943cb85f60c0c1809098872b18349d5439381aa07ea1c8c6d9074d0e2667a941b19f10dfe020803f1e410d962bb8d0c86c74ed420043618c26117c24284aa86bf434c784848b21750d5e70c838a81471c2405140cb8772459c0658180858f243c16385c51e09060621d818085eb081476582f486773c24869848921890c1e1838d608673488c5bb43178c86436a183d3791a990b1e75584851dfd0a762d2829381c20f8a122c09f0989090e245904684833a94868420b8b423a220f8c6d122ed07666c6927b12e1065e7c38f97089a195496784cb00b2006c12080bd01ae4f248a34163904e20e44b291df246d05861d68974827723fc5a28307260504de0c3803a82531b1c8904113854a2222005c245022604a48a08245022604a400581370a9e309209bc129022604dc6268c391816002c36386e110ba218c41387270b0a157c6178c171b6613dc214844d0d1243fc620831d164a509c2f041378016153c08981291872243461286c70dc221744138585185e48742888db31f7210a42268c410bc2089419d8b25045e37645f24129848a04a42c5812902261b9c42e87b3089a3e1c6d98225026e16145c6928517e504de5c5928517e104a60898129243a52eca3d82930b7e3cec6c18225070d04a6094811300161b9c42e885b026e058c0c881550a9e058409d41638ace16146158fa9221505863e287b302c22e3c5908bf51fc63ce411682a30216207409683cd0485058641389d112ca3dbc5c5413b980e27445c241298226002c15d86e710ba216c41387b3107204a4a3d81d90b7e3cec4b28d1302c608ac1198429120a2a6c2a791950b0e049460f919b262a157c60885c10e2a05843fd88b7095a1364407412982761b9c433879d10ba1ecc0cb812882c7162409d86e710ce1e740b186c7032e153c54b41978d8e153c67e91b71842089491841638b0a162409d86e710ce1e7442e88390f66209c42d82bb025251ec0ec889911362a642df8f3b12ca08ac2af8233085230442a791952626170454b872106be058438a84a70ff6362c45b858d101d04a6094836282771b9c42e8839104e301460385890b7e3cec4b281f11525044e089858b02762f9436486e310ba1ecc81282251f0e044e122829d02c604ec08994790d921b8c433879d10b61ef442e87c515b2159c1ca836107924ffc87e839107d60e4c73c8197022229d40bf90eb0ede42444d44113a976002c0aa813b02c60a745f28ff70d921b8c433879d10ba1f1410586c90dc621743e2885b0f7a0d648b68ff7009a4d1c792822b11aa2ccc1e493ff21fa0e4439283931cf20bcc15587af0f2e16f40899314853b002c2ad813b199e0a742c48ac4853b04ec66b829d128a52e214ec13b02c62cfc0f6cf2517c9058e448813b02c6002c0f68aff0ab62f941ac86c90dc621743e2916d27960e220f6cac50ab6368a0b1c13b0d92058c09d800b053a07b4667429d82760b1c67186c90dc221743d9800b0abe3e346588be509ee0a7418e901a858f04ec7c6833b231e2f9212fc09d01320bb209dc13b0a9e002a0f6c1ed1ba5095607b84fe82c3344c91b8c9b05fe472a09dc00b0ab604ec2c581610276095412f8891294651d43b48b5e84bf1b24371885d0b7e383c2148db30a462aac28393b284ab52ec09dc13b04a711347cb82378a463e1c90e946c8277091412a816104a608dc36486e310b61ef443187270f0a21743e2800b16de1e6c2af9485212e52d403088d116be2c3c59784f706b23fdc7d3839111d204ec49b423782c2097c11b8bd5274a374c0e582c6846f0584005825304be055411b855f290a1b24371885d0f66455c7fb804d06b2219c3ce885b0f7a218c39387830f8a4b8409d831715be161c7bd94a2862f1624a108aef115a10a427b88e9091a1a148ed849082770f4409d839284bf1b2470785d704be4ff212ec8390411094e005855b04a605847d29077150a159c36486e310ce1e7442e87c51a7e3dec5cf42538016156c129831704ab1b24371885d0b7e383c83b84290a4636cc28393b3173e16145ce425384a6089419d42538d923fdc70b8bde82c30584122c55b001505860b082451b5e2af2122c6c902c22af46d984291c1e48920b0c00b0ab60582121c8470ea506066c1838482c305840c0844d1f0e090c1129496830311347c382431b6608947fb91f482c31b24370885d1072) (q (ReplayFast.packedGroup 6 0x8ec12685db104a1dc4944864c849b2bc46b88b710cd629440e98327208108ee5bd8d8114b62bf41938ec4842f01740098ddb042d02be05780130daa459c37d931d0475092e2c28b5e815f52ec02e80af136a004c2c58612815f09340098173015e156c33883ad0d5102be009851322ce093437c8647015e10a42c5824b02e6017419286510196159485383510cd20a24333916f0cb60b74253867f25324ea41d288f90dc225842788d088dc3336c7d58af08dbb4b4c687424d802605cc6d292b3049a01747a384f9015e11043219289213502be8b386fb015d1b360ae8f988d2b09f434a808e8bf70344047445b88ba17ea11dc36922ce369437a823b049a092c22d464784fe191a335c66b1ad91aa602e8ada89e335e4696876d09e11a866d9849d0ac90176448858b00b91a5e02193288b8f3e3c7d8405d80ba004c1b480cb0b8e184c018803301b6174c86589708d2b0b8c1d34613a43a459c6d286f524ee48422e3c6130026376c2e386510e0a0c946d280af044a199c214865b114e227470a86739ade35a40948d268c27171c0098ddb064a1b7c2b280131bb6171c6d28225114e19c41d686e110ba209c30946719b4a459c37c921d1bb6032c90881450ca2199c733916f03fe139c0b7828b119d0d461a883be8cd302f407f83be8ccb16ec6c7464784f64bda18dc31b10d917f637c869b0506366a2e3c05d0026144c2fe82251bb6171c80b461382c2374432345fd8a2608ec112801306d21bbc33286c30dc2217441c85fd0c25144e6d2801288b7144c00d8e01229e116a332c3ad26d636cc8a78dea8c8f22c42c389788c8b1b1c3628d208c2735a46b98c9316e6486c6b745c78b8e17f63708e1710ba209c6e88d7a8b8f1a8479d453fa8e612de318907088ef527c4e5444393b216244db43c18b122a921dfce67172d0e2e2c48b02870f4abc25b436b81c209e2050c0a102b23b0210bc5c71605060670f86948027004c2b0855b0e41053e566845d15d502be26487008027053c22080af029e004c065818107ba0f0437c86fb243a085c31e91650da615642218e6b03fa0efc1c5836b0cd248441c3847707ba15640fe81071fa63dd47b0905488ef07f49cd92b11c5a0cec5654387a7f6315c7f885fd18ee4ac43bc4217829e02bc322844f243a004c0c086f508ee152472c86dd0a264a0c3608387042e174a23bc0cb030202bc322814f089e4874214801307ba0f0437c86fb03fa191c221838b06d64a0c112853f0aca184c37a939b08ee4ac429e927d1c46366a323c14f089e4874323829f0516034494183868c8f032c0c08013015e19140a78429200e0f040fe844f243a0f7437a86f90df60e2c94183870aca0a243238613a00e184a323d39b08ee4ac429e927d201a109a322c24d1d1e1af41c3436b870e0dac02846119b163d0223bd39b256247a47e1445b9bd60e1a1dfc697278a3f620a7c0af029e45941b6c6b10a45004e009855708820db21c0c057011d004e0c086f9015e18b437d83810026110c1df86f903e218b41e086fb08b6093434a85df0ce215243168bff0675116e31687252829004e1c080cb03021be40f880af0016495c31683dd002615242ef87010d9a00cc0688645231638644a64381815e18b40c086f90df60db41c0844380ae367404743818302032c1e083dd015e002c37c81f124ae19942b2862d0dea1bec221823b04960e0422d84770d2e184414b44778c5a09ec23b818a8887060437c81f101960f041ee800b24ae1994a61436d8196060437c81f10016495c1ee83c10cca1c02057c36d088202ba1b6c0af0aba053e065836d0e0102be0578559029e032c1ee8646829f02bc0c086fb0d52053c7d085de829f053c125823b0302032c05786a906da1be42ad801b08860a2c7b38e1904fa16e43cc945e8887032c05786a90ab6002c92b83dd088619cc7fc8a608887032c0c086f9078202bc35483bf06da053c11d824b0702156c28984430a921bec263916f106e4d9a221c01b0016495c1ee8419088619cc12893eb14c216e49358ff88ce74ac48f48828888710647f3867327910db600589b4829f060405786a907821be406584430e4a053c02b8549070e1afc1b6855b155a37a49b3808e829f002c92b83dd0a920e1c2ad836d029e3fe444694c08e4b027ca6144438302110c60e46cda1de0e1a221c0af0a92060437d80cb0d52002c92b83bf07ba0f0439e86cd08851c062898522815f032c0c083c10dea1be437d8701044a08ec126824b07024c7439081f107ba487400d91010ba610a4360853f0ac21ba40fe80ae8e43060406583c100165002335cc9105462dc229fcc570a7e3fc43358dd10a9a15844168c7703fa3f6c3c6845d091e054474c470183020e1c37d931d29811b3693784ca8d531c040f843e181c20f82322c09f013a0f744d592570c8917ee2de85fb1b9e176a1abc525112506061ab8181105e0d5a351cc8919a60f2461e469381aa035c33e466b8a7e495c8de8e148a8b15146ad43859e2643a424490e486af0d5c2ad838480a30a6402882948c3f3abc46b438581960f741ab838506da187c2b092570cca4874a594667a86e1a52332d3a31c5d187e065800a8c271994309435786ae155c30f4665944e4d247048a088cc33504320c5851ab1187e1c2835701961e54a4c849f07170f743204357870a) (ReplayFast.packedGroup 6 0x35c3094625853e148a309c1f11dba3a9c1459353001a1b548b5882f07560dc439292a520ae13e441091b10b421ef41ec83e501c603940408d45102612e4312413790ee0a3a006c1f10daa1c948b58397001a0ef409b80b70d8248742e9400d8daa45ac0f88ea7050a39a41f2800d2276184c41bd1b1103f168474e8f411e0e413c81a881f1f95003636a916b03e20e5c753828304fe0a1473483d90e4a415c33e85a501c603940ff8613001a0f9441b8027288d20de9e488131d3a3d02309c5110c25003682b81f10daa45ac39291b10019204e43990a32126204c835461f8c3e26aa312c30715d22be45658ad500c22bfa2f5c6db106d146e67b845d1aa1117e1b8851a87ff117c75b43a9a56a0ea4291437b9bba0ffc23e84210af50c461ff923d098508f636c837b0c4a09cc2e486f31e51016602c90b482fb189c2e4919704e64b6c275817d067a19ea0bec2730b921b64313919727e64a3496d84eb062208f420b85eb02fa4dfa2f1c5e31ea1188e36a86230dda1bdc76c88b90de217241398e7f251a105c11e48778daa153439287bd10af173c291432584ae3654192440b8b12102a42aceb10989214e7908f8f05863ef229bc53710a52126139862f074a499c77685410299211e3ca916f243a3dda421cb5104763eb241bc37125e920be8aa914f0299184e309878c801b487427c83d907ea44ec616800d27921314417844f0a4249ec128482fa56a453c8aa41f18a9a20bc36a872522d648742e981f1105e1c0c7538837039e0a0c2cd4837872644ec2348c2d165a1002410c82103e120be38183bd1d4e4dbc2cd482d8dee1bec204459ba4ce46ea0fac7091a0a4174009857f01c611a4137937f03ea00d401180bd04ae132ca2082908aff166c25a857e90431aec98b87f3a69a15da1bec01306f91f3e90e8fb922651efe13986d9279a49840a6437d970236145818be906fa329205bc5150a4202da09bc5111f7236cc2bb843b026d02de00d80b71955116e117845a8f331bbc1398799269a15dc3dec6d50f371aec35f87be8f3309cc83383a522f24e1a224c2730db2008c22490ef25350df6117837c8f2f0ef40f5920485cb2d2c1178bc280c30b9442480608f2b19440718eb122dd1b7636e8d7e8f1f18c47d1478d8a2215da3c3c29502d60e923bcc27320cd1dbe6d986a10aca112421b849f15c600ea3b6c355223e3d0a28dc51b281d0bae04e809905d51da605c801a8ea350fc291474fa81233fc6f5408381061d3a0ffd2a5255e0e9a0a2c14503fe05ba3a7c0b9089e017a396c65904724cd43a894088e570274a0840b5816a091c04293748e4b00d41b7826b25351c4e17392af051d1c0698f92ea8d5302dc7484647887e130a2b6d2a3133914ae0b68dd28a0f002c1bbc01302ef1b9c42e852b0a0e10a4413896502ee0ddc32c80bb077a45740d981710e260ff447f82251c2914ae0bb8dd306ed141e0bb894906ef1c940bb870103e61b7c373885b22a621740f58f4d0a462254283852b104e191c35485bf1c8e21541bb91b50ada2f348a689f48c8f36cc32347258dce10a442e882712ca1aa2380c177077a1b9c42e88270d52259421487008d531aa45f246478ada191c76493968e031c040d747238982148a390c3bd213e06bc2608701a5b2148a2d8c7010b623f7a380c1bf0386400a338c0f901e23c12336c6ad0df9191e3238bd88adb19b45ca43c190ba1b9a0cbc5bd27e105de0058013032e05dc36483c082ef065c0bb86710b7e383c21486e310ba465442a835907830f0461e419782ee15b432c83bb032e501ca068f2b0d92502c9c2456d8ce205dc2b68f251652161c3648c6116b919c60bb8e1b201e383a2b6ca7923f22a920b1c65b02c505de338865915fe327c89e83bb0ada065c38981771a9519c6380867117c91c065f28f25165229e43648dbb0dc3049c36bc55b13c51aa67928b7c8ce33c945b4858914f119b67928b288cd71c2488446698cd216142c38a6e8cd32d5c2c48a6c86fb0df472346479e4a2da2310c631104117f61a7862d1041174637d85fc84eb174413a442789ce109a309d1b327f1094690e82508bb7394492e45998026210a2c5c49f2025005e94080168a7f0c1433640c7809a031a28fc0f72231075e1f281d68a3b459c0a8451384fe441220ace550829142617c872289e30ef476844b78dde0eb4288929487234ab428e40a981da02a21c1c50926290da61de81eb081107c628881f126d50c960118caa8623189c410427586de09d216ed26123750abe0e78167074907d60e783a503ea06242cc814c84770d0c006421782060bba0f8c60f0aed06763828ed0832f1c2476841738836051e89882ae815f36bc0cb405d95ae2afa009c1f10a9a032c05781f10dae004c1b48273074e49140a3817300ba376c6d2819d01a222ec46b8929135607e44a841f1815e085c0f886f922ce004a10bc0af0196085c11d86ef00260da436c8273074e3bdc1ef80e106320b743968d930a7e372216ec36920ce09360a6934d0a3e15da11dc0af019608ec00983690db209cc1c8872d1b263bdc92283df1b921cdc0708319096e185a11dc2170c421aa410bc01306d202bc13990670db20e9c1c1817300ba032c6ed88f9042e4dac288855b075a16ec188858122ce1c041ef929d094e12f437d86f91b4a3fcc9d4822519d2))) (q (ReplayFast.packedGroup 6 0x166a09bc23d071204da02fc05f20ae159202fc05f02b502de0e2932680bf09cc2b286d504de09ac002805f0dda07c405d86f90366487405b9297030507c602f8005066102de2b286d50a2202da02fc27f050a09ac0f8876900bd07c6139921d0aca1b5413581f0847b07f49a48ebc83930904783415b82b608f473685650daa1bb437b84cb04e6159490e823d0daa09ac02b81c8847b159436a86ed0dee4874002826b047a36542e784ca847b1b54139826f04d60a641aa80ff00be07c622781c98a42072401d415b82b609ac8808511089e09cc32186d50d7e4e7c14282c70f9d07261b8915083070f7c9b8415b84d609cc32186d5243a02de2e986c11f7249ea002c00d02b6001431c84830baa0f941c68447047a3a348f184f900da522484290bb21b642543a6878b24c61d543d580b7050e42946f190d2816f3c24022843280db4acc0364005801a3b0c05b800d02b605f40e481f1030639b470c8f671ee2035c349905108fe436c0028c8106c9060e0ad800d016e07240f882970caa060c77041c9839208462268e6d1bcd07c612785e9253d072614786551b42060e9f69362816f02dc006415b801a3e1c13f8f5280bf017c00d40b7a7721592006c0590aae003202cc00d00b2021405a826b00ce330a05ac49f0035016600680590db209cc3c786310e4a0d0c14a844904ad016605a8059001a019c05b41379e0e413c84190d9218603bc00340b7868602dc1de8183261e0fd41d140b786860f9405b83f107ea04dc1af88370f1a062401a8856826f4c3c14a40b786860e940a6930f0a4600d42e78294816b0164006859d07ca02d41f883f51cd2060c05b40b580b20d0c10c827b05060d3c006859d090604dc234815b099a02d20c1c1af25b213f205ac31d0169056e3c681870edd02d62d080b521623c2486b909520da3f340e48307012a0bf4026918311d104de0068059026e167444a83e503e220da09bc33d227646049be4059801a016414b930f00cf1ac43cd405980b200340338e69073e0e5c2ce8137077a06bc96c930f0a460a64249821115ee1684985413787ca02de44a8836816b13e42d085350b6d019e02c83f3073e0e5c13583d9001a167403380b7016a440400d86c1086e174a05bc26b016e0a645f68324816f09ac2ce86a1016e4c3a033d13b185a47c40338513053212942908437028d019e03382990b9e1292033ce6904fe1a849ba91b12202094202cc00d26fa053408c84fc801b019c139800d00b20d34146808f0046009c0a6931723190166006805900ce1b6439281370e12056c6e682d304e6060c83387e50562189491942b1810207d690e927a83071c244d28e6d1b9a1b64392827307ca0e349a6814d0972008c083808f04ae16e4915856714f20b041d88e651f1e1d343c591bf0306256c1518f490fea410a006c0670db204dc384815b04e607d4234800d262e16e42768472801b019c09b815b03ea01640a681370e12056c6e683f102324d34006852327da06bc21484c1097229e41588af31a722a3a158c37d15e107d63848dcd0db21c941398fa303ea0a3a0adc06704e6016409b81f707ea48cc158808f053e056a158c05907ea019c36c872504e604dc14782b107e619aa158c3f503ee48cc0fac2570fee056e011814d271d019e02c81370e1200341c681f51b9a019c736815b069a0a1c146808f20a23dc4012802305a605347e692d512fe40120adc06702b61c246e6882d08120d2c73686432466421414890a501ae1a4c450847f21b6434c84a887b26621a0c19c87ae80cf056c1c682b1069e11a432184cd210a0a54784905100ce4aac0779095012a1d3417d9263248606e40db9005269a40da158c82d052e0d2c321415b8e1237341ec83e51cd208640ad8e6d05020a1413e882d056236741ff42b19ee2414484a83a9214a401483682f300ca06e419b415b9cd216a415883e5050609ec8288f09200a056c83680ef008606e43f842b18e12373410c8e6904d620b4158834b877e0ffa158c6430532056c6ca887b13c507d609b805903ee00341fa81f524660fcc321870910d107d602c813703ee07d47368f67011e015c142802708fa39a41fa85b5214a41b47b882c3069507d602c8e69073e0e5c1f983f5026e00342da939f272a190c14c90d70676401486282250a522eec675923119e1016609b800d00b21efc0fa4269a0fa137484141f5839e0cf41a787090806341482e864320a20ea40fa8e19050237ec3a841f5a1620cf41f2838d03ea0e9414a9085269a0ac481b826921290ea6266847f0cfa431426f90da83eb06ec0fa4059826e41742da83a900b21b64139946f27990ea6047873300460ea202cc1370e1234140068059069e11a41fd8643099a42c486b81c903ea0e8e1d2829506bf20d40a641f59e12018c86980f3043209ec84a906d012a0bf48138043242a4ca48c190c5247a0d7a02cc1370e1234146cf905d001a0f949bf805903ea211a0f8c3a3105d016632190b1214a48cc14c90d721a63c2417b80f1043201640e484d300c6425443d8095232504de2b2800d8ab21b548b5870303e20f6400687bd026e4f74071882f0c251f3e2d084f906ca0e2486c46138daa0eac1b887250f9d04de82b916b09f2210c00686d503e245ac417882123623a9c1f2813707ea0a3440f4137801a1ef475381370c4a) (q (ReplayFast.packedGroup 6 0x41f408180fb020201a4268848520ea3d5c81e907b210a0244201873b2496012484382f92572154c0db81b921060fee8118fed02d6489a024c10320ea01a484084d1020240f407d8f570122100c39d80f520f21d143b087a301ca0fec841804920fe22dc2b391eb0b5616a41ffc681224d01260819075020240f407d8f57012203d483c8e4b08320334839804907fd10960b58fec87f7040c83a80fb1eae4204080903d08061d143b084d101ca16b40de85030d020fea066cf15084a181c73340498092024484080d705e603342a99023210615e49e444039c220ffe145905e87f703ec7ab8091020240f408190752102134403480e501ae0354725828b20be012470882c30e7601fc07a82f320f241cc33c8f150a42181a1f8c115014e06440c443c99b4e3eda1dfcef321021044245886b20f50ec681e8ef3075305747db43a3858a1ed43d0439f83d6023a1cbd16b064a2d4427c823a871306cc14d8f72870b0d6c373944b10bd0dfe47485af0fad0a561e4829486bf4354863848521790cf625e8580823f514c9d4928f10da047a090c121202907560ea85c4855b49ec38b41778cae1adc35686b50d721bd474a9413049217b427c8177055a00f425e827184e20bba156c23b24890a5605d83c31ba606cc0e5888e84cf231494242438e0e4f8a0bbc5f10de61b0208ecb5b09f102862078dff2412029a021c0a110a6171a003c1eb000e04740bb828905060a341218ebd20763b9c021903c82ef04740f59050823b004c1a78343000e07ac2418295051a0a0471a8287077a05ac133843d023a367c20187870e06434c79b817720d904760f582ad04ce0ef408e81b4860f43d428c90f6823b0fdc8be811d0e46443a133c3bd03d6001c1468267036a0c1c2608c80860f0a041568187060e367c2a785a0860f0ef41fb866d1b264b2a156c1eb10790a560f5829501861c849f64295800e05540c883e5060e133427484ed067a018c077829503760774156877700061e9418281e0852b0cf418384e9000e0a54856433d9dfa0c1c27483e506fe001c2768f0501ee05540c881bb233a1ddc0ad8f0b1e06318c18183051dea0a0c1c241e1a1aa3c2c24490c6800f078400381eb1dce0a3482841e1800e078419e82671e010cf60f0833c869b21c4037433d851a4314133c4e91c6a11a20f0c1e1000e05540c8833d069e0f9420993d7069a1dfc13387ed0fde1d648cf8389233a06ec0dc835f1df90d361a6828d05020a1c83690852656436a1a6cf0b0bf23c241418ef284cf0d3c19e81e127ae104c003815503220f943bf87ed0fde1d648cf8267071246740dc835f069a3b7a1c4cf0521aa0a0414390811ce241a2133c155071a099c8ce8f0521aa0a043fc908084cf0e3406481b904ce0e241afc28d06bd0e2676f839d1de50d3629e924e83c3001c1bf886e800f0dfc0f5815503220d3419e83e500e60e5c1c492eb0e6a1d641cf81dd037606dc0f090312156026c436823509d2433c29e90bf000e493c1ce907e83c305540f5838925d61cd43ac83e503220e7c0f085a903ba06ec39787a323821ff41cb8343074625bc29285a10ace22da1d1c5a900e614f4927838d0b4a13a4854839d233241f43a6908c873f05540f5838925d61cc492581911bf20e7c1d184ed08d202647a443a383d6414a1cfc19102aa07ac1c492eb0e62492c6fc839f20923d24274809908d10e7e0f58007207a0a0c828439783d601cc0b7438981de03cc826437f813e139423443079b3e4cca0bbcfa902ee13dc1838c1282ef31440bb8c4286fb159c2d0435f82d640121a5c03b24f648fa19cc6431f990cde1518dbd0fa50cc631e8d9902da0c52192c63d06910c667ae8a68860f2e1c1178b1a85fb00842fd42fb82123e6a0ebc37f00f107560aa8ae103ae0754666412194ba07540908cd084ef141c36c827685a748c463342778a0e09dc35d85230852141c13b85bb111509de328862d05f609cc13b82d325b6185c220844f087613ac9c88e59252a0f7c76742fb8e0e3a2c88742d38c5a09cc29186b70d7e14449c8921f0d3a12c2160cf031e0e15cc77142138426004c12b41638e0a19440b1869a85631eb43e34295891242a2137c6091c3d098e26787dc84a312149c14043a09a03cc1028e252032414c18180430bea180c306826323821cbc973815504a215048aa4043a09a03cc112806300e6125c6ef8dbf209e412c269809704de010c91e85411fc209440e391d88087025c82684d3008601cc82382432672389c8c1872f0b2209ee3d1869084df0964147830320a613ac346911684a303cc0398e9d25cd093e8ee87fd0a5213747d7881a849b011403c896301de40fa120c9c1146108f69de81b483e311fc23e80d7240d060e7b48ec709123db20adc06300d23c0209bc4e109be430a02fc05f000a159409b88490c5e1e649d386f70c5e1b5439287bd000a148ca1f88770e9e00dc94e8297246639b406b91c2826f04dc02f80050aca1ef42918057011e0b8c2cd4137800a017c2b281370daa1c943de852302b60f0ca1d83a5262e0eac94691a922b64a7494b8d8b266a0a3a0adc877030504de002805f0aca1ef40ad813683070a3c94e859a82b71b5412683a50756183c8ad857c826f00140fe805f0aca1ef40ad86d50e4a168490e8fb90076499c1ef8319026d056e23f80e107be) (ReplayFast.packedGroup 6 0x220c08b815320f20dbc7db804112d601e483e872f09a20b5407f935b20ea0ace83f809701e907be001804900021af43598e4b02aa45549db400381aa035c6168f5702023bcc0688dc520ea000400182bb05860afc82f9073042a0aca066c5670199005e00086b30d7e035415d82bf002d0336348907e809307bc024853920f90126024907b210214948fe87e9249603320f7c525009241ec8408ef30a7241f4022835c8093420402484d112d641f200bc01720e507a677980b7803e4bb2024c5250002420405b85390a7a41f47f683c900923bcc1ca8e13207a44dc2da80ab2046183c0f481ef259901261e4907d0002007c07280d701aa040c0809075207a06e400882f905e6421c8398049043e0acc6cb83490cf50f261d5810107c640f21d5cef302b23eda05bd07901a2035c06a83c9207a371483a82f707563d5c0808ef3007e024400f80e50a7a02dc7f643c9a0f2149400f80e503760f24779810320ea0bdc29c853d20fa3fb400883e382ae3eda1e4c39521010eae84080fb01fa3bcc81e83958a720e5483e4105899e41fa066c0fb087a3d5a000c001020a41f40668f5707c60eac83d83c90807128c84243c9a102040c83a801f0792421c3418ecd1a1a201434c924b08050f2684084d1003e03941e491eb245616a429284ff223647f21e4c40d003e159c20e90230af241fc91c852507911076080903d003e03940ca875e87570f8c0819075019a3d5c840810520fa007c1d5905f1c221d143b08ecd210e012484243ab87c603347ab810520fa000400f8e4b07560f26080903d2102134400f80e523de16a427f880524960f221d5c49f0a7614f429983ab0d8217942a685de87c703347ab810520fa3bcc84084d1003e03941f1899c87e314948fe43e3807e1cc439c924b0ec2029c2c484fe85ab3d5c779908109a2007c07282d5100e13fc2d79080819b007c07d80fd1de640f41d892ed2102041483e84d1003e039439787390ec2033428043958a4a14f42288fec819b1ff4000810501f603f41d880cd20f640f407f90751de6420483e84d100d2007c3408683210e421424e821320f2126c2fa9373097a41fa109c3c707ce03d40e7892e819b03fc83a80fb1de6420483e84d1003e039406b80d5008a084c4b480790bea1cbc39c92150ec2033434086830cf2421a066d0810ffa47f429280fd207a03fc83a84d100d2007c0728e4b267a141483f85a906f2408c04981b701ea4c14a0b9079210e0334839421381f603fc14b41059c96035c00090850a72125c1ca8ddc80030004054d08301aa035c84085ad207a30b47ab810520ea10cc06a80d7210216b481e8c2d1eae04047798003803e15b43dd4001a106000483e80031eae02a481e808b8202022a054c09100d24204269801f01ca084c054908109a60fc4779810320ea0bcc83983e3100a492c70893db20bd02a684380a920ea041481e841982063bcc1f8d08109a6007c072935705ab007c90a83a901cd084e2a993ac81530244034908109a6007c07282f90d061f3428f8805100640f492587a5102204040e390231de63fb401f83f08007000483e80692106007c84080ff01fa41d481e800320fe025c054908705f21a0c28f40a981f63bcc8409083003e084c054907a8427134c93840a9a0fe025c07e903d037a03fc83a80fb1de601a4840801f042641cc17987eb0152147a109c05b20fe03fc07d8ef32102106422382d5083a084a223cef30d2e417a20cd08109a6007c072872f0e721ff43b093730a0a02a62fa86810d25000e00187390ec2007c84084d30151000e07d8ef300064202000d08308320002001c4bd000510de90a899c8833420426983e3100e201490a924b083241d407f8105086e3d5a20cc01f05f210647ab899d1de610f60808437879240f220cc0fb1de6421484390812032000e99c907a8003420484184d300023d5c07d80fd07c63bcc031903d2102134c00f80e51006000c4088155276e408c2a0934c87c7007c84080a981ca13fa001c063100e200c90a8553000601e2000d0812106134c00f80e5012200047f68065038e4ada000d0812106134c00f8001207a04048918ef281173bcc01f908109a6007c41540018122420484184d3003e03541f185250832154c03180011de6040c83a808b20fe02a4219c2bb05860afc82f8d3720e5022e0318ef301161cf220cc01f210203949d643e3a10606f4048908109a6007c07292b7003e018c779808b0a82254a1dfc0651fd9007e84284190906420406b83e304de18242a08539077e36fc7f69083020603ec080801f00ca41d47ab903d08061cec2a982f309de41ca1f1c4192102039406b8e4b210e10cc841843720f621ac20b8bff0bea118429285411fda01940e3843d07c641d407f81051eae40f49db85ad1f6e067c46392fa87c7019484190872102039406a80d1063a1a0c2238f5700b603f493d903d07c6073c83c894f0a7d111e84090870d06420c0e3806509aa0394048853f20f23c545389072887b420426a80e5020603ec83a8f5705f2024495d8402886f10cc841908109aa03942458ef3020603ec08090751eae40f434184030b5a47ea219d08109aa106424180e501ae25ac2ba853920f641fc23c848b012e00dc0138ef31bd2040c07d8e73207a41d47ab8fed08060be403281b92575106684080e50822))))) (q (q (q (ReplayFast.packedGroup 6 0x3edc81180a11de610440ac80411fda02a410080cd016e41ec206804103560d5c04c815502a2147400240cd808a40f40aa81c32106407c29e81190fe6168205bcef30126392c26083f907fa41e483a82f7230502c683a935520e502a67db80a11de616a4020804b08224c3483e40a180120554045c4031cd901fe0348001053e0a2c83d905f081a013c8fe87e90eaa46943888431045604c2025c00902aa012c24c8e6c80973edc779804b20f605540ac8fed0a8201fc043c497210901fe9a6902302a2392c033848b0e7a216483f84e92106160c2b98cf48097011481e81551c963edc0ac8fed0a820124249815100ce48f400bd135210900260048fed0756005c045907a8013005c83d804b010e022c77980090822011481e8f5702aa01fa045c0450e6640f203fc14d005e01fc03dc00100f500260438fb71eae05549a6902303320534083801720f6124c1ea873d2106002483f4087a10a3d5c00b907b008a40f40aa8001053e3bcc2a0853d082209a403d404b802e41ec022903d0e66005c83d82971de6012c7ab8045207a05540008e4b0b2a3edc0ac8fed010e41f4268807b807e01ec398924b01da029c41581910b5207ea043c4170092150429080868097011481e81550002392c2419233053e3bcc20884170a423edc0ac8fed0092150404340179eae03b40aa8001002e120c242848b20fa3bcc842828b011e0a3482f802720ea0b0c70886770e86421c8f282f92199005e7ab8429002e022c1228ef30096011481e807f267220ac398924b0b12381a045c0171de641d47ab84370e7e201c3dd8e111d9a0aec15f905f210e4fa48394087a26a11f200bcf57002e009c02a905f010e4212044d2b51fd9021e02584a3051a41d4708873f0e8a1f8c3b08ecd210e19dc7cf907c802f055400b407f89aa134c843830d2105011602283e31fd901161d48ef302aa0114842908100df000414f907b269a14944c084a305160a3483e8e6d20be41d47ab82c3075d01161d48ef302aa00ae01581190002007c291402b88064b0c8418fb70002007c83d804f2046064c7258e191cda417c7ab80e9014241fc842828d20ea203420290790e76052c0a68e730a6e41f4134842700d2204417c9086803f0a7c24f805728860a1c91940178002100c047400389164202000c003008a3d5c07d83b1008a3d5c07d8ef300c603fc83a80172106000c81e81bd210216b401584d30002007c07292ed0e5e1cd439c87590ec237cc0f287db20460c8c40840459f6e420400b9083000640f42d684d3003e0394023819f2416029a015c01700021afc2b3857d005606443078000805701140154049822e150495a4045802e02a2015c045207a00ac7ab80170116420a022c02b1eae420400b908309a6000400f80e50b5a06f40249079008a3fb4037907b00fe164c40c91ff25f63eda03fc0172106035c292852917fe41f2037d20b1c0d012600b9083210216b40158f57009210e41f3841920e9012600b9083210216b4269801f01ca37d2015d081002e420c2698001003e039407d80ff01fa3bcc83a903d00c616b40de802b008a41e40e783e705ee10e43bb881504264d8440885931272408c29285632699011608b81bd11060e64292814b0b2605543b1878103bd00ae8408017210603f481e85ad01f603947f693b7275e1dec90a81e8802f000400f908101ca0124001903d05e601bc83d807f1de607bc12680450e5e1cc439a80bf24961d6400b90230056381c91081df1eae16a407f91af20ea159c1f3817f20f2044416a402b800640f400b902303263eda00bc06f20f6007c001807f03de3bcc126872f0f46005c00090810236063401580cc80ff005c001903d000203ec7ab807f032a183c811407f80de41ec84080fb1eae005c0008049000640f41798e070e7602fc03f88830c1e48ac7f690f3204501fe84080fb1eae01bc83d8e070e821d640819075002e00040248003207a0bcc35e86b3003e03947259079039e0d241f38089157607748aa82dd1fda04e4549401780de000c00b807f01f606c48ba407f802e408c0c8806f20f600040248003207a0bcc00f908101ca3bcc0f7824d008a2004397873524423d5c05f875901fe077c83a85a907ce46bc83c8567110605fc0888fec802f0644037907b2102005c77981ef100202c47ab4017832201bc83d80010092000c81e82f30d7a1acc00f908101ca392c08180fb20ea3d5c0258e07002e1d043a187450eb247943b08ecd210e0d3483c83e705ee078c0ee833302aa13d48aa83bf00fd01be0008049000640f4179801f2102039405b8ef3020603ec83a8f57012225ac24f907d00d213440a980871f6e06b40238017014a1cec10987a520f20be40379086810f000c81e80b71de603ec7ab8153093e040c0248001003e0d244418fed0792021c4df4349a0ea40f483c81cf15710bce0dd81b920f20b564418fec82a7067c7db40b7800640f40a98fed037201cc0f7806300024204072896b20fa134416a80ff20ea02dc90a941720e6087c1798097012641fc811811b26b50bce0008073000640f44b5907d05aa03fc83a806302a63fb40dc908109a203940f780b7242a505c83982f31e2a41e2179c073000640f44b5907d05aa03fc83a908109a207bc03180f50e5e07a20a9c07303de018c001903d0092000400f908101ca) (q (ReplayFast.packedGroup 6 0x6e41fd40fd8d0217d417886631b86421a064d07b0032004483f805320fa135c7db80090b52420407b80ff09fe3bcc402880924961d646d38f57284639b40c8816b275e3fb2060c07b002241fc029907d0826135c3f4923b100e02842d482552101028691a801120fe0df4256407b80a641f4008907f01823eda00cc05320fa004483f8fb709060064050807b0183149429e896f03ae3fb2050c01920f6004483f80090b52420407f80a080f741ec008907f0012420484284a31de6258c39787a306fa1a42029c0870a7213a423c842112d6148a008cfb700f640f40088f57002b067c046401180f640f40649083037a420403d903d0192420c2d684d3036203dc25f801520f600240008e4b02ea06440f283e50022063c397880312c613fc2818ef309061a04029926f1cda05e428b85550e8d0046840807b207a032484185ad09a6004483e80f7032a1cf427f849901823bca064c01120fa01ec81e8fb70aea03f4241849920463bcc9928567019105d603d903d01ee002484181b10b5a077a07ec53901f900467db807b207a00448118193036e024c0f19081013e0024000817505e2038a0bac4d100d203dc2d782e8802307a40f19081002a41ec24284d100f640f407b84bf013e00240008e4b01c60bc40ba81a90dfa16cc1bc85250a7a3fb40dc801082eb078c000809f03d2038c17885792102005483d848509a201ec81e80f70012244c7f681b902ea00420f4d081002a41ec24284d100f640f407b8fb70012420c0d881bd0b5a077c27f8193100e0304811923b1de604fc8fe41e3a102005483d848509a201ec81e80f71f6e002427284b5210606c40de85ad03be13fc0c881931006408c1278f1b1fd9075e89c92fa8363005483d80090ef61ddc90a818f12c63bcc0d8907d09321cf20d8c777031e0654004801520f61dec90a89631de648ec841807b207a47f409f8111049e00ae0158fec832b005483d8483090a1cf483e407ba102065403d907d010e1cf203dc009002a41ec03d8ef312c61ce43b0872f0ffa48540798063032a21140d88fed019a408c04981d7038638a484141d789a2005483d809f0002490c17880e309ce421c3318250836313440ca80890012005483d807b1de6258c39791dd242a03cc03180011036420c2da83792702408c1788093037e490a044cfb7020e04240444195802a41ec004818f0e5e258c779807b82da01ea0c7c525002a41ec3fe91dd23fa41f429c803f210501ee03d808b1ead01ee00a8f4d1f6e01ec81181990119039e779807da0ea0a34842407b819a3fb49ac9083038e3edc08480650122005483d804f0012000484080ed00f6134c83e84e30e7a4a3c241849905e2476403e407b890a134440d85290eca4afc43040159f6e002425e8f57002a01ec83e9081011a03b40cf8199207a408c3998ef30822075c39780cd1fda093c9ac9082819b045495a40c989d2107c9e440b19c7601e2046c0cd011a0a2c842408d9f6e03240848fed0216408c05880cd01ce063c0468a0a831f05aca1f40e7819a3edc06481091fda02c4000816b053d03367798fb7210203b402380091081032684080ed1f6e011c0048816816342047db8047001241ec4008e071de61cfc91d8757025a3edc084810b1fda408c0b58981269a0fc483e407b89261cf2038c4170aca148403886c0807f3edc00485250a823d7c7f64015802a006624e9084802b14947db8009003200542ba854121063fb40e392a90eba44dc925873501ce3bcc39980cc8033420400c80c91de50066058803f003240f201fcfb7033e00fa00cc52520fa02c407680091f6e011c03c87390ec2134439787fd08ca00640c78fed02d241f4268807a831f0024709913709a2027c7db80011eaa206c83c9083270208d41859087276241d2064c4bd1eae02c483e84d10a4a000402b808f1f6e0024399816b207a3fb46d381b901921cea058c5251f6e000420884bd0e66007c7ab903d02d6369c7f6873f23fe4bea00ac4830aea120c39e80012106063c05880570029063e241873d0a4a138c25e90811eae03b4269818f0a823fb20c7c0911f6e00240008109038e37b4178928e819b369c81e40b19de6120c39e85251f6e01040049023097a42040668f5701da3fb40cc80b1014d054e37f862d12a904fe292852902224d347f641319f6e00243b983e71eae079425e82b30eed04462948424820b063c03c41038322508a07fc963263e098a07ec4e90b4d03a625e810509fd03362a0841080fb3bcc004807c81931ff48ee8465003204fa01fc0f7001200fc3c840c181ee002438040b192f602aa054cef30012208a050c4031de5012e00485a11e82420a022c013000a0542004d0810142012c83e84d10012011481e81550002392c05485a903f202dc0588ef308220304066815500020284022903d015207e405880c101921c241f28e4b001202dc025907d0576096c17082df20ea0cb422340b1815216a4050804b20fa13440048045207a05540008e4b016e3bcc20880f30162033685a8fb70046016c0ac84ff20f63fb4403840d029a48ec29284648163392c0008155008a40f400480a1015202dc77980f30e120f94025907d09a201a4170825b20be0b6416f80b0816f182c93740a98142011481e8155000207ea050c04b20fa13440048045207a05540008e4b034e) (ReplayFast.packedGroup 6 0xa600084e921063fb40e380191de603cc84380e100c6005481e801120fe025c7db800900521cbc90a91dd24da0bec83c838d07b500a600c8ef301e63edc020800900ed007e00f80191de642040798fb700820004004896b2106202c01f401f803e00048428e4b247a1834301862f00e1007e00090852032105c00880091c96152491e84790c1a180c290855b01c21b0451b8f59123500660008015207a004424c816d0e6639b426240018032000400a903d032202347ab81ab034e120c2088d7d1bd10066840801901e603e40734019802a40f400c80091f6e004483f801f20fa25bc95f873925223bcc0b38001032202347ab81a72046042c840809700fe4212000c01f003241f400a903d002241fc7db8009210200048928ef30822010407980b08003420400a903d00323edc0008e4b0b5200a40b380b71eae02340cc902300de4212014d081002241fc83e84d71de610447db8009008203cc082401f803e149400a903d0032000472592b502d200bc08c8117008a047a00fc525002a40f400c801120fe3edc0048191003e3bcc02092b502d202240668119204600a42da9083210210440e1857301e62612014c5770095007e2928015207a00640008e4b02ce05440a68ddb005e008c04780050aae4fd200cd07d002a40f40008fed0032007c294908302da10d40c8808b011a3d5a00fc0191f6e3fb4084801120fe41f420984d700d2005481e8097005225bc00f875d246a492c45b84af0ace00ac84185732046014c0c881a71eae011c05380eb015a1c4483a82bb04060a848d1907280a7005481e84831c7e0632015d07d002241fc7f68029003e1d7491a88b712de0064842828b20be00ac2b89022805701a4008907f012e3edc0848413009a1c4400a903d246a22dc2b38483000200ac72e8fb7009a46949258015207a00240c881a702563d5c11380ac805745ec8d88023073d007e008907f20fa3fb420984d700323edc0848069012e00240a0881b01563d541c69083204641e4842828b20be013400f84af0ff61c541038c6f20e5007e000809b046a004400f40299f6e0424008907f0826135c00480010fd21fb491a9137095e050440d80ab1eaa0e34841902320f2026c11a801f98de246a00ccfed20fa004483f8fb700123bcc020801f082200644b7401f9de63fb483e85250a52420c2088015207a16d47db8041002241fc83e841309ae002484080f300f21cbc39c87fd0f461d843bf88b7095e140432e856723da421a00cc7ed257e44dc39c88ab2551005600a8f570052006403280631fda02847794019803242042d680f7002241fc26c81bd012e3edc004801f03420ba200fc0151eae00ac83d8029003242042d680f7002241fc26c81bd0012014c7f6805b003e01f484382f905fe41d483980a907da1a040c885032116077a00fc029002a3d5c83e801f082202860b58e6c803f004483f8413242a48ec84080f71f6e0024968801f25223bca03ec4170a82462a02dc0151eae00ac83d805b0132006484085ad01ee06f42c6801120fe3edc00480010ef6201c0ef81e5224e06440c98323017a408c83a82d105b6045478d83911cea15ea029c019210216b407b81bd1f6e0024029907501421a04054908700fa47fc3bd80c480fb3edc084802b20f600a400c800900f902a617880151eae00ac83d80011c960c1417f907920e60b4426093ed06a902867db8109005641ec00c90810b5a03dc008907f09b206f40048503100e20248ff875925f604f440d81e50a4a0e3483e83e5079e2ffc1f0907880a73edc084802b20f600a400c90810b5a03dc008907f09b206f404b80090a12421c0298503100e47fc03ed2fb103614949b2907c80a73edc084802b20f6006484085ad01ee06f40048323210a079480c877b20fa47fc40d402b805200547ab8019210216b407b801120fe13640de80971f6e002407f8ef31cda00ac242908520fa05ac1468fed20ea01940848509210e09bc292803f1bda1d94178876107fe2382015c42901ee13fc40487590206077a014c019210216b407b801120fe13647db8483005241ec027840f059900a624180151eae006484085ad01ee127c054880701d1007e00c813f0a5204440154019a106004483f80971f6e0024029907d00d2135c00c801f2102005420880f7090a3d5c0ba907b210a39b4146828b02d641d482f8fed021201f483c8871210e0be4341802908ba393203ec0f7002241fc04b813109ee01ee3e880f50f4d007e0048fb72106007c779804101de01e439c87610e5e014c83e9081002a3d5c03d8fed037201f203dd083014200547ab805b0132420400c807b19e6014c83e801120fe135c20980091f6e007c779804101de01e439787fd08ce1b2c39c876100d2025c0008e4b00fa06dc17981bb204641e408a8de1046a0e84843841b0bee00ec101870d021a043c355932c80fb0264008907f09ae104c3fe846700d2025c00087a505e2038c27690870cc6140200fc0a100fa00042ad801e80fb00547ab908102ea01ec008907f00a641f426b8069012e0304276908700fa0be474f40c1813203dc008907f0826135c03480970002167c071856705e2248200ac0151f6d0286008907f00a641f426b841300f641ec06480a1100a1cc4060846700d2072c04b80092102093407b933d1de603f495c8175836e))) (q (ReplayFast.packedGroup 6 0x238c04980951d5a08bc1128f87127503764d788f6819b15343c640a18026238a040c0970122025437788b3017636dc0408dc0808b01142ac89b281033de48be406da36622ca022c991008a004c2c288eb0126025448c89af1d5a1f2411287891f0e25f46898972808b004c49588f7135e1f243c48511135a344c6d689a08073162444f40238a0e008c6ed8f2517b2011421485850071011679286e710ba209c021c96517c900e66d98bd28047008c7928013151d00960098f2517b1008e79285890141004601280810022055403687c1004a008c31f8039008611c431a862d018649dc1c9850f0db644ec61686511f72487426383f9055a0e6c1a5404382aa159201cc155004a004406185491cb20012008c0cd00da1f0431a863f0bbe38f40aa80250046030c316834f07ca1a0400881f7007203fc2da8671278e4dec74984d30a9223b4163830f0306024402182f1066a479472284631dbd010e1a787948073030c2a48044802305540668023072644ec03687c1004a030c316863f0c6a0d3c1f286810aca143c07183bb07e6148c15a942910d6056c008828f04f200d401c82030a86086c0c48ff9008614ec2d880dd1d2603fc17b832f0f521e9c5ac924b01d63be43f08ee281d703c43dd8e211ed500460aa913b0a1e148c4358393056a030c13f801110ae01ac000803504060854943818924fa16c406e84a90cfe3fe41e580eb01ff3f047fa81591df503ae0ad80ff01d603c476340ff866a1eac3d392630f4a49cc80540e381864c82066c0250103030c383942c804700943e0862d0c6a0d3c3838dcd039e030c0aa8e9d00460e741cc83a1051e20bc008850f028d008e0a58035004639a443f40258f8218fc1a78155004a02040e785e1109a0a7a040c7c10c7e05547368101053e483a012c63f1cda18b41a780cd00ae2154145863f1cda4a9c1a7862d019a009415b808105fa0a1407f810307b2038a081c31b074903fe1a7863f0c5a033402b8e6d0d16132a066c2fd011e035c08081cf25320d02036c34f02aa415c31491650c7a0c943698315019a054407f945b02aa01b45aa8e6d10f503fe73681f100da040c07f887b1639040e736887b164503fe736806d10f6387458d40cd8c52415c31e8e3d069e1c1c066869f0c764dfc149935e80db086403640a981522f62079c5171672487407940f58e66023c07d81b481e703cc1a1850f1f7202ec32c809b0a2e01bc01d818708963de493a40f38a9e152428b86590176374c11e92d71cfa112a073c73326f501be96082ee807b152c2a7803d00de153407a86db0a1e039c07480ff0206051c0b984230486190c07941038de237347b380c281ff03a4073854f007a01bc07a86db0a1e01544b8913102e6407498040f3990203ca074c0e70a9e00f403780f50db6143c07480ff02e6148a07fc6db00ab015406140e981ce153c2a480e90de2373476e80c281d300f403780f50db6143c0b98f4c81cf00f412382730bd6039c32c80f5263a5162073c03d0a9e143c85c80e701d200cc01b80c3051609f423a40e981fe152407440ff81ae03f670c80c281d31bbc35a86db2542168c2a3839d01860a2c30d40e7807a03d436d854128e2030a01ec54f0a96143c291803d01ce09cca1f403d8a2e143c07486f30a4609c407e84bd248a00f207ec6f3068629f417740e98cb2039c28b825f01ea25c430286db0a1e3d347dc85eb0e91039e28b80f500de153407386430ca60d1c17382ef1cda030c36d850f12e208842e9841b0a45039e2a4806f0a9a03d436d85170a1e196490e80e912e244242e98221043a0b9c07383f726c503a628b850f0de61544291805701d101be287806f08a6148a037c0f500de25c42e585170cae092412f81d9029236ac2f58ea301fa0a0ca4440fd8492173495294a081eb03d432c921d263a49ea07ac50f1f7103ce321846e81d339b410b808e81cf0d1c38540e18d9e34ca067c4152055033606a80d706a649e2064c5871599031631b8d16818311f423f803906d502f6649838317bd02de3638b548163004c5f340ad844a0972054c7d3191102860098bd8811b144419e8db281174a1464440899c8e2f92043cf5d0faa212c90c407f8d92328a03ec0130a9a157402f40798902047203bc11b06e500a6362802880cb2574032405580aa1a52038c8bd072101be378817680cf340403386371ea5019e687806380c61b9a032c0f7019d018e42e87b304ce31b202dc3d11de1014e37c876c809f08bc2df835b05464a1475688a50f6e1ec402786150f12497c49982c50c92193440e80eb03320c1426d81c12499012e70881850349012635183dd201100fe7d98fcc8057004c1e240298d9634ca013c0131725007e3578ee080330d3c979401789064e542a48601241e1cf47368360802b0f0c05d83891689004601c802704ad00269888f0a8007125491e40018006021c000400380323bcc00a907b0006005c84180111f6e0064779804100020024945803e802f004429c8000802300040088479084200542914011802a41ec00c8ef30002004483f800909d24204841848b12c603fc679872f0b1e09ea00ac001082e007c2928479231648f400a903d1c9600a4024816902a2019c00b4029800213a484180191de642040799087099a3edc020801120fe025c0048fed038e00a483a82f925bd) (q (ReplayFast.packedGroup 6 0x518c8b040cd99f22f0c2c48acb019a340460d82e5052a31b2066c0ad230e018a056cd07010f0334031870300ca02b402584f1010d02b60568062819b018c09e80cd009602b62c280ac819b018c2ac86ef12be32d42fa806500c633e42888589159602ec1e18db90ac23ee442780cd145e061c0ed84f906ca00ec03793bd20a504f66368b4b00262f0c1ad93bf00cd021e56585890159019609581490cb22d2c09e8cb500ca306c0438d0d18ae1d2a043c6fb0de6371c031406580c604fc32c8b4b027a32d419380871eba0c643ea884b1f320fa487f830509aa019209ec6590282032c5f2813d00c645ac0a086551a02305c5a491f31a05052632a8d00828304f437d81411a1a032c031916b00220cc451741418d0204f406581411a022f0c60d835923ee19645a5414180c645ac31b846e827b196409e413fa0ae343209ec0630daa04f48e78d00827b032c5e18d0b18da51445a540ad8ab233e2031c0131786343c0318d010dce21744138d0b12ca10a40568acb026b161c098cdb3009502b668086e710ba209c6858965085216fc0099231015a0b92031cd0f00c604ae0098bc280db3e0403641258d52095a08fc00706d1007e31986ff003e1bb206dc0db0b49022e0458bd8823b0e8c644411b8b9205f431380332319045ea038f25202d04566ac80d380462da202ac6b900aa38e203dc0ff01a500e601c807a822300e475d410f807204d2063c039018d043601c926c820b00e4479410380721c6a080c0390e3103fe01c871081e300e438640eb80724d2a071c0392571037601c924281af00e48e940b580721c72052c0390e29028601c870e812f3a740b78a60812b00f42b2409381ae461425040918d96116a042c22f1cae4092030c0150f8633f2025c0611a9e012c2ae8cf480c302140308d41009633d47c3854b044a4fdc04a406180c23c945ae4061812235040258cf50aae34f448480608123012c67a85571a7a48c40488cc9044a3e0c47f831d068e0dfc6a64091a46208940258cf506ee0d0c3108c831a8e45c442e87c50aae00547c140618b122b72025c0611a9e158402540618dce2174413809300c2353404b8b5d068e02446a3862d04e63a546a582912866350204bc0611a9a004c5e98f2525f23502048c03901260e340098bd30dce218c3c2885d0f66012c4c1809715ba04942a784b31a2a350422e819701223cc4181842d0856083c293409780c235340258093071a004c5e992f91a8250d404840618dce218c39380611992352c0508d4726362d744e280968143024c37388630e4e018466480a11a823a548cb8f1716b9028601c85f500262f4c373885d0f66012c04982730002083c1c682650f16352c41c88271306391c7ae80910b8216fc112823316ba10a43888209024a2b7204bcadd0096156c660409380262f4c36f8c3301263fdc4628d4080c3012c0098bd30dce21743d9883900c207ac99f8d4d012e089464180a11a8208bc6e98b5c814324249e98b5d1a8e486c6a540978026025c5e940618dce21743d9801317a6025c0098bd3044a3e1c6a0822f16ba398c7c1404b80262f4c51e80611a9e012c56e81270dce21743d987d3190502567248c828097012c66480611a9e004c5e98095044a3e1c6a08f2528562d7204ac0611a9e004c5e986e710ba1ecc04b404b80c2353c0098a3d17a6120c0258d3d1f06025411286e710be217435388271e9e10a42ee844d1a8102567c38d411e4a1b9c5ae88670f3a079a025c01317a601846a78a3d270a1b9442e886510ce1dd43d987290f3a025456e8e5303a6049c092906f1e8a057c1f5861d038a0bdc1eb87cb237e492c025409580c2353c00993850dca21743d98bd3012a35047c38225012f4a14641409580c2353c9c286e510ba004c5e98f5d16ba0e14641406180c2025466440618ab234f42a68d15002628f48b580111a8e01846a640958ab2153468a8a3d07ca025c6a690571866025469e40978a9a34542ac8d3d012e02849d38d4700c301846a540a18ab2153468a8483130e1bdc37886eb00fa479c3118d4708fa387204bc5591a7a332451e8d151866025673b8c828127141c6a74091986615846a78f2516ba00f468a8f851a9502160098bd2810300e40dc810925f637b43ae91ff24961dec052831f03b901fe2b28085016901b600980ea809f00e402740458df6507a01cc039008a26b441d8d12807326b4022883b008a00e41f2800b00da269c32593e5134101b604b80950b86193201cc0390dce011201cc07f00da00e442e801310721f140498d13010100e642e87c50122249c383864f137a32242c2891909e200e2048c01301b901b603f80a1008a0ddc4d0809101e201b4a3380e281e3004c47b40e390ba1f144d78c89121200e2048c04506ee217407889a1107202548dc89a70caa032c7ca87b30f3e024407188c28123024404a82c881e301141bb885d0f3e024404a899511aa231416440e3a04a22fa050c07f10ba02849ae88391a26038a075c03d0019038e3e2808181d62f92036c08100d90286009885d0142038c5f2885d0f8a03ae4d7892281c720e402280951a22192c9f289a681431f140098093923e23ba03fc07f1192245c009809280ff03ac022807f0dc61b1c01e893480ff02841ba88fd008a01fc3e380e281d721743e2801301c7238c4d789168127) (ReplayFast.packedGroup 6 0x2d4009801113be2d8c99f94be816b004c008855b13bd021e00981ed0047010c00b83770dce2174413885b0b7e25947238429044a4cec2fe808700462c5459b8b790d8a4c4a043c043002e0d3c373816310b9010e0218b7d00861b9c043885d104e216c2df896508522cdc9898f4d016d02c62bd804a810f004c58a8043802e0ddc373885d10721f144138f5d0086021c0098be50112259432f865d046208a447a8be304e600045d38e7128aa0a8c3c5840f246a03fc256836702f60eda043c6e710ba3d7405840438dce21747ae80b1002e004c37388630e4e1a1c34280f910ba3d7441c882707ca2f94044945d1c15005e00980b5010e008c0218191002e141c1c686e71e4a2174431886717ce209c3cf87850e4e1e7487f91d1234e3e640dd80f7060a135479280230b522e9c47a80dd01c6035c075926324961d6c3b084ff01a619bc36285bd041a374424288510bfd034e4b282a31c0e35da066c829009502d605a8013177102d679280879686004c58a86e710ce1e744318727002e2dfc043832b07de03dc3444087802e1b9c42e87c510ce1e7459b835b02f2021c3d987d302ee209c0669231046608ac46c8b7f01be029443187271072040c078810d016a1a14267923716f902d600b85a901a61b9c42e87b3166e1f4c0bb88d9246208cc1158827019a02d4964810123aa2dfc3e2819109c2197c26f8de51a8605fc2b7880f0a922d52086c687021a1a22078c0df11b20d6c0bc8103016a4b2407887df07660aac4b29097085d05e61e683eb036e0ed206fc32301bd03362e080cc82ef048c36b41498d8e0e0a08bc511075a36cc90e8fb9085249ec0a485d8810f2cdc28386e710ba209c0098b6911b62c542c293c100962de43778511243a36cc7dc86652529005e00b80d30b52008c53c80170b12034a00bc3c1104e194400580550026005c0118f5d0ab62f94895896502c610a4a1e85490c8d005e00580550ca209dc1e08827010e156c895811702ee10a49078601002e20c475b921d2259021e009827707822c542ea81770096161464493c1010d05de4138f6f022f25945ba40d381a6010e373804302ee08bc53c8b3710ba1ecc37087d28087004c373885d104e010c00985d5085236cc0258587022e298a0bbc01305a505d6265926f058d05be005800682d350ac37886f3077a030c143827d05d610049ee823b05160aa49af407f9f0201fa0a5c00b0ac902362888dd7011905262dd936a811b02340d640fd8dce217441c87c50db600f464985850096268c5b985110dde486c00994611f7204fc6b48bdf04ea3ce40b8845f242d02e62c28d16815f0cec02a407f80160522038cacd152e47cc535404fa4b201c2005c55d001500765f4835b1949002e2ab801d00164cbc025804f0a0e1902012cca517d235d45c094511b09002e2af84410a46145435f86bb0d6e052c90e800b1b66132c025854b099203f403a8557015e02e4373885d0f66157438586fd0b0a009403f940905ae4b9205cc441001613242a5921f1b6602e48a289d48297110400584c90a96111405cc52300361ac43924075802601d4002407f802611042a5808b044a006c03f80b926e90096025858500ba009433441418026001437785a10a6a3a2207ec4411b66155c2ae804b009f16146b1400b802619642ae855701fa002c32a8651088236cc29186b10d762b9c027865b22fe3d1a027c04b0b0a35745b3898917b216fc644804f066d002e00580fd8caa19642ab81150882052a005c6310ca219542ae80131afe05040b480fd001605bc5f28f3f17cd05be1ad816f277e35b20b7c35b1e7e47dc6b8400b8ca23274650865d001503f666d80fd19c905a632c86550de61574009854b0abe0034018809d0042068c30f825720c1050632c855d170103f65db91f706b6317a005c6550aae4c6c3ec884b0016076c2af8a608017355c7ae8bd8800f002c05780068017001c226865502820894009800b02d2156ca35917501f905a60b38bd91fee30f20b3c44d0297161409841419f0e001a09fd0b90b31001e005800702ce050409f837719262dcc7e7814b10ba0ef40f987c5035e05c479c8d6e82cf0ddc33083771f9e217409f814106ee001c3e2814b077a2dcc6498d6f1e7205c404681b2800f0ddc003815515e616249a0400786ee156c330909f0ab6153c0f58db3097a362c003829d039d052e6228af3107e294a0a0c377028235640a5837725d1052e09f834311fe08941bb8ff7188905260798564828351a409f8377188a2bcc1ac86c922da049c2ad8a52827f032c1bb8bde827b0b1c02a412b80be1bcc1888e82802b4a141128014819b155c02a40ad80262f7a043cd5100462d82032cd6f0cba35ca031cd650b2e359a02ac0630ab204ac043806300ca153402a86ef0a8a082a02ac08700ca03340318055195e15342b0895700cf004c0024065819a018c0328067015a3a9c061828b1c7102b603386ef00aa32a2033c05500ce033403180ad1d4e1584498807c815b18bc0314067827a0332032c0cd00ca018c112934f027d0156066806300aa089403385d5015a04fe2b093a70c5e09cc3789443004201f202ac0871a0e033403183e50daa158409e805512be01f209ec5d50026018c311806711c9033603180ad22d632d40098bc3183633e403180cd204a1ecc3ea8561145e)))) (q (q (ReplayFast.packedGroup 6 0x1ecc0028013002e00c404e809901a2036449e88f111a6156c72c85cf06aa023c3e9888513361b34760404f8dde14443a481870119005612980171926013402c80150016001c373804f0b0a012c006844f08760eb493d936b0b76144442e88390f8a0a8c32684a70b0205c46a18074809f094c00b8d58802b00141298017002600546658bd916be0e146444015809e094c00b8b7304a60052027c253002e2cbc1e18e51009e1634129800b0dce21943c98055002e016c64784ab0396374a02dc0bb0cb20f0c079800b000e0034227843b24f6013c02683470b4223fc03786ef0f1a061c6f5405984a6005c6b7404f84a6005c027804b00b216146a9405984a6005c027804b00ca1b9c42e87c5002601642c2912f18f635441ad8f390ade3cf202cc05901e6013c05b804a80b3013c02d804a809f0164026800d089e094c373885d0f8a004c00b86ef0a2220a40278171226204ec9d08253002e324c288857b075a002c003854f009a0034227843b24f64dac2dd86ef009e44c409d84a7105205c412980170dce217441c807b000a094c00b86e710ce1e7442e87c50f66004c66b8be51aa62db452692851a860af48e3407b8c9a0a8c5b94065801a113c0058007015a1bbc2888d3b009d016e02c8253002e02e202cc059001a113c01e805b0b76094c373885b0026005c4d18bdf0e6e052492c804a80b7094c00b800b000e003421d844f096e198202cc253002e35a40058007001a113c21d86e710c61e0c21480550dbe094c292923d08ba43143218651263a49ec247802d00e6005c02686610a2249649b5857b028e00ec10e84b503160a3a026c2530016001c02a80170d861b6c36c804d00ca01ec02d865b00b204a46b7407b84a6002c00280170b1a456c6b480070dce216c8a988630f0a015422e8e2b0a62096409983a480cb094c00b8d2680b7016c02680650192194400580070db6003421d88a30db21ab412980550026005c98e80a700be0724861852b051a117415a807b1aca322c1529092814f0324328931d00b6013400580070db6003421d88a30db21ab4178833f00f7113c129800b000e0e3402a80050026005c02f90a30392436486190d102aa03e46f4816b026e11747e5904f2006044466a81d11aa1016e02680c90ca2002c00386db001a10ec45186b30d5a1ac42278253071a01540c88013002e240c33092590af600ec25e84b5040609ac0c5869b0df2016c178805f00023d8c13090890f1605b492581831d6a011c053405b8016001c135800507be176c3ff404d8192194400580070db6003421d88a30db21b0c35786b30d5a113c129838d00aa064400280170ab6396433a8da90e0a0d4404780d30ba21a6c33381e102b6000418e92c500b60c0c11182051e4e3ad401d878b009a041c8d2807b025a035c75b81cb1e8a337206bc00b00aa094c373885b22a6005c2c685b51d7a055c693850b0a59034e00b82530016001c36c86db00aa196c33940598016001c36c825300b1019600b82530016001c006843b11461b646b4800b000e1b6c1298055002e431422e8d2680c7019403140c98016001c36c84f90dbe094c321801721b6019402c40b784a6005c12540b58292349a006cf4d001a148c28880ad8096094c00b8640801b25242ad800b00aa003490786011cda10fa006c00d015a094c00b8b72815b156c1298017000a3374129800b00aa005c37388670f3a216c8a988630e4e21743d9801321fe469c8e88f9909e613ec693830503761b1c01e899f17be294c8ca928508da08b4113812302ae040c22b852e807b094c01e40898a22012a006c253001901d612980ac80b3005c6b4400d802e35ca002c005016a0224009801700224cfc5294005802e003405a816f000a1b9c42e8839007a02dc36c8273022a161402586ef0a2234ec6b78017016a35cc0b78005002e004c05a858500961444377807501fa01646c99058816f005c6b7801716e635a490d8d72816b0014373885d0f66004c7c3822502ce022a051c0130f8a1ecc00b858917b232240548267033651e479c8b5e8113001405180891912162455b40a3800a004c9fe4089801a1b9c42e80050f8a1ecc00b826706b61f4c044858903362d7ca1283b68113005c5794075800a0eb40258e5f115100160b780130ab6152403a80051c86004c0b785490ab601d400280171f2e058203ac6b70dea3a2c06180a30c4900360b783bb06861b9c42e87c5001a022411280b50cb215ac389829b255e0abc1e3881d00e901b60b4806c816b12cc056c0170159022625986e710ba1ecc00b8075250a02b203ac4b3007b005c649400d896600f400b8089048e268c01e8013001a01d437880c31bd23732044c3bb0686004c395800d0de61ab435c82e70e4a07fa011c01701910056373885d0f8a1ecc0098017002a2f7a00bc0230dce21744138965085236cc00b40238a0e1b9c42e8023193e209c00b93c1022e1b646bd401780461b9c42e87b301121f1400b80150096216c2c380b50292141c373885d00461f143d98017002a00f456a40b58096161c2df8afe8113008c00b86e710ba503432c83c3017632ac265803508520ae41128874810f05ac9c740438992006a011c6e710ba209c0098089044a20e45f280170b7e25942148209280e004c373885d104e2f947b78964802f005c0218023010e) (q (ReplayFast.packedGroup 6 0x9cc36c80b50166005c1de80870f2e07ac6c9921d035e485c93d92d922fa44c488a40638ca200c400b858500963642004c00900ea0044004c07b019213e4031855f062e02d42268f531f0e195405c828b0011032605a814a80eb01d499f8016807f2f64a28803e818b3bc47f581591f6902f604583b91f8902e639e84c28147028c05bc2c10116430c8178573217d026604c8f08816b004c2a68017110e15340798024811b22d400a406f9eda40cc0cc8fc8801301bc27c806304fe023400440b3a83a087c15b40ad8b0a00c2051c0a32191023685e808d218d01ee2ac8557002e15642a492dd03e60ef42ad8e6d035e4d3403d40a7a002055c82640a3a1a215cc819409d9cee326204cc08b21a5025e018858f0069025604480b080ab116402a409388ae0152048c4f300a9023624380548117122402a408389160152032c4f700a9013622e805480971bbc0254043818a0132015c0fb0125004600980108053191c02a401d9212005a00cc5bf045e0ac479c4017802e00a402180130b0e012c041801d0ca20674014862d00324bcc1a383c4803b00ec041858700961bbc0328075001601540158035002600e42ea8015003a001c09387d3116a00943db87b10f721ecc119822b080e1df4393925f0e521f5401e85c1212e074c089914b021e057a032c55b0105010e7758004805715240414029810615240058055005201bc0418043000a0194328808b033a003401a802b0cb6024403cc013000d00ae82d802a80cb022c005804306f6019403184f90119010e04189bd00f2113409a8042805300a4045c04b0b0e005a014c06f01061524014800b06f615fc032808b0076018c27c8079011b190c87a408b802a196403789bd0e0a3afc00288cf0cb61a349e18163106501e632a8083001611342a48eeb00de0c4404580150cba015403c835e8117113432a800b00aa09240ba401b86b60d6400d4083810600c2002c0051ae900960028024803b001400e4087800a0502041c005071501ee002809680eb00145304073800a0382037c0051afd019600286dc80c700147a3405d800a262a02dc00512d9016600289b0809f00144a5404d800a3472021c005160100fe0028b66807b0014674403b800a361a01cc005194900d60028d32806300146b14023800a315200dc00517f9005e0028b02802b00146c2400d800a2e02003cbe9000b00142268db3000a1b9c42e80070026501c3d9800704ce5032002c00d002e1b9c42e8007000a028c579400d802e15242ad92290019001600a801b000a09240b78007001603a402a8659002e008c18890c50676053c7b38e6d007d008e0b780050036487432c931d2812092436c827300450056018800b000e05bc07480050492006c00a403182de0014123801b243a1964124823900861cb413f86d9004700d4930401b8ab6001c0028249044a1b9c42e87b30026005c00d8a89250a2aba00dc0130dce21743d985890115001632c931d17a20014005816f0966008c00380e9002b005c322800d802e001c0098030800b002c32c800702de03a40118311000a00341408283007100360b780050966005c2ad800b0cb2001c07480230622015436f800d0c860ce414c90c51bd2053c0d09050801b0034702921d02de0a1400d80b30a2500160b78023001a12cc0058659000a1b7c00a8291051e190c0b58ff3074900562ad816f0016196400380e900460c4400684b300aa005c36f83470c863a2c00a90c525c623ec0a78fb30671008e259816f0076008c0fa865917a1008e32c8bd1004500ee00b800702c100c671b8af28047008c0184035878e001c0028017054d00c60b782730db2002c00283a705c635241ef402382de003413986d90cb200147ad90671b264c740b58737248a48741478f2d04460b3c884400d82de1bc47c8800d089e10ec93d80310db209cc29087491b2600c4378800d0876113c0b78f91001612cc29092950b76001c07486df012a16cc01a934d1052012c00380230dce216c00980170d8e02f201ac16f1f220034227843b24f61de4018c00b0cb2001c0b780e90622003437c834509661b7c0188643006a02ba01cc00b015d00d636f800b089e0014047855b0e1500c6005800d089e12cc290816f1f2210ec21480070df20d1437886e710c61e0c07480550cb2001436f8681068e18ac177856b0aca12f400d80730e6605ac247849100d200c482884d10d324294189803907be42c2018c6f90de218ac0b78007002e0a141d292a5006a2ab402e401b800e0014147826b028a00ea006c00702de002c07493d5001a196400d800b0279006e0b7800b0a46132c736816b220d00367c884b3000e05bc00580e900aa196436f8311001a00542b282c7050a021a00ac16f000e002c07480550dbe1594041887902d6148c00d826b0fc900360058659000e05bc07483110df21bc402a80170dbe18ac27c80630c860c1a003c00b002a03cc1e1865901764fbc003844b05da0a1c14480ae800f0134006843b089e002c0038005013a49ec9578d97074d005600a855b0016001c006844f087600c493d8015009a01d42a487252202013c01e86c0809f003437a858b018500f600a803d0016001c3738549002e094c006844f087600c493d804d10b616ec2e9804f016a012a018c03d002a0034227825300161b9c433879d10ba) (ReplayFast.packedGroup 6 0x43042ac80b51f92007c04c800d1cda015c1c08733287a3db407291ef209a4284023819f21a2033426e8a59269a01340409000804f002486940258262003600f800d010d008e00280b50e7a156400f8ddf0c22434200fc01f26f602d400180050046413400f800b1d0e05540a68151005e00dc08c83710daa1b042ac926508f202bc2f1807c8047007c782815d1f91007e00f8023014e3f22011c0050a9a00140aa8e870ab2157417e815100fa18dc869401f800a15640018155143900760b38017800a15840028003002e007421480b51a3e292482b863d187a28cc09c8048803b00140098bd9002e006c9ce80050006292405a8d1f003e356437f8cd3071a033c09c8b690ece194c57491110d460f740a88df0802f004c5ec8017003a356401180030852334c0128225045e2da40308c88804b3b946444023800600146b0801d1ab2334c5ec898d0ac229240118b69045e0c641938f5d0faa212c8a58f9907d243fc0e6830501220414071876b2496009487d8da7059500962de85bf0cdd008e4a48016803b005c5ec8d61089a3d4400e890916d200542f78d5f044a047200ec00319a60c9c11f8b68802f000c5748cd30036000c0fe8003002e02d49a4801d215e049c2c48d1f1ab635844c980230f721ecc39487d502ca057c7cc802d02722da461e8e9500bd008e09380a8803b000c9a480b50bea008c00e9048804702d4476401d809a162468f401b8ac2001200cc5590009005e00285592809005631b8004802300140a981812189000e0028015000615742b08559016a005c91e80111cda006418784bd23de050c051809480330014381801880230014381801100330eec88483970009005e8b580048023001400180cb0ac2006400d801120ae00c44f08b13024e29da008c00522d600542ae85610022278431e834f0d32005c73383808023001400180cb0ab202d40088b2716a62d9458993bb14ed006e00c801b000a000c2b085590886001400a855d0ac2156405a8b6900ca0544012401b800a006400185610ab200c4221801d024e29e200cc005002a10a400180cb0ac2156405a80190daa3a9c9dc872520ae1fdc018801b004627d450c9445147d006e013801b08ed00c600280b50aba00548b5923d0ac23f246ea8fc500ce022c17e8ed4804f2bbc54694451569008e00293b91d4e02d42ae801522d648f421480030196156400e8023004e01945744027800a4ee40018561016a3a1c7e4906900ce049c11788ae803b001400a80030aba032c2b08559016a2f640328e87004a019c9a6806f112d006600a844d000a0064008855d019602d400a916b247a10a400185610ab200740188035004e2f845e5804d0ad100d601a8c4315de4eec6924035819e3ba40938aa280632f6461d80cf1aa900967e480e7014d00760028019003a1ba42ae80cb016a00548b5923d0a4210a4001855900462ba40328e87218204fc8348c97009a01c45414023a80a049c7e48fc51dd2019428d8042803b0014008855d0196005421480030ab23f3400e8025024e008c5ec402595d2008e03290d2803b006c5778aa3019e2a3200dc127280900660028015089a000c2b080cb13ea45ac2148559147e00644e391f3137500662c480cf13fd005e002916b0c7a0c5200ac005002a157400b85611f7500560028561002a005c14680030ab21c0c76e8408802f001400a862f0aba02d4476813c802b005c0024003800a005400180178e060db43764015800a1c0c1de855d0ac24f7400a8625011e4b646be4015800a005c05a855d000618bc3748015019604f4352847c802f001400a80030ac202d42468066802b000c35b8522800700141de855d0ac21c0c0018dcb27ba0e040614003800a157400188cb0ac21c0c9ee8381016a48f40574003800a179c31780b50dd21bcc1de8e510a42157406585610e064f74033838102a2000c4fa801500360d0c141804507ea005c529822f13c5005e8318a08802b001437983bd0bce1ba42908703221204fa001c005016a15841de87030de6394403381510aba4f741c085e70c5e000c37485210196005c74e801526f6130400c8ec71daa3c0407684d1003a031409f823900ee05ca00ec00502121ba4112801b07ea0a0c7778001018e0714180838f0126028200dc0050e062ef41b14019800a1c0c0619241221d005e002855d1dbe005c7fd80832001005e76f9005002b00142ae80b50c5e000c05e937a801b49a452440098c5e0012003c63d000b001c00e8004800f004c0028009000e013c2268236800f00e4002800d000e4be47c3803b044a4a143db8615064e0b1400a4005802e001403c400f82121c7a002c00506ea0092002c039001e00141ad8061044a0232007c03d001301ec056800b002e004c01f800900c60054003803b0112148c22680050852064400780650061003e05a8073003611542df85d9104a497c01a850d104e212c3b880890d121a14006802300720ca4190865f257a0064a2a83d3001d00fe03f8016801301b432c80630012016403a400980c601b400580b5001202cc00286f300b6019c009805d191200fc00a405d816a019402e858d012e025404484bb0a45017637b8017023e434202dc0b500b6240c02e80db00ca4342059d1890235021e1be90d080db0024031931d02fa4c74043806d002d021e98e80758012))) (q (ReplayFast.packedGroup 5 0x4be400c80b50016005c0148d30800f09e406a83808007002c00f800f0006006400b801102aa076c0118525009a009c016800720a20094862402d802e00a46294023804602d469340238032002c016801f001e004401180b50b7a005c0ed8c291a620d6404280651d422d542c487e7044a263c56a402d801e006400580170022076c0aa8023003e00dc00380470d5a00ec6148d270b7a02148029051216e4f8c01640118022006c05a8a388023008c00c800b002e007c292804d0036294c50485bd010a278c0088a5f005301940004011806e001c32980108047002c00f800f000600640098b950046005c00981db004e02d45e6402782aa149402681391ffa3f84012c04108fd007e005801e8047006c4fa401f803e000c00d8a58803f003c00180191896007c05a8d2a803f027400b400f801e02d401a400f801e006c013400f8046000c00c81390a4a007c00785850016022402680571ff9000e00580390012009437c86f70032010c05a801b005202ec9f78055070e000c2254029803602d401c8009004a1be437886f700a644ac027808f00b200a40068031007e0c245ff8618809f00e400480250dee44ac00d86f900a603548ba80f5009e016601c8009004a1bdc0098297053209b4092404380b2002402980190002019400d802d0086414202cc0190016005a02bc73d1bba02c202ac03900124732002cc5b0009000e001823c80a7054c002404f8006014a024c6230009011e8b28004808b000c94e404380060482020c00324c900fe001868e807b1b54002403b8da6001201cc6d1000900de37f8004806b000c65f403180060d52016c00303f9009e0018a26804b1bb400240238006303a00fc00319c1003e0018cd2801b000c2eb4001800a15740028561000a02d42ac8025000a000c01380232182156405a8fc9003e003437480011e0a0104007926503fa4b5c0c88035009a29040169033021604b43a9846b017e1cd40189001037e102a018c00303fa496c96b92651d0e007c0098030806b000c0fe925b03224b5c9328fc9008202d4009801f1d0e00b4819810b025a1d4c23591dd0e6a02ac8008031a30250ec8aa90a1078601ac78f9068805b064405a801f269a069c94790011eda03940848816801f00140018027004643042ac80b5003e41340078191048201340ea400f80023c1482680ef1f92010400f800f2066042c38f400f803e02d482680011e0a03bc7e48041269a003c8004001800a00340138023218201a42ac80b51f923a1c17e8e6d05160a343998f6d0c6e0a1483490a1209a011c03e8001025e054410282f50e7e400402a81090149003600280270046) (q (ReplayFast.packedGroup 3 0x9cc00480051f46030c0228003007a0e941d39363120e4552002c00b0002006c05a800300260bf4002804900bd000605a801b00160014000800f0baa000c01e80130e4a001c02f800d013600840178033013e0bf423d80b6800b000c35b86f1018600ac3128004801f003c005801c801f002c6b480030026349c4d1804d0255003600180130096033404d805e800f000c009837d01b6012c02f4003816a006c0a8800b00063bac00d8003002a00440578003000e09240078525002a4be4060847f001a0a5a008c2110005001e001801527a6004400b91290be6014400d8007287d005e32a800280234f3c001400f8006) (ReplayFast.packedGroup 0 0x6400d80030002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40939 : (runProg 6 (evenMask 217) (s40939,get4 s40939 0) p40939).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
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
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4193 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4277 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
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
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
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
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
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
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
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
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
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
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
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
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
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
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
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
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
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
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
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
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h52 h63 h64 h74 h79 h84 h92 h93 h102 h104 h106 h108 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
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
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have good : Claims4 f s40939 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3670,(R (R (R Z7252 u28 28) u92 92) u104 104),(R u1 Z3 1)⟩,⟨(R Z809 u79 79),Z4807,(R Z809 u79 79),(R Z809 u79 79)⟩,⟨(R Z1654 u92 92),Z5431,(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨Z2640,Z6236,Z2640,Z2640⟩⟩,⟨⟨(R u84 Z179 84),Z4024,(R (R (R Z7592 u28 28) u92 92) u104 104),(R u84 Z179 84)⟩,⟨(R u84 Z1002 84),Z4940,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1817,(R Z5563 u93 93),Z1817,Z1817⟩,⟨Z2878,(R (R Z6536 u28 28) u92 92),Z2878,Z2878⟩⟩,⟨⟨(R u71 Z365 71),Z4335,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1146 7),Z5054,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2053 u38 38),(R (R Z5697 u63 63) u127 127),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u126 Z3302 126),(R (R Z6841 u28 28) u92 92),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z623,Z4644,Z623,Z623⟩,⟨Z1319,(R (R Z5312 u63 63) u127 127),Z1319,Z1319⟩,⟨(R Z2346 u110 110),(R Z5869 u117 117),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3475,(R Z7037 u74 74),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z20 65),Z3762,(R (R Z7310 u28 28) u92 92),(R u65 Z20 65)⟩,⟨(R u65 Z856 65),Z4833,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1700 65),Z5475,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2693,Z6304,Z2693,Z2693⟩⟩,⟨⟨Z247,(R Z4068 u93 93),(R (R (R Z7692 u28 28) u92 92) u104 104),Z247⟩,⟨Z1030,(R Z4962 u117 117),Z1030,Z1030⟩,⟨Z1860,(R Z5584 u93 93),Z1860,Z1860⟩,⟨(R u57 Z2939 57),Z6628,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z441,(R Z4402 u93 93),Z441,Z441⟩,⟨Z1186,Z5216,Z1186,Z1186⟩,⟨(R u108 (R u106 Z2164 106) 108),Z5802,(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨Z3327,(R (R (R Z6891 u28 28) u74 74) u92 92),Z3327,Z3327⟩⟩,⟨⟨(R u46 Z665 46),(R (R Z4691 u63 63) u127 127),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1386,(R Z5334 u93 93),Z1386,Z1386⟩,⟨(R (R Z2450 u79 79) u127 127),Z6008,(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,⟨Z3530,(R (R Z7063 u74 74) u104 104),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3821,Z7423,(R u1 Z37 1)⟩,⟨Z897,Z4884,Z897,Z897⟩,⟨(R u106 (R u102 Z1749 102) 106),(R Z5495 u117 117),(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,⟨(R u84 Z2712 84),(R Z6384 u104 104),(R u84 Z2712 84),(R u84 Z2712 84)⟩⟩,⟨⟨(R u7 Z304 7),Z4193,(R (R (R Z7749 u28 28) u92 92) u104 104),(R u7 Z304 7)⟩,⟨Z1082,Z4985,Z1082,Z1082⟩,⟨(R u102 Z1969 102),Z5625,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R (R u121 Z2964 121) u122 122),Z6717,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨Z517,(R Z4453 u117 117),Z517,Z517⟩,⟨Z1217,Z5244,Z1217,Z1217⟩,⟨(R u108 Z2224 108),(R (R Z5827 u63 63) u127 127),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3376,(R Z6927 u104 104),Z3376,Z3376⟩⟩,⟨⟨(R u7 Z719 7),Z4742,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u126 Z1545 126),Z5360,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u57 Z2515 57),Z6080,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3579,(R (R (R Z7118 u28 28) u74 74) u92 92),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z88,Z3861,(R (R Z7502 u28 28) u92 92),Z88⟩,⟨(R Z938 u20 20),(R (R Z4903 u63 63) u127 127),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1779,(R (R (R Z5520 u63 63) u93 93) u127 127),Z1779,Z1779⟩,⟨Z2829,Z6460,Z2829,Z2829⟩⟩,⟨⟨(R u71 Z332 71),Z4261,(R Z7774 u52 52),(R u71 Z332 71)⟩,⟨Z1119,Z5037,Z1119,Z1119⟩,⟨(R u7 Z1997 7),(R (R Z5646 u63 63) u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),Z6757,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4592,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨(R u57 Z1248 57),Z5293,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u108 (R u106 Z2284 106) 108),(R (R Z5851 u63 63) u127 127),(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨Z3427,(R (R Z6972 u28 28) u92 92),Z3427,Z3427⟩⟩,⟨⟨Z781,Z4781,Z781,Z781⟩,⟨(R (R Z1604 u79 79) u127 127),Z5409,(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z6168 u74 74),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3633,(R (R Z7192 u28 28) u92 92),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3692,(R Z7263 u52 52),(R u1 Z7 1)⟩,⟨(R u1 Z819 1),(R (R Z4812 u63 63) u127 127),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R Z1658 u92 92),Z5438,(R Z1658 u92 92),(R Z1658 u92 92)⟩,⟨Z2645,Z6252,Z2645,Z2645⟩⟩,⟨⟨Z185,Z4038,(R (R Z7633 u28 28) u92 92),Z185⟩,⟨(R u84 Z1009 84),Z4946,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1825,(R (R (R Z5571 u63 63) u93 93) u127 127),Z1825,Z1825⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R Z6560 u28 28) u92 92),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u1 Z389 1),Z4344,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1161 71),Z5196,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2095 57),(R Z5703 u117 117),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3306 126),(R (R (R Z6846 u28 28) u52 52) u92 92),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R (R Z646 u79 79) u93 93),Z4665,(R (R Z646 u79 79) u93 93),(R (R Z646 u79 79) u93 93)⟩,⟨(R (R Z1339 u74 74) u122 122),Z5318,(R (R Z1339 u74 74) u122 122),(R (R Z1339 u74 74) u122 122)⟩,⟨(R u62 (R u46 Z2364 46) 62),Z5956,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3498,(R (R (R Z7043 u28 28) u74 74) u92 92),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3778,(R (R Z7343 u28 28) u92 92),(R u65 Z25 65)⟩,⟨Z871,Z4844,Z871,Z871⟩,⟨Z1712,(R (R Z5480 u63 63) u127 127),Z1712,Z1712⟩,⟨Z2697,Z6328,Z2697,Z2697⟩⟩,⟨⟨(R Z270 u38 38),Z4096,(R (R Z7734 u28 28) u92 92),(R Z270 u38 38)⟩,⟨Z1044,(R Z4970 u93 93),Z1044,Z1044⟩,⟨Z1885,Z5590,Z1885,Z1885⟩,⟨(R u57 Z2947 57),(R Z6648 u52 52),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z454,(R Z4416 u93 93),Z454,Z454⟩,⟨Z1198,(R (R Z5221 u63 63) u127 127),Z1198,Z1198⟩,⟨Z2207,(R Z5807 u117 117),Z2207,Z2207⟩,⟨Z3337,(R (R Z6896 u74 74) u104 104),Z3337,Z3337⟩⟩,⟨⟨Z686,(R Z4709 u117 117),Z686,Z686⟩,⟨(R Z1390 u92 92),Z5340,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2454,Z6028,Z2454,Z2454⟩,⟨Z3546,(R Z7071 u74 74),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3826,(R (R Z7446 u28 28) u92 92),(R u1 Z41 1)⟩,⟨(R u84 Z903 84),(R (R Z4888 u63 63) u127 127),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u106 Z1753 106),Z5500,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6408,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z314 7),Z4203,(R (R (R Z7754 u28 28) u92 92) u104 104),(R u7 Z314 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z4990 u63 63) u127 127),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R (R u102 Z1975 102) u110 110),(R (R Z5631 u63 63) u127 127),(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R u57 Z3022 57),Z6725,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z535,Z4458,Z535,Z535⟩,⟨Z1223,(R Z5254 u117 117),Z1223,Z1223⟩,⟨(R u108 (R u106 Z2269 106) 108),(R Z5832 u117 117),(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨Z3384,(R (R Z6936 u28 28) u92 92),Z3384,Z3384⟩⟩,⟨⟨(R u7 Z725 7),(R Z4747 u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1554,Z5385,Z1554,Z1554⟩,⟨(R u121 Z2535 121),(R Z6104 u74 74),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3594,(R (R (R (R Z7132 u28 28) u74 74) u92 92) u104 104),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3866,(R (R (R Z7526 u28 28) u92 92) u104 104),(R u7 (R u1 Z101 1) 7)⟩,⟨Z943,Z4925,Z943,Z943⟩,⟨Z1789,(R (R Z5528 u93 93) u117 117),Z1789,Z1789⟩,⟨Z2848,(R Z6476 u104 104),Z2848,Z2848⟩⟩,⟨⟨(R u7 Z336 7),Z4278,(R (R Z7789 u52 52) u104 104),(R u7 Z336 7)⟩,⟨Z1125,(R (R Z5041 u63 63) u127 127),Z1125,Z1125⟩,⟨(R u71 Z2021 71),(R (R Z5652 u63 63) u127 127),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u108 Z3105 108),Z6787,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u108 Z579 108),Z4603,(R u108 Z579 108),(R u108 Z579 108)⟩,⟨(R u121 Z1265 121),(R (R Z5297 u63 63) u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u46 Z2296 46),(R (R Z5856 u63 63) u127 127),(R u46 Z2296 46),(R u46 Z2296 46)⟩,⟨Z3437,(R (R Z6994 u28 28) u92 92),Z3437,Z3437⟩⟩,⟨⟨Z795,Z4786,Z795,Z795⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5417 u63 63) u127 127),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2602,Z6184,Z2602,Z2602⟩,⟨Z3644,Z7204,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3722,(R Z7276 u52 52),(R u1 Z12 1)⟩,⟨(R u65 Z840 65),(R Z4819 u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u1 Z1668 1),Z5447,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2652,Z6268,Z2652,Z2652⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4048 u63 63) u127 127),(R (R (R Z7647 u28 28) u92 92) u104 104),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R u84 Z1018 84) u92 92),(R Z4952 u93 93),(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,⟨(R (R Z1844 u44 44) u52 52),(R Z5575 u93 93),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨Z2917,Z6576,Z2917,Z2917⟩⟩,⟨⟨(R u1 Z398 1),Z4359,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1169 71),Z5203,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z5789,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨Z3319,(R Z6851 u104 104),Z3319,Z3319⟩⟩,⟨⟨Z652,(R (R Z4671 u63 63) u127 127),Z652,Z652⟩,⟨(R Z1363 u28 28),Z5322,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2405,Z5976,Z2405,Z2405⟩,⟨Z3505,(R Z7054 u74 74),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3784,(R (R Z7356 u28 28) u92 92),(R u65 Z29 65)⟩,⟨Z883,Z4869,Z883,Z883⟩,⟨(R Z1736 u42 42),Z5485,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u84 Z2702 84),Z6348,(R u84 Z2702 84),(R u84 Z2702 84)⟩⟩,⟨⟨(R u102 Z288 102),Z4104,(R (R (R Z7739 u28 28) u52 52) u92 92),(R u102 Z288 102)⟩,⟨(R Z1070 u93 93),(R Z4974 u93 93),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R Z1895 u38 38),(R Z5594 u117 117),(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨(R u121 Z2956 121),(R Z6668 u52 52),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z465 u42 42),Z4424,(R Z465 u42 42),(R Z465 u42 42)⟩,⟨(R Z1205 u20 20),(R Z5230 u93 93),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R Z2214 u44 44),(R (R Z5815 u63 63) u127 127),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3352,Z6906,Z3352,Z3352⟩⟩,⟨⟨(R Z702 u110 110),Z4724,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1461,Z5346,Z1461,Z1461⟩,⟨(R (R Z2479 u44 44) u64 64),Z6044,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3563,(R Z7083 u74 74),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3832,(R (R (R Z7451 u28 28) u52 52) u92 92),(R u1 Z45 1)⟩,⟨Z907,Z4892,Z907,Z907⟩,⟨(R u102 Z1757 102),Z5506,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u126 (R u102 Z2812 102) 126),Z6424,(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩⟩,⟨⟨(R u71 Z318 71),Z4231,(R (R (R Z7760 u28 28) u92 92) u104 104),(R u71 Z318 71)⟩,⟨Z1105,(R Z5025 u117 117),Z1105,Z1105⟩,⟨(R u7 Z1984 7),Z5635,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z3046 121),(R Z6736 u74 74),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z544 u79 79),(R (R Z4468 u63 63) u127 127),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R u84 Z1227 84),(R Z5281 u117 117),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u108 Z2273 108),Z5838,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3390,Z6953,Z3390,Z3390⟩⟩,⟨⟨Z768,Z4768,Z768,Z768⟩,⟨Z1559,Z5391,Z1559,Z1559⟩,⟨(R u121 Z2548 121),(R Z6124 u74 74),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3613,(R Z7139 u74 74),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3895,Z7546,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z950 84),Z4931,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1797,(R Z5552 u93 93),Z1797,Z1797⟩,⟨Z2857,(R (R Z6496 u28 28) u92 92),Z2857,Z2857⟩⟩,⟨⟨(R u7 Z340 7),Z4292,(R Z7817 u52 52),(R u7 Z340 7)⟩,⟨Z1129,Z5045,Z1129,Z1129⟩,⟨Z2035,Z5678,Z2035,Z2035⟩,⟨(R u126 Z3195 126),(R (R Z6796 u28 28) u92 92),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z599,Z4624,Z599,Z599⟩,⟨(R u121 Z1277 121),Z5301,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u46 Z2304 46),Z5860,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3446,(R (R (R Z6999 u28 28) u52 52) u92 92),Z3446,Z3446⟩⟩,⟨⟨Z799,Z4794,Z799,Z799⟩,⟨Z1634,(R Z5423 u93 93),Z1634,Z1634⟩,⟨(R Z2611 u122 122),Z6200,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3651,(R (R Z7228 u28 28) u92 92),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3753,(R (R Z7297 u28 28) u92 92),(R u1 Z16 1)⟩,⟨(R u65 Z849 65),(R (R (R Z4825 u63 63) u93 93) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1692 65),Z5451,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2662,(R Z6288 u52 52),Z2662,Z2662⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4061,Z7659,(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R u84 Z1022 84) u92 92),Z4958,(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,⟨(R u108 Z1853 108),(R (R (R Z5580 u63 63) u93 93) u127 127),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R Z2927 u104 104),(R Z6596 u52 52),(R Z2927 u104 104),(R Z2927 u104 104)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4391 u93 93),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1175 71),Z5209,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2123 121),(R Z5798 u117 117),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3323,(R (R Z6876 u52 52) u104 104),Z3323,Z3323⟩⟩,⟨⟨Z657,Z4683,Z657,Z657⟩,⟨Z1379,(R Z5328 u93 93),Z1379,Z1379⟩,⟨Z2428,(R (R Z5992 u28 28) u92 92),Z2428,Z2428⟩,⟨Z3522,(R (R (R Z7058 u28 28) u74 74) u92 92),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3803,Z7377,(R u65 Z33 65)⟩,⟨(R u84 Z891 84),(R (R Z4875 u63 63) u127 127),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1741,(R Z5490 u117 117),Z1741,Z1741⟩,⟨(R u84 Z2708 84),(R (R Z6364 u28 28) u92 92),(R u84 Z2708 84),(R u84 Z2708 84)⟩⟩,⟨⟨(R u102 Z292 102),Z4114,(R (R (R Z7743 u28 28) u92 92) u104 104),(R u102 Z292 102)⟩,⟨(R (R Z1075 u93 93) u117 117),Z4979,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R Z1923 u117 117),Z5620,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u121 Z2960 121),(R Z6688 u104 104),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z503,Z4443,Z503,Z503⟩,⟨(R u84 Z1209 84),Z5235,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u108 Z2220 108),(R Z5819 u117 117),(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3359,(R (R Z6922 u28 28) u92 92),Z3359,Z3359⟩⟩,⟨⟨(R u7 Z710 7),Z4735,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u126 Z1539 126),(R (R Z5351 u63 63) u127 127),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R (R Z2504 u104 104) u110 110),Z6060,(R (R Z2504 u104 104) u110 110),(R (R Z2504 u104 104) u110 110)⟩,⟨Z3569,(R Z7101 u74 74),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3854,(R Z7474 u104 104),(R u65 Z67 65)⟩,⟨Z917,(R (R Z4897 u63 63) u127 127),Z917,Z917⟩,⟨Z1768,(R Z5512 u93 93),Z1768,Z1768⟩,⟨(R u126 (R u102 Z2818 102) 126),(R Z6444 u52 52),(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4249 u63 63) u127 127),(R (R Z7767 u28 28) u92 92),(R u71 Z325 71)⟩,⟨Z1112,(R Z5032 u117 117),Z1112,Z1112⟩,⟨(R u7 Z1992 7),Z5640,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z3059 121),(R Z6742 u74 74),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z548,(R (R Z4509 u63 63) u127 127),Z548,Z548⟩,⟨(R u57 Z1239 57),(R Z5288 u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u108 (R u106 Z2280 106) 108),(R (R Z5842 u63 63) u127 127),(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨Z3417,Z6964,Z3417,Z3417⟩⟩,⟨⟨Z775,Z4777,Z775,Z775⟩,⟨Z1584,(R (R Z5402 u63 63) u127 127),Z1584,Z1584⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z6144 u74 74),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3617,Z7175,Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z163,Z4014,(R (R Z7588 u28 28) u92 92),Z163⟩,⟨Z969,(R (R Z4936 u63 63) u127 127),Z969,Z969⟩,⟨Z1813,(R Z5559 u93 93),Z1813,Z1813⟩,⟨(R Z2874 u117 117),(R Z6516 u104 104),(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4313 u93 93),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1139 7),(R (R Z5050 u63 63) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2048,(R (R Z5692 u63 63) u127 127),Z2048,Z2048⟩,⟨(R u126 Z3203 126),(R (R Z6819 u28 28) u92 92),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z615,Z4632,Z615,Z615⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5306 u63 63) u127 127),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2336,(R Z5864 u117 117),Z2336,Z2336⟩,⟨Z3470,Z7016,Z3470,Z3470⟩⟩,⟨⟨(R Z805 u79 79),Z4800,(R Z805 u79 79),(R Z805 u79 79)⟩,⟨Z1642,(R (R Z5427 u93 93) u117 117),Z1642,Z1642⟩,⟨Z2632,(R Z6216 u104 104),Z2632,Z2632⟩,⟨Z3663,(R (R Z7248 u28 28) u92 92),Z3663,Z3663⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3689,(R (R Z7254 u28 28) u92 92),(R u1 Z4 1)⟩,⟨Z811,Z4808,Z811,Z811⟩,⟨(R Z1655 u92 92),Z5434,(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨Z2642,Z6240,Z2642,Z2642⟩⟩,⟨⟨(R u84 Z181 84),Z4026,(R (R Z7594 u28 28) u92 92),(R u84 Z181 84)⟩,⟨(R u84 Z1003 84),Z4943,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1818,(R (R (R Z5565 u63 63) u93 93) u127 127),Z1818,Z1818⟩,⟨Z2888,(R (R Z6544 u28 28) u92 92),Z2888,Z2888⟩⟩,⟨⟨(R u71 Z366 71),Z4340,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1148 7),(R (R Z5056 u63 63) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2054 u38 38),(R Z5698 u117 117),(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u126 Z3303 126),(R (R Z6842 u28 28) u92 92),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z624,(R (R Z4645 u63 63) u127 127),Z624,Z624⟩,⟨(R (R Z1336 u92 92) u122 122),(R Z5313 u93 93),(R (R Z1336 u92 92) u122 122),(R (R Z1336 u92 92) u122 122)⟩,⟨Z2347,(R (R (R Z5870 u63 63) u117 117) u127 127),Z2347,Z2347⟩,⟨Z3488,(R Z7040 u74 74),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z3763,(R (R Z7322 u28 28) u92 92),(R u65 Z21 65)⟩,⟨Z859,(R Z4834 u117 117),Z859,Z859⟩,⟨(R u65 Z1701 65),Z5476,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2694,Z6308,Z2694,Z2694⟩⟩,⟨⟨Z259,Z4086,(R (R Z7694 u28 28) u92 92),Z259⟩,⟨Z1032,Z4963,Z1032,Z1032⟩,⟨(R u108 Z1864 108),(R (R (R Z5585 u63 63) u93 93) u127 127),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u57 Z2941 57),Z6632,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z443,(R (R Z4407 u93 93) u117 117),Z443,Z443⟩,⟨Z1191,Z5217,Z1191,Z1191⟩,⟨(R (R (R u106 (R Z2187 u74 74) 106) u110 110) u122 122),(R Z5803 u117 117),(R (R (R u106 (R Z2187 u74 74) 106) u110 110) u122 122),(R (R (R u106 (R Z2187 u74 74) 106) u110 110) u122 122)⟩,⟨Z3328,(R Z6892 u74 74),Z3328,Z3328⟩⟩,⟨⟨(R u46 Z667 46),(R (R Z4692 u63 63) u127 127),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨Z1387,(R Z5335 u93 93),Z1387,Z1387⟩,⟨(R (R Z2451 u79 79) u127 127),(R Z6012 u104 104),(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,⟨Z3531,(R (R Z7066 u52 52) u74 74),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3823,(R (R Z7434 u28 28) u92 92),(R u1 Z38 1)⟩,⟨Z899,(R Z4885 u117 117),Z899,Z899⟩,⟨(R u102 Z1750 102),Z5496,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2713,Z6392,Z2713,Z2713⟩⟩,⟨⟨(R u7 Z306 7),Z4195,(R (R Z7751 u28 28) u92 92),(R u7 Z306 7)⟩,⟨Z1088,Z4986,Z1088,Z1088⟩,⟨(R (R (R u102 Z1971 102) u104 104) u110 110),Z5626,(R (R (R u102 Z1971 102) u104 104) u110 110),(R (R (R u102 Z1971 102) u104 104) u110 110)⟩,⟨Z3018,Z6719,Z3018,Z3018⟩⟩,⟨⟨Z519,(R Z4455 u117 117),Z519,Z519⟩,⟨(R u84 Z1219 84),(R (R Z5246 u63 63) u127 127),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u108 Z2225 108),(R Z5828 u117 117),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3378,Z6931,Z3378,Z3378⟩⟩,⟨⟨(R u7 Z720 7),Z4744,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u126 Z1546 126),(R (R Z5362 u63 63) u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u57 Z2518 57),(R Z6084 u104 104),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3589,(R (R (R Z7128 u28 28) u74 74) u92 92),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3862,(R (R Z7522 u28 28) u92 92),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z940 u20 20),Z4921,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1782,(R Z5524 u93 93),Z1782,Z1782⟩,⟨Z2832,Z6464,Z2832,Z2832⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z4263,(R Z7777 u104 104),(R (R u71 Z333 71) u79 79)⟩,⟨Z1121,(R Z5038 u117 117),Z1121,Z1121⟩,⟨(R u71 Z2016 71),(R Z5647 u117 117),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R Z6769 u28 28) u92 92),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4595,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨(R u57 Z1250 57),(R Z5294 u117 117),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u108 Z2286 108),(R (R Z5852 u63 63) u127 127),(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨Z3428,(R (R Z6982 u28 28) u92 92),Z3428,Z3428⟩⟩,⟨⟨Z782,(R (R Z4783 u63 63) u127 127),Z782,Z782⟩,⟨(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R Z5411 u63 63) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127)⟩,⟨Z2589,Z6172,Z2589,Z2589⟩,⟨Z3635,Z7196,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3694,Z7272,(R u1 Z9 1)⟩,⟨(R u1 Z821 1),(R Z4814 u93 93),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1659,(R Z5439 u117 117),Z1659,Z1659⟩,⟨Z2646,(R (R Z6256 u28 28) u92 92),Z2646,Z2646⟩⟩,⟨⟨(R u84 Z186 84),Z4042,Z7637,(R u84 Z186 84)⟩,⟨(R u84 Z1012 84),Z4947,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1831,(R Z5572 u93 93),Z1831,Z1831⟩,⟨Z2905,(R (R (R Z6564 u28 28) u52 52) u92 92),Z2905,Z2905⟩⟩,⟨⟨(R u1 Z392 1),Z4347,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1163 71),Z5199,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2097 57),(R (R (R Z5704 u63 63) u117 117) u127 127),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R Z3315 u127 127),(R (R Z6847 u28 28) u92 92),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R (R Z649 u79 79) u93 93),Z4668,(R (R Z649 u79 79) u93 93),(R (R Z649 u79 79) u93 93)⟩,⟨(R (R (R Z1340 u74 74) u92 92) u122 122),Z5319,(R (R (R Z1340 u74 74) u92 92) u122 122),(R (R (R Z1340 u74 74) u92 92) u122 122)⟩,⟨(R u46 (R (R Z2370 u38 38) u42 42) 46),Z5964,(R u46 (R (R Z2370 u38 38) u42 42) 46),(R u46 (R (R Z2370 u38 38) u42 42) 46)⟩,⟨Z3500,(R Z7046 u74 74),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3780,Z7347,(R u65 Z26 65)⟩,⟨Z873,(R Z4845 u117 117),Z873,Z873⟩,⟨Z1715,Z5482,Z1715,Z1715⟩,⟨Z2698,(R Z6332 u104 104),Z2698,Z2698⟩⟩,⟨⟨(R Z271 u38 38),Z4098,(R (R Z7735 u28 28) u92 92),(R Z271 u38 38)⟩,⟨Z1046,(R Z4971 u93 93),Z1046,Z1046⟩,⟨Z1888,Z5591,Z1888,Z1888⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6652,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z461,(R (R (R Z4419 u63 63) u93 93) u127 127),Z461,Z461⟩,⟨Z1202,(R Z5226 u93 93),Z1202,Z1202⟩,⟨(R Z2210 u44 44),(R (R Z5810 u63 63) u127 127),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3339,(R Z6900 u74 74),Z3339,Z3339⟩⟩,⟨⟨Z692,(R Z4716 u117 117),Z692,Z692⟩,⟨(R Z1391 u92 92),Z5343,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u46 Z2456 46),(R Z6032 u74 74),(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3547,(R (R (R Z7072 u28 28) u74 74) u92 92),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3827,(R (R Z7447 u28 28) u92 92),(R u1 Z42 1)⟩,⟨(R u84 Z904 84),Z4889,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1754,(R (R Z5502 u63 63) u127 127),Z1754,Z1754⟩,⟨(R (R Z2743 u54 54) u61 61),(R (R Z6412 u28 28) u92 92),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z315 7),Z4220,(R (R Z7756 u28 28) u92 92),(R u7 Z315 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z5001 u63 63) u127 127),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R (R (R u102 Z1976 102) u104 104) u110 110),Z5632,(R (R (R u102 Z1976 102) u104 104) u110 110),(R (R (R u102 Z1976 102) u104 104) u110 110)⟩,⟨(R u57 Z3032 57),(R Z6731 u74 74),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z540 u79 79),Z4464,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1224,(R (R Z5257 u63 63) u127 127),Z1224,Z1224⟩,⟨(R u108 (R u106 Z2270 106) 108),(R (R (R Z5834 u63 63) u117 117) u127 127),(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,⟨Z3385,Z6937,Z3385,Z3385⟩⟩,⟨⟨Z758,Z4748,Z758,Z758⟩,⟨Z1555,Z5387,Z1555,Z1555⟩,⟨(R u121 Z2541 121),(R Z6112 u74 74),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3608,(R (R (R Z7134 u28 28) u74 74) u92 92),Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3868,(R (R Z7528 u28 28) u92 92),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z945 84),Z4928,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1790,(R Z5529 u93 93),Z1790,Z1790⟩,⟨(R Z2849 u63 63),Z6484,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u7 Z337 7),Z4283,(R Z7796 u52 52),(R u7 Z337 7)⟩,⟨Z1126,Z5042,Z1126,Z1126⟩,⟨(R u71 Z2022 71),Z5674,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u108 Z3114 108),(R Z6788 u104 104),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u108 Z581 108),Z4614,(R u108 Z581 108),(R u108 Z581 108)⟩,⟨(R u121 Z1270 121),Z5298,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u46 Z2297 46),(R Z5857 u117 117),(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3441,(R (R Z6995 u28 28) u92 92),Z3441,Z3441⟩⟩,⟨⟨Z796,Z4790,Z796,Z796⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5418 u93 93),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2607 u122 122),Z6188,(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3645,(R (R Z7205 u28 28) u92 92),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3742,Z7280,(R u1 Z13 1)⟩,⟨(R u65 Z843 65),(R Z4820 u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u1 Z1672 1),Z5448,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2658,Z6272,Z2658,Z2658⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4055,(R (R Z7649 u28 28) u92 92),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1019 84),Z4953,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u108 Z1846 108),(R (R (R Z5576 u63 63) u93 93) u127 127),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2922,Z6580,Z2922,Z2922⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4366 u63 63) u127 127),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u71 Z1171 71),Z5205,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z5792 u117 117),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3320,(R Z6854 u52 52),Z3320,Z3320⟩⟩,⟨⟨Z653,(R (R Z4672 u63 63) u127 127),Z653,Z653⟩,⟨(R Z1364 u28 28),Z5324,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2423,Z5980,Z2423,Z2423⟩,⟨Z3517,(R Z7055 u74 74),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3786,(R (R (R Z7357 u28 28) u92 92) u104 104),(R u65 Z30 65)⟩,⟨Z884,Z4870,Z884,Z884⟩,⟨(R (R Z1738 u38 38) u42 42),(R (R Z5487 u63 63) u127 127),(R (R Z1738 u38 38) u42 42),(R (R Z1738 u38 38) u42 42)⟩,⟨Z2703,Z6352,Z2703,Z2703⟩⟩,⟨⟨(R u102 Z289 102),(R Z4107 u117 117),(R (R Z7740 u28 28) u92 92),(R u102 Z289 102)⟩,⟨(R Z1072 u117 117),(R (R Z4975 u93 93) u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1897,Z5595,Z1897,Z1897⟩,⟨(R u121 Z2957 121),Z6672,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z493,Z4434,Z493,Z493⟩,⟨Z1206,(R (R Z5231 u93 93) u117 117),Z1206,Z1206⟩,⟨(R u108 Z2216 108),(R (R Z5816 u63 63) u127 127),(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨Z3353,(R (R Z6907 u28 28) u92 92),Z3353,Z3353⟩⟩,⟨⟨(R (R Z703 u74 74) u110 110),(R (R Z4731 u63 63) u127 127),(R (R Z703 u74 74) u110 110),(R (R Z703 u74 74) u110 110)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5347,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u108 Z2486 108),Z6048,(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3564,(R Z7084 u74 74),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3833,(R (R Z7452 u28 28) u92 92),(R u65 Z62 65)⟩,⟨Z908,(R (R Z4893 u63 63) u127 127),Z908,Z908⟩,⟨(R u106 Z1758 106),(R (R Z5507 u63 63) u127 127),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u126 Z2813 126),Z6428,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z319 71),Z4232,(R (R (R (R Z7761 u28 28) u52 52) u92 92) u104 104),(R u71 Z319 71)⟩,⟨Z1107,Z5026,Z1107,Z1107⟩,⟨(R u7 Z1986 7),(R (R Z5637 u63 63) u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z3047 121),(R Z6737 u74 74),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R Z545 u79 79),Z4477,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1228,Z5282,Z1228,Z1228⟩,⟨(R u108 Z2275 108),(R Z5839 u117 117),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3412,Z6959,Z3412,Z3412⟩⟩,⟨⟨Z770,Z4769,Z770,Z770⟩,⟨Z1565,(R (R Z5396 u63 63) u127 127),Z1565,Z1565⟩,⟨(R Z2556 u117 117),(R Z6128 u74 74),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3614,(R (R Z7143 u52 52) u74 74),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z141,Z3915,(R (R Z7568 u28 28) u92 92),Z141⟩,⟨(R u84 Z952 84),Z4932,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1799,(R Z5553 u93 93),Z1799,Z1799⟩,⟨Z2858,Z6500,Z2858,Z2858⟩⟩,⟨⟨(R u7 Z341 7),Z4308,(R (R Z7825 u52 52) u104 104),(R u7 Z341 7)⟩,⟨(R u7 Z1132 7),(R (R Z5046 u63 63) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2036,(R (R Z5679 u63 63) u127 127),Z2036,Z2036⟩,⟨(R u126 Z3197 126),(R (R Z6808 u28 28) u92 92),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z602,Z4627,Z602,Z602⟩,⟨(R Z1282 u93 93),(R (R Z5302 u63 63) u127 127),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2310,(R (R Z5861 u63 63) u127 127),Z2310,Z2310⟩,⟨Z3449,Z7003,Z3449,Z3449⟩⟩,⟨⟨Z800,Z4796,Z800,Z800⟩,⟨Z1635,(R Z5424 u93 93),Z1635,Z1635⟩,⟨(R Z2612 u122 122),Z6204,(R Z2612 u122 122),(R Z2612 u122 122)⟩,⟨Z3656,Z7235,Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3754,Z7298,(R u1 Z17 1)⟩,⟨(R u65 Z851 65),Z4826,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1694 65),(R (R Z5453 u63 63) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2663,Z6292,Z2663,Z2663⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4063,(R Z7687 u52 52),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1023,Z4959,Z1023,Z1023⟩,⟨Z1854,(R (R Z5581 u93 93) u117 117),Z1854,Z1854⟩,⟨(R Z2928 u104 104),Z6600,(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4392 u93 93),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1177,Z5210,Z1177,Z1177⟩,⟨(R u121 Z2125 121),Z5799,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3324,(R Z6885 u74 74),Z3324,Z3324⟩⟩,⟨⟨(R u46 Z659 46),Z4684,(R u46 Z659 46),(R u46 Z659 46)⟩,⟨Z1381,(R Z5331 u93 93),Z1381,Z1381⟩,⟨Z2429,Z5996,Z2429,Z2429⟩,⟨Z3524,(R Z7059 u74 74),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3805,(R (R Z7401 u28 28) u92 92),(R u65 Z34 65)⟩,⟨(R u84 Z892 84),Z4876,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u106 (R u102 Z1743 102) 106),Z5491,(R u106 (R u102 Z1743 102) 106),(R u106 (R u102 Z1743 102) 106)⟩,⟨Z2709,Z6368,Z2709,Z2709⟩⟩,⟨⟨(R u102 Z293 102),Z4116,(R (R (R Z7746 u28 28) u52 52) u92 92),(R u102 Z293 102)⟩,⟨Z1076,Z4982,Z1076,Z1076⟩,⟨(R u102 Z1956 102),(R Z5621 u117 117),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u121 Z2961 121),(R Z6704 u52 52),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z512,Z4447,Z512,Z512⟩,⟨Z1212,Z5240,Z1212,Z1212⟩,⟨(R u108 Z2221 108),Z5821,(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨Z3372,Z6923,Z3372,Z3372⟩⟩,⟨⟨(R u7 Z713 7),Z4736,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u126 Z1541 126),Z5354,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2507,(R (R Z6064 u28 28) u92 92),Z2507,Z2507⟩,⟨Z3570,(R Z7106 u74 74),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3858,Z7476,(R u65 Z68 65)⟩,⟨Z928,(R Z4899 u117 117),Z928,Z928⟩,⟨Z1771,(R Z5516 u93 93),Z1771,Z1771⟩,⟨Z2825,Z6448,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4252 u63 63) u127 127),(R (R (R Z7768 u28 28) u52 52) u92 92),(R u71 Z326 71)⟩,⟨Z1114,Z5034,Z1114,Z1114⟩,⟨(R u7 Z1993 7),Z5641,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3060 121),(R (R Z6743 u74 74) u104 104),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z551,(R (R Z4510 u63 63) u127 127),Z551,Z551⟩,⟨(R u57 Z1242 57),Z5289,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u108 (R u106 Z2281 106) 108),(R (R Z5846 u63 63) u127 127),(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨Z3422,Z6965,Z3422,Z3422⟩⟩,⟨⟨Z777,Z4778,Z777,Z777⟩,⟨(R (R Z1600 u79 79) u93 93),Z5403,(R (R Z1600 u79 79) u93 93),(R (R Z1600 u79 79) u93 93)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z6148 u74 74),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3619,Z7176,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4016,(R (R Z7589 u28 28) u92 92),(R Z164 u20 20)⟩,⟨(R u84 Z997 84),Z4937,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1814,(R Z5560 u93 93),Z1814,Z1814⟩,⟨(R (R Z2875 u117 117) u127 127),Z6524,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4316 u93 93),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1141 7),(R Z5051 u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2049,(R Z5694 u117 117),Z2049,Z2049⟩,⟨(R u126 Z3208 126),(R (R Z6829 u28 28) u92 92),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z618,(R Z4633 u117 117),Z618,Z618⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5308 u117 117),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R Z2342 u110 110),(R (R (R Z5865 u63 63) u117 117) u127 127),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3471,(R Z7017 u104 104),Z3471,Z3471⟩⟩,⟨⟨(R Z806 u79 79),Z4801,(R Z806 u79 79),(R Z806 u79 79)⟩,⟨Z1646,(R Z5428 u93 93),Z1646,Z1646⟩,⟨(R Z2634 u52 52),Z6224,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3665,(R (R Z7249 u28 28) u92 92),Z3665,Z3665⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3690,(R (R (R Z7255 u28 28) u52 52) u92 92),(R u1 Z5 1)⟩,⟨(R u1 Z814 1),(R Z4809 u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1656,Z5436,Z1656,Z1656⟩,⟨Z2643,Z6244,Z2643,Z2643⟩⟩,⟨⟨(R u84 Z183 84),Z4028,(R (R (R Z7595 u28 28) u52 52) u92 92),(R u84 Z183 84)⟩,⟨(R u84 Z1006 84),Z4944,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1819,(R Z5566 u93 93),Z1819,Z1819⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R Z6548 u28 28) u92 92),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z368 71),Z4341,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1149 7),Z5193,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2055,Z5699,Z2055,Z2055⟩,⟨(R u126 Z3304 126),(R (R (R Z6843 u28 28) u92 92) u104 104),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z625,(R (R Z4646 u63 63) u127 127),Z625,Z625⟩,⟨(R (R (R Z1337 u74 74) u92 92) u122 122),Z5314,(R (R (R Z1337 u74 74) u92 92) u122 122),(R (R (R Z1337 u74 74) u92 92) u122 122)⟩,⟨(R u62 (R u46 Z2351 46) 62),(R (R (R Z5871 u63 63) u117 117) u127 127),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3489,(R Z7041 u74 74),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3775,Z7326,(R u65 Z22 65)⟩,⟨Z864,Z4835,Z864,Z864⟩,⟨(R u65 Z1703 65),(R Z5477 u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2695,(R (R Z6312 u28 28) u92 92),Z2695,Z2695⟩⟩,⟨⟨Z268,Z4088,(R (R (R Z7695 u28 28) u52 52) u92 92),Z268⟩,⟨Z1038,(R (R Z4965 u63 63) u127 127),Z1038,Z1038⟩,⟨(R Z1867 u104 104),(R (R (R Z5586 u63 63) u93 93) u127 127),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u57 Z2945 57),(R Z6636 u104 104),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z446,(R (R Z4408 u93 93) u117 117),Z446,Z446⟩,⟨Z1196,(R Z5218 u117 117),Z1196,Z1196⟩,⟨Z2189,Z5804,Z2189,Z2189⟩,⟨Z3333,(R Z6894 u74 74),Z3333,Z3333⟩⟩,⟨⟨(R Z673 u30 30),(R Z4693 u117 117),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R Z1388 u92 92),(R Z5337 u93 93),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R (R Z2452 u79 79) u127 127),Z6020,(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3534,(R Z7067 u74 74),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3824,(R (R Z7444 u28 28) u92 92),(R u1 Z39 1)⟩,⟨(R u84 Z901 84),Z4886,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u102 Z1751 102),(R (R Z5498 u63 63) u127 127),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨Z2735,Z6400,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z309 7),Z4196,(R (R (R Z7752 u28 28) u52 52) u92 92),(R u7 Z309 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z4987 u117 117),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R (R (R u102 Z1972 102) u104 104) u110 110),(R Z5628 u117 117),(R (R (R u102 Z1972 102) u104 104) u110 110),(R (R (R u102 Z1972 102) u104 104) u110 110)⟩,⟨(R u57 Z3020 57),Z6720,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z522,(R Z4456 u117 117),Z522,Z522⟩,⟨(R u84 Z1220 84),Z5249,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2233,Z5829,Z2233,Z2233⟩,⟨Z3380,Z6934,Z3380,Z3380⟩⟩,⟨⟨(R u7 Z722 7),Z4745,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1547 u93 93),Z5383,(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨(R u57 Z2521 57),Z6092,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3591,(R (R (R Z7130 u28 28) u74 74) u92 92),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3863,(R (R Z7524 u28 28) u92 92),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z941 u20 20),Z4922,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1787,(R Z5525 u93 93),Z1787,Z1787⟩,⟨Z2837,Z6468,Z2837,Z2837⟩⟩,⟨⟨Z334,Z4268,(R Z7780 u52 52),Z334⟩,⟨Z1123,Z5039,Z1123,Z1123⟩,⟨(R u71 Z2018 71),(R Z5648 u117 117),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z6773,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4596,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R u57 Z1251 57),Z5295,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u108 Z2293 108),(R Z5853 u117 117),(R u108 Z2293 108),(R u108 Z2293 108)⟩,⟨Z3430,Z6985,Z3430,Z3430⟩⟩,⟨⟨Z783,Z4784,Z783,Z783⟩,⟨Z1606,(R (R (R Z5414 u63 63) u117 117) u127 127),Z1606,Z1606⟩,⟨Z2596,Z6176,Z2596,Z2596⟩,⟨Z3641,(R Z7200 u52 52),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3696,(R Z7273 u104 104),(R u1 Z10 1)⟩,⟨(R u1 Z823 1),(R Z4817 u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u1 Z1663 1),Z5440,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2647,Z6260,Z2647,Z2647⟩⟩,⟨⟨(R u84 Z187 84),Z4044,(R (R Z7645 u28 28) u92 92),(R u84 Z187 84)⟩,⟨(R u84 Z1015 84),Z4949,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R (R Z1839 u44 44) u52 52),(R (R Z5573 u93 93) u117 117),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨Z2911,(R (R Z6568 u28 28) u92 92),Z2911,Z2911⟩⟩,⟨⟨(R u1 Z395 1),(R Z4356 u117 117),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u71 Z1165 71),Z5201,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2099 57),(R (R Z5706 u63 63) u127 127),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3317,Z6848,Z3317,Z3317⟩⟩,⟨⟨(R Z650 u93 93),(R (R Z4669 u63 63) u127 127),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1341,Z5320,Z1341,Z1341⟩,⟨Z2401,Z5968,Z2401,Z2401⟩,⟨Z3501,(R (R Z7048 u74 74) u104 104),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3782,(R (R Z7353 u28 28) u92 92),(R u65 Z27 65)⟩,⟨Z881,Z4846,Z881,Z881⟩,⟨Z1728,Z5483,Z1728,Z1728⟩,⟨(R u84 Z2699 84),Z6340,(R u84 Z2699 84),(R u84 Z2699 84)⟩⟩,⟨⟨(R Z272 u38 38),Z4099,(R (R (R Z7736 u28 28) u92 92) u104 104),(R Z272 u38 38)⟩,⟨Z1047,(R Z4972 u93 93),Z1047,Z1047⟩,⟨(R Z1893 u38 38),Z5592,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u121 Z2954 121),(R Z6656 u104 104),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R Z462 u42 42),(R (R (R Z4420 u63 63) u93 93) u127 127),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R Z1203 u20 20),(R Z5227 u93 93),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z2212 u44 44),(R Z5812 u117 117),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3341,Z6903,Z3341,Z3341⟩⟩,⟨⟨(R (R Z700 u74 74) u110 110),(R (R (R Z4719 u63 63) u117 117) u127 127),(R (R Z700 u74 74) u110 110),(R (R Z700 u74 74) u110 110)⟩,⟨(R Z1392 u92 92),Z5344,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2463,Z6036,Z2463,Z2463⟩,⟨Z3550,(R Z7073 u74 74),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3829,(R (R (R Z7448 u28 28) u92 92) u104 104),(R u1 Z43 1)⟩,⟨(R u84 Z905 84),(R Z4890 u117 117),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u106 (R u102 Z1755 102) 106),(R Z5503 u117 117),(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6416,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z316 7),Z4224,(R (R (R Z7757 u28 28) u52 52) u92 92),(R u7 Z316 7)⟩,⟨Z1103,Z5023,Z1103,Z1103⟩,⟨Z1977,Z5633,Z1977,Z1977⟩,⟨(R u57 Z3033 57),(R Z6732 u74 74),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z541 u79 79),(R (R Z4465 u63 63) u127 127),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u84 Z1225 84),Z5278,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u108 (R u106 Z2271 106) 108),(R (R Z5836 u63 63) u127 127),(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨Z3386,Z6939,Z3386,Z3386⟩⟩,⟨⟨Z764,Z4749,Z764,Z764⟩,⟨Z1556,(R (R Z5389 u63 63) u127 127),Z1556,Z1556⟩,⟨(R u121 Z2542 121),(R Z6116 u74 74),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3609,(R (R (R (R Z7135 u28 28) u52 52) u74 74) u92 92),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3875,(R (R (R Z7529 u28 28) u52 52) u92 92),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z947 84),Z4929,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1791,(R (R (R Z5531 u63 63) u93 93) u127 127),Z1791,Z1791⟩,⟨(R Z2850 u63 63),(R Z6488 u52 52),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u7 Z338 7),Z4284,(R Z7801 u52 52),(R u7 Z338 7)⟩,⟨Z1127,(R Z5043 u117 117),Z1127,Z1127⟩,⟨(R u71 Z2023 71),Z5675,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z3119 u92 92) u122 122),Z6794,(R (R Z3119 u92 92) u122 122),(R (R Z3119 u92 92) u122 122)⟩⟩,⟨⟨(R u108 Z590 108),Z4616,(R u108 Z590 108),(R u108 Z590 108)⟩,⟨(R u121 Z1271 121),(R Z5299 u117 117),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u46 Z2299 46),(R Z5858 u117 117),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3443,(R (R (R Z6996 u28 28) u92 92) u104 104),Z3443,Z3443⟩⟩,⟨⟨Z797,Z4792,Z797,Z797⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5419 u93 93),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R Z2608 u122 122),Z6192,(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3647,(R (R Z7217 u28 28) u92 92),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3750,Z7295,(R u1 Z14 1)⟩,⟨(R u65 Z845 65),(R Z4821 u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u1 Z1675 1),Z5449,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2660,(R Z6276 u104 104),Z2660,Z2660⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4056,(R (R (R Z7650 u28 28) u52 52) u92 92),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R u84 Z1020 84) u92 92),Z4954,(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨Z1847,(R (R Z5577 u93 93) u117 117),Z1847,Z1847⟩,⟨(R Z2925 u104 104),(R Z6584 u104 104),(R Z2925 u104 104),(R Z2925 u104 104)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4368 u63 63) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1172 71),(R (R Z5207 u63 63) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R (R Z5795 u63 63) u127 127),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3321,(R Z6861 u52 52),Z3321,Z3321⟩⟩,⟨⟨Z654,(R Z4679 u117 117),Z654,Z654⟩,⟨(R Z1365 u28 28),(R (R Z5326 u63 63) u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2425 u63 63),Z5984,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3519,(R Z7056 u74 74),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3789,(R (R Z7359 u28 28) u92 92),(R u65 Z31 65)⟩,⟨(R Z885 u20 20),Z4871,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u102 Z1739 102),Z5488,(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨(R u84 Z2705 84),Z6356,(R u84 Z2705 84),(R u84 Z2705 84)⟩⟩,⟨⟨Z290,(R Z4108 u117 117),(R (R Z7741 u28 28) u92 92),Z290⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z4976 u93 93),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u102 Z1899 102),(R (R Z5597 u63 63) u127 127),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u121 Z2958 121),(R Z6680 u104 104),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z497,Z4435,Z497,Z497⟩,⟨(R Z1207 u20 20),(R Z5232 u93 93),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u108 Z2217 108),Z5817,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3355,Z6920,Z3355,Z3355⟩⟩,⟨⟨(R (R Z704 u74 74) u110 110),(R (R Z4732 u63 63) u127 127),(R (R Z704 u74 74) u110 110),(R (R Z704 u74 74) u110 110)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5349,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u108 Z2487 108),Z6052,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3566,(R (R (R Z7085 u28 28) u74 74) u92 92),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3835,(R Z7459 u52 52),(R u65 Z64 65)⟩,⟨Z910,(R Z4894 u117 117),Z910,Z910⟩,⟨Z1765,(R (R Z5508 u63 63) u127 127),Z1765,Z1765⟩,⟨(R u126 (R u102 Z2815 102) 126),(R Z6432 u104 104),(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4239 u117 117),(R (R (R Z7762 u28 28) u92 92) u104 104),(R u71 Z321 71)⟩,⟨Z1108,(R (R Z5028 u63 63) u127 127),Z1108,Z1108⟩,⟨(R u7 Z1987 7),Z5638,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z3048 121),(R (R (R Z6738 u28 28) u74 74) u92 92),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z546,Z4484,Z546,Z546⟩,⟨Z1232,(R (R Z5284 u63 63) u127 127),Z1232,Z1232⟩,⟨(R u108 Z2278 108),Z5840,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨Z3413,Z6960,Z3413,Z3413⟩⟩,⟨⟨Z771,(R Z4770 u93 93),Z771,Z771⟩,⟨Z1574,Z5397,Z1574,Z1574⟩,⟨Z2560,(R (R (R Z6132 u28 28) u74 74) u92 92),Z2560,Z2560⟩,⟨Z3615,(R Z7152 u74 74),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z156,Z3939,(R (R Z7578 u28 28) u92 92),Z156⟩,⟨Z958,(R Z4933 u117 117),Z958,Z958⟩,⟨Z1805,(R (R Z5555 u93 93) u117 117),Z1805,Z1805⟩,⟨(R (R Z2872 u117 117) u127 127),Z6508,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4309 u63 63) u127 127),(R Z7832 u52 52),(R u7 Z342 7)⟩,⟨(R u7 Z1135 7),(R Z5047 u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2038,(R (R Z5686 u63 63) u127 127),Z2038,Z2038⟩,⟨(R u126 Z3199 126),Z6809,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z606,Z4628,Z606,Z606⟩,⟨Z1288,(R Z5303 u117 117),Z1288,Z1288⟩,⟨Z2332,(R (R Z5862 u63 63) u127 127),Z2332,Z2332⟩,⟨Z3452,(R Z7007 u52 52),Z3452,Z3452⟩⟩,⟨⟨Z803,(R (R Z4798 u63 63) u127 127),Z803,Z803⟩,⟨Z1640,(R Z5425 u93 93),Z1640,Z1640⟩,⟨Z2613,Z6208,Z2613,Z2613⟩,⟨Z3658,(R (R Z7238 u28 28) u92 92),Z3658,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3756,Z7300,(R u1 Z18 1)⟩,⟨(R u65 Z853 65),Z4829,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1695 65),Z5473,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2664,Z6296,Z2664,Z2664⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4064,(R (R Z7690 u28 28) u92 92),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1025,Z4960,Z1025,Z1025⟩,⟨(R u108 Z1858 108),(R (R Z5582 u93 93) u117 117),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R Z2929 u104 104),Z6604,(R Z2929 u104 104),(R Z2929 u104 104)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4396 u93 93),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1182,Z5213,Z1182,Z1182⟩,⟨(R u121 Z2126 121),Z5800,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3325,(R Z6889 u74 74),Z3325,Z3325⟩⟩,⟨⟨(R u46 Z661 46),Z4688,(R u46 Z661 46),(R u46 Z661 46)⟩,⟨Z1384,(R Z5332 u93 93),Z1384,Z1384⟩,⟨Z2438,Z6000,Z2438,Z2438⟩,⟨Z3527,(R Z7061 u74 74),Z3527,Z3527⟩⟩⟩,⟨⟨⟨Z35,Z3806,(R (R Z7413 u28 28) u92 92),Z35⟩,⟨(R u84 Z894 84),(R (R Z4882 u63 63) u127 127),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u102 Z1744 102),(R (R Z5493 u63 63) u127 127),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u84 Z2710 84),Z6376,(R u84 Z2710 84),(R u84 Z2710 84)⟩⟩,⟨⟨Z294,(R (R Z4120 u63 63) u127 127),(R (R Z7747 u28 28) u92 92),Z294⟩,⟨Z1077,Z4983,Z1077,Z1077⟩,⟨(R u102 Z1957 102),Z5622,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u121 Z2962 121),Z6708,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z514,Z4448,Z514,Z514⟩,⟨(R u84 Z1213 84),Z5242,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u108 Z2222 108),(R (R Z5822 u63 63) u127 127),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3373,Z6925,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z714 7),(R Z4737 u93 93),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u126 Z1542 126),Z5357,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u57 Z2509 57),Z6068,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3572,(R Z7107 u74 74),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3859,Z7478,(R u65 Z71 65)⟩,⟨Z932,(R (R (R Z4900 u63 63) u117 117) u127 127),Z932,Z932⟩,⟨Z1773,(R (R Z5517 u93 93) u117 117),Z1773,Z1773⟩,⟨Z2826,Z6452,Z2826,Z2826⟩⟩,⟨⟨(R u71 Z328 71),Z4253,Z7769,(R u71 Z328 71)⟩,⟨Z1116,(R (R Z5035 u63 63) u127 127),Z1116,Z1116⟩,⟨(R u7 Z1995 7),(R (R Z5642 u63 63) u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z3069 u127 127),(R (R Z6746 u52 52) u74 74),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z557,(R (R Z4511 u63 63) u127 127),Z557,Z557⟩,⟨(R u57 Z1244 57),(R (R Z5291 u63 63) u127 127),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u108 (R u106 Z2282 106) 108),(R Z5848 u117 117),(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,⟨Z3424,(R Z6966 u104 104),Z3424,Z3424⟩⟩,⟨⟨Z779,Z4779,Z779,Z779⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),Z5405,(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨(R (R Z2584 u52 52) u58 58),(R (R Z6152 u74 74) u104 104),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3620,Z7177,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4020,(R (R Z7590 u28 28) u92 92),(R Z165 u20 20)⟩,⟨(R u84 Z999 84),(R Z4938 u93 93),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1815,(R Z5561 u93 93),Z1815,Z1815⟩,⟨(R Z2876 u127 127),(R Z6528 u52 52),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u71 Z362 71),Z4319,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1143 7),(R Z5052 u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2050,Z5695,Z2050,Z2050⟩,⟨(R u126 (R (R Z3210 u110 110) u122 122) 126),(R (R Z6839 u28 28) u92 92),(R u126 (R (R Z3210 u110 110) u122 122) 126),(R u126 (R (R Z3210 u110 110) u122 122) 126)⟩⟩,⟨⟨Z620,(R Z4635 u117 117),Z620,Z620⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R (R Z5309 u63 63) u117 117) u127 127),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R Z2344 u110 110),(R (R Z5867 u63 63) u127 127),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3472,Z7021,Z3472,Z3472⟩⟩,⟨⟨(R Z807 u79 79),Z4804,(R Z807 u79 79),(R Z807 u79 79)⟩,⟨Z1652,(R Z5429 u93 93),Z1652,Z1652⟩,⟨(R Z2635 u52 52),(R Z6228 u52 52),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3666,(R (R Z7250 u28 28) u92 92),Z3666,Z3666⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3691,(R (R Z7256 u28 28) u92 92),(R u1 Z6 1)⟩,⟨(R u1 Z817 1),Z4810,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1657 u92 92),Z5437,(R Z1657 u92 92),(R Z1657 u92 92)⟩,⟨Z2644,Z6248,Z2644,Z2644⟩⟩,⟨⟨(R u84 Z184 84),(R Z4034 u117 117),(R (R Z7596 u28 28) u92 92),(R u84 Z184 84)⟩,⟨(R u84 Z1008 84),Z4945,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1822,(R (R Z5568 u93 93) u117 117),Z1822,Z1822⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z6552 u28 28) u92 92) u104 104),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z387,Z4342,Z387,Z387⟩,⟨(R u71 Z1158 71),(R Z5194 u93 93),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2083,(R (R Z5701 u63 63) u127 127),Z2083,Z2083⟩,⟨(R u126 Z3305 126),(R (R Z6845 u28 28) u92 92),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z632,(R (R Z4648 u63 63) u127 127),Z632,Z632⟩,⟨(R (R (R Z1338 u74 74) u92 92) u122 122),Z5315,(R (R (R Z1338 u74 74) u92 92) u122 122),(R (R (R Z1338 u74 74) u92 92) u122 122)⟩,⟨(R u62 (R u46 Z2358 46) 62),(R (R Z5872 u63 63) u127 127),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3491,(R Z7042 u74 74),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3776,(R (R Z7333 u28 28) u92 92),(R u65 Z23 65)⟩,⟨Z869,(R (R Z4837 u63 63) u127 127),Z869,Z869⟩,⟨(R u65 Z1704 65),Z5478,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u84 Z2696 84),Z6316,(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨(R Z269 u38 38),Z4092,Z7699,(R Z269 u38 38)⟩,⟨Z1041,(R Z4967 u93 93),Z1041,Z1041⟩,⟨Z1871,Z5589,Z1871,Z1871⟩,⟨(R u57 Z2946 57),Z6644,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z452,(R Z4411 u93 93),Z452,Z452⟩,⟨Z1197,Z5219,Z1197,Z1197⟩,⟨Z2206,(R (R Z5806 u63 63) u127 127),Z2206,Z2206⟩,⟨Z3335,(R Z6895 u74 74),Z3335,Z3335⟩⟩,⟨⟨Z680,(R (R Z4707 u63 63) u127 127),Z680,Z680⟩,⟨(R Z1389 u92 92),(R (R (R Z5339 u63 63) u93 93) u127 127),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R (R Z2453 u79 79) u127 127),(R Z6024 u52 52),(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,⟨Z3545,(R Z7070 u74 74),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3825,(R (R Z7445 u28 28) u92 92),(R u1 Z40 1)⟩,⟨(R u84 Z902 84),Z4887,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u106 Z1752 106),(R Z5499 u117 117),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6404,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z311 7),(R Z4200 u93 93),(R (R Z7753 u28 28) u92 92),(R u7 Z311 7)⟩,⟨(R (R Z1100 u30 30) u54 54),Z4988,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R (R (R u102 Z1974 102) u104 104) u110 110),Z5629,(R (R (R u102 Z1974 102) u104 104) u110 110),(R (R (R u102 Z1974 102) u104 104) u110 110)⟩,⟨(R u57 Z3021 57),(R (R Z6721 u28 28) u92 92),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z529,Z4457,Z529,Z529⟩,⟨(R u84 Z1221 84),Z5252,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2241,(R (R Z5831 u63 63) u127 127),Z2241,Z2241⟩,⟨Z3382,Z6935,Z3382,Z3382⟩⟩,⟨⟨(R u7 Z723 7),Z4746,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1553,Z5384,Z1553,Z1553⟩,⟨(R u57 Z2524 57),Z6100,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3593,(R (R (R Z7131 u28 28) u74 74) u92 92),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3864,(R (R Z7525 u28 28) u92 92),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z942 u20 20),Z4924,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1788,(R Z5526 u93 93),Z1788,Z1788⟩,⟨Z2838,Z6472,Z2838,Z2838⟩⟩,⟨⟨(R u7 Z335 7),Z4277,(R Z7785 u52 52),(R u7 Z335 7)⟩,⟨Z1124,Z5040,Z1124,Z1124⟩,⟨(R u71 Z2019 71),(R (R (R Z5649 u63 63) u117 117) u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R Z6783 u28 28) u92 92),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z577,Z4599,Z577,Z577⟩,⟨(R u57 Z1254 57),Z5296,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2295,Z5854,Z2295,Z2295⟩,⟨Z3433,Z6991,Z3433,Z3433⟩⟩,⟨⟨Z784,(R Z4785 u93 93),Z784,Z784⟩,⟨Z1614,(R (R Z5416 u63 63) u127 127),Z1614,Z1614⟩,⟨Z2598,Z6180,Z2598,Z2598⟩,⟨Z3642,Z7203,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3716,Z7275,(R u1 Z11 1)⟩,⟨(R u1 Z825 1),(R Z4818 u93 93),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u1 Z1666 1),(R (R Z5442 u63 63) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2649,Z6264,Z2649,Z2649⟩⟩,⟨⟨Z189,(R (R Z4046 u63 63) u127 127),(R (R Z7646 u28 28) u92 92),Z189⟩,⟨(R (R u84 Z1017 84) u92 92),(R (R Z4951 u63 63) u127 127),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨(R (R Z1842 u44 44) u52 52),(R Z5574 u93 93),(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨Z2913,Z6572,Z2913,Z2913⟩⟩,⟨⟨(R u1 Z396 1),Z4358,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u71 Z1167 71),Z5202,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 (R u106 Z2112 106) 121),(R (R Z5707 u63 63) u127 127),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨Z3318,Z6849,Z3318,Z3318⟩⟩,⟨⟨(R (R Z651 u79 79) u93 93),(R (R Z4670 u63 63) u127 127),(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨Z1358,Z5321,Z1358,Z1358⟩,⟨Z2402,Z5972,Z2402,Z2402⟩,⟨Z3503,(R Z7052 u74 74),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3783,(R (R Z7355 u28 28) u92 92),(R u65 Z28 65)⟩,⟨Z882,(R (R Z4848 u63 63) u127 127),Z882,Z882⟩,⟨(R (R Z1734 u38 38) u42 42),(R Z5484 u117 117),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R u84 Z2701 84),(R Z6344 u52 52),(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨(R u102 Z286 102),Z4100,(R (R Z7738 u28 28) u92 92),(R u102 Z286 102)⟩,⟨Z1049,(R Z4973 u93 93),Z1049,Z1049⟩,⟨(R Z1894 u38 38),Z5593,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u121 Z2955 121),Z6664,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z464 u42 42),Z4423,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R Z1204 u20 20),(R Z5229 u93 93),(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨(R Z2213 u44 44),(R (R (R Z5813 u63 63) u117 117) u127 127),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3351,Z6905,Z3351,Z3351⟩⟩,⟨⟨(R (R Z701 u74 74) u110 110),Z4722,(R (R Z701 u74 74) u110 110),(R (R Z701 u74 74) u110 110)⟩,⟨Z1393,Z5345,Z1393,Z1393⟩,⟨(R u46 Z2469 46),Z6040,(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3551,(R Z7075 u74 74),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3830,(R (R Z7450 u28 28) u92 92),(R u1 Z44 1)⟩,⟨(R u84 Z906 84),Z4891,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u106 (R u102 Z1756 102) 106),(R (R (R Z5505 u63 63) u117 117) u127 127),(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨(R u126 Z2809 126),Z6420,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u7 Z317 7),Z4228,(R (R Z7758 u28 28) u92 92),(R u7 Z317 7)⟩,⟨Z1104,Z5024,Z1104,Z1104⟩,⟨(R u7 Z1981 7),(R Z5634 u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3034 57),(R Z6734 u74 74),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z543,(R (R Z4467 u63 63) u127 127),Z543,Z543⟩,⟨(R u84 Z1226 84),Z5279,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u108 (R u106 Z2272 106) 108),(R (R Z5837 u63 63) u127 127),(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨Z3388,Z6940,Z3388,Z3388⟩⟩,⟨⟨Z765,(R (R Z4750 u63 63) u127 127),Z765,Z765⟩,⟨Z1558,Z5390,Z1558,Z1558⟩,⟨(R u121 Z2547 121),(R Z6120 u74 74),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3610,(R (R (R Z7136 u28 28) u74 74) u92 92),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3881,Z7540,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z948 84),Z4930,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1794,(R Z5551 u93 93),Z1794,Z1794⟩,⟨(R Z2851 u63 63),Z6492,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u7 Z339 7),Z4291,(R (R Z7810 u52 52) u104 104),(R u7 Z339 7)⟩,⟨Z1128,Z5044,Z1128,Z1128⟩,⟨(R Z2024 u104 104),(R Z5676 u117 117),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6795,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R (R Z593 u74 74) u92 92),(R (R Z4618 u63 63) u127 127),(R (R Z593 u74 74) u92 92),(R (R Z593 u74 74) u92 92)⟩,⟨(R u121 Z1276 121),Z5300,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u46 Z2302 46),(R (R (R Z5859 u63 63) u117 117) u127 127),(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨Z3445,(R (R Z6998 u28 28) u92 92),Z3445,Z3445⟩⟩,⟨⟨Z798,Z4793,Z798,Z798⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5422 u93 93),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2610 u122 122),(R (R Z6196 u28 28) u92 92),(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3649,Z7227,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3752,Z7296,(R u1 Z15 1)⟩,⟨(R u65 Z847 65),(R (R Z4822 u93 93) u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1689 65),(R Z5450 u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2661,Z6284,Z2661,Z2661⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4060,(R Z7658 u52 52),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R u84 Z1021 84) u92 92),Z4957,(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,⟨(R u108 Z1852 108),(R Z5578 u93 93),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2926,Z6592,Z2926,Z2926⟩⟩,⟨⟨(R u65 Z427 65),(R Z4371 u93 93),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1174 71),(R Z5208 u93 93),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2121 121),Z5796,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3322,(R Z6867 u52 52),Z3322,Z3322⟩⟩,⟨⟨(R u46 Z656 46),Z4682,(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1378,(R Z5327 u93 93),Z1378,Z1378⟩,⟨(R Z2427 u63 63),Z5988,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3521,(R Z7057 u74 74),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3801,(R (R (R Z7360 u28 28) u52 52) u92 92),(R u65 Z32 65)⟩,⟨(R Z887 u20 20),(R Z4872 u117 117),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u106 Z1740 106),Z5489,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R u84 Z2707 84),Z6360,(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨(R u102 Z291 102),Z4110,(R (R Z7742 u28 28) u92 92),(R u102 Z291 102)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R (R Z4978 u63 63) u93 93) u127 127),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u102 Z1902 102),Z5619,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u121 Z2959 121),(R (R Z6684 u52 52) u104 104),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z500,Z4442,Z500,Z500⟩,⟨(R Z1208 u20 20),(R (R (R Z5234 u63 63) u93 93) u127 127),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R u108 Z2219 108),Z5818,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3357,Z6921,Z3357,Z3357⟩⟩,⟨⟨(R u7 Z707 7),Z4734,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5350,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u108 Z2499 108),Z6056,(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨Z3568,(R (R (R Z7097 u28 28) u74 74) u92 92),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3840,Z7468,(R u65 Z65 65)⟩,⟨Z915,Z4895,Z915,Z915⟩,⟨Z1767,(R Z5509 u93 93),Z1767,Z1767⟩,⟨(R u126 Z2816 126),Z6440,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z322 71),Z4248,(R (R (R Z7766 u28 28) u52 52) u92 92),(R u71 Z322 71)⟩,⟨Z1110,Z5030,Z1110,Z1110⟩,⟨(R u7 Z1990 7),(R Z5639 u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z3058 121),(R Z6741 u74 74),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z547,Z4496,Z547,Z547⟩,⟨Z1235,Z5285,Z1235,Z1235⟩,⟨(R u108 (R u106 Z2279 106) 108),Z5841,(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,⟨Z3415,(R (R Z6961 u28 28) u92 92),Z3415,Z3415⟩⟩,⟨⟨Z774,Z4772,Z774,Z774⟩,⟨(R Z1579 u63 63),Z5398,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2570,(R Z6136 u74 74),Z2570,Z2570⟩,⟨Z3616,(R (R Z7156 u52 52) u74 74),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3976,Z7582,(R Z162 u20 20)⟩,⟨Z961,Z4934,Z961,Z961⟩,⟨Z1808,(R (R (R Z5558 u63 63) u93 93) u127 127),Z1808,Z1808⟩,⟨(R (R Z2873 u117 117) u127 127),Z6512,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4311 u63 63) u127 127),(R (R Z7848 u52 52) u104 104),(R u7 Z343 7)⟩,⟨(R u7 Z1137 7),Z5048,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2047,Z5687,Z2047,Z2047⟩,⟨(R u126 Z3201 126),Z6818,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z609,Z4631,Z609,Z609⟩,⟨Z1296,Z5304,Z1296,Z1296⟩,⟨Z2334,(R Z5863 u117 117),Z2334,Z2334⟩,⟨Z3469,Z7010,Z3469,Z3469⟩⟩,⟨⟨Z804,(R Z4799 u93 93),Z804,Z804⟩,⟨Z1641,(R Z5426 u93 93),Z1641,Z1641⟩,⟨Z2625,Z6212,Z2625,Z2625⟩,⟨Z3661,Z7242,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3757,Z7301,(R u65 Z19 65)⟩,⟨(R u65 Z854 65),Z4832,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1698 65),Z5474,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2665,Z6300,Z2665,Z2665⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4067 u93 93),(R (R Z7691 u28 28) u92 92),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1027,Z4961,Z1027,Z1027⟩,⟨(R u108 Z1859 108),(R (R (R (R Z5583 u63 63) u93 93) u117 117) u127 127),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R Z2930 u104 104),(R Z6612 u104 104),(R Z2930 u104 104),(R Z2930 u104 104)⟩⟩,⟨⟨(R Z436 u74 74),(R Z4399 u93 93),(R Z436 u74 74),(R Z436 u74 74)⟩,⟨Z1184,Z5215,Z1184,Z1184⟩,⟨(R u121 Z2128 121),(R (R Z5801 u63 63) u127 127),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3326,(R Z6890 u74 74),Z3326,Z3326⟩⟩,⟨⟨Z663,(R (R Z4689 u63 63) u127 127),Z663,Z663⟩,⟨Z1385,(R Z5333 u93 93),Z1385,Z1385⟩,⟨(R Z2449 u79 79),Z6004,(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3528,(R Z7062 u74 74),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3809,(R Z7418 u104 104),(R u1 Z36 1)⟩,⟨Z895,Z4883,Z895,Z895⟩,⟨(R u106 Z1746 106),Z5494,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u84 Z2711 84),Z6380,(R u84 Z2711 84),(R u84 Z2711 84)⟩⟩,⟨⟨(R u7 Z303 7),Z4191,(R (R Z7748 u28 28) u92 92),(R u7 Z303 7)⟩,⟨Z1079,Z4984,Z1079,Z1079⟩,⟨(R u102 Z1960 102),(R (R Z5624 u63 63) u127 127),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u121 Z2963 121),(R Z6712 u52 52),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z515,Z4449,Z515,Z515⟩,⟨(R u84 Z1215 84),(R Z5243 u117 117),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u108 Z2223 108),Z5826,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3375,Z6926,Z3375,Z3375⟩⟩,⟨⟨(R u7 Z716 7),Z4739,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u126 Z1544 126),Z5358,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u57 Z2512 57),Z6076,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3574,(R (R (R Z7108 u28 28) u74 74) u92 92),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3860,(R (R Z7491 u28 28) u92 92),(R Z87 u74 74)⟩,⟨Z935,(R (R Z4902 u63 63) u127 127),Z935,Z935⟩,⟨Z1777,(R Z5519 u93 93),Z1777,Z1777⟩,⟨Z2828,(R (R Z6456 u28 28) u92 92),Z2828,Z2828⟩⟩,⟨⟨(R u71 Z329 71),Z4255,(R Z7771 u104 104),(R u71 Z329 71)⟩,⟨Z1118,Z5036,Z1118,Z1118⟩,⟨(R u7 Z1996 7),(R Z5643 u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3071,(R (R Z6754 u28 28) u92 92),Z3071,Z3071⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R (R Z4512 u63 63) u127 127),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R u57 Z1245 57),Z5292,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u108 (R u106 Z2283 106) 108),(R (R (R Z5849 u63 63) u117 117) u127 127),(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,⟨Z3425,Z6970,Z3425,Z3425⟩⟩,⟨⟨Z780,(R Z4780 u117 117),Z780,Z780⟩,⟨(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R Z5407 u63 63) u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6160 u74 74),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3632,(R (R Z7178 u28 28) u92 92),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4022,(R (R Z7591 u28 28) u92 92),(R Z166 u20 20)⟩,⟨(R u84 Z1000 84),Z4939,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1816,(R (R Z5562 u93 93) u117 117),Z1816,Z1816⟩,⟨(R (R Z2877 u117 117) u127 127),Z6532,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z363 71),Z4334,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1145 7),(R (R (R Z5053 u63 63) u117 117) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2052 u38 38),Z5696,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u126 Z3301 126),(R (R Z6840 u28 28) u92 92),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z621,(R Z4636 u117 117),Z621,Z621⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5311 u63 63) u127 127),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R Z2345 u110 110),(R (R Z5868 u63 63) u127 127),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3473,(R Z7030 u104 104),Z3473,Z3473⟩⟩,⟨⟨(R Z808 u79 79),Z4806,(R Z808 u79 79),(R Z808 u79 79)⟩,⟨(R Z1653 u92 92),(R (R (R Z5430 u63 63) u93 93) u127 127),(R Z1653 u92 92),(R Z1653 u92 92)⟩,⟨(R Z2637 u52 52),Z6232,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3668,(R (R Z7251 u28 28) u92 92),Z3668,Z3668⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40939 ok40939)
